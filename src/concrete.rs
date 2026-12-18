//! Concrete execution of the x86-64 instruction model: the dynamic leg of
//! the acceptance comparison.  The instruction vocabulary and semantics are
//! exactly those of the symbolic executor (`symexec`), but over concrete
//! register values and byte memory — this is what "concrete execution of
//! the instruction model" means in the acceptance test, independent of the
//! bounded engine's fixed-capacity arrays.
//!
//! Memory is region-checked with guard semantics: accesses outside every
//! contracted region fault, mirroring the guard pages of the real engine,
//! so a one-byte overrun is a fault here exactly as it is a crash there.

use crate::x86::{CmovCondition, Insn, decode_all};

/// A memory region: `[base, base + len)` with contents and writability.
#[derive(Debug, Clone)]
pub struct ConcreteRegion {
    pub base: u64,
    pub writable: bool,
    pub bytes: Vec<u8>,
}

/// Execution outcome.
#[derive(Debug)]
pub enum Outcome {
    /// Returned normally; the regions carry their final contents.
    Returned { steps: u64 },
    /// A memory access outside every region, or a write to a read-only
    /// region, or execution past the instruction bytes.
    Fault(String),
    /// Step budget exhausted — the artifact did not terminate.
    BudgetExhausted,
}

pub struct Concrete {
    regs: [u64; 16],
    zf: bool,
    sf: bool,
    cf: bool,
    ret_stack: Vec<usize>,
    pub regions: Vec<ConcreteRegion>,
}

impl Concrete {
    /// Entry state per the ABI: rdi = dst, rsi = src, rdx = len.
    pub fn entry(dst: u64, src: u64, len: u64, regions: Vec<ConcreteRegion>) -> Self {
        let mut regs = [0u64; 16];
        regs[7] = dst;
        regs[6] = src;
        regs[2] = len;
        Self {
            regs,
            zf: false,
            sf: false,
            cf: false,
            ret_stack: Vec::new(),
            regions,
        }
    }

    fn set_szc(&mut self, value: u64, width: u32, cf: bool) {
        let mask = if width == 64 {
            u64::MAX
        } else {
            (1u64 << width) - 1
        };
        let value = value & mask;
        self.zf = value == 0;
        self.sf = (value >> (width - 1)) & 1 != 0;
        self.cf = cf;
    }

    fn set_sz_keep_cf(&mut self, value: u64, width: u32) {
        let cf = self.cf;
        self.set_szc(value, width, cf);
    }

    fn read8(&self, address: u64) -> Result<u8, String> {
        for region in &self.regions {
            if address >= region.base && address < region.base + region.bytes.len() as u64 {
                return Ok(region.bytes[(address - region.base) as usize]);
            }
        }
        Err(format!("read at {address:#x} is outside every region"))
    }

    fn write8(&mut self, address: u64, value: u8) -> Result<(), String> {
        for region in &mut self.regions {
            if address >= region.base && address < region.base + region.bytes.len() as u64 {
                if !region.writable {
                    return Err(format!("write at {address:#x} hits a read-only region"));
                }
                region.bytes[(address - region.base) as usize] = value;
                return Ok(());
            }
        }
        Err(format!("write at {address:#x} is outside every region"))
    }

    /// Execute the instruction body from offset zero until `ret`.
    /// The 32-bit-write rule (upper half zeroed) and exact flag behavior
    /// mirror the symbolic executor.
    pub fn run(&mut self, body: &[u8], budget: u64) -> Outcome {
        let placed = match decode_all(body) {
            Ok(placed) => placed,
            Err(unsupported) => return Outcome::Fault(format!("{unsupported}")),
        };
        let mut pc = 0usize;
        let mut steps = 0u64;
        loop {
            if steps >= budget {
                return Outcome::BudgetExhausted;
            }
            let Some(placed_insn) = placed.iter().find(|p| p.offset == pc) else {
                return Outcome::Fault(format!("execution reached unmapped offset {pc}"));
            };
            steps += 1;
            match &placed_insn.insn {
                Insn::Xor32 { dst, src } => {
                    let value =
                        (self.regs[*dst as usize] as u32) ^ (self.regs[*src as usize] as u32);
                    self.regs[*dst as usize] = u64::from(value);
                    self.set_szc(u64::from(value), 32, false);
                    pc += placed_insn.length;
                }
                Insn::Test64 { a, b } => {
                    let value = self.regs[*a as usize] & self.regs[*b as usize];
                    self.set_szc(value, 64, false);
                    pc += placed_insn.length;
                }
                Insn::Test32 { a, b } => {
                    let value = (self.regs[*a as usize] as u32) & (self.regs[*b as usize] as u32);
                    self.set_szc(u64::from(value), 32, false);
                    pc += placed_insn.length;
                }
                Insn::Cmp32 { left, right } => {
                    let leftv = self.regs[*left as usize] as u32;
                    let rightv = self.regs[*right as usize] as u32;
                    let value = leftv.wrapping_sub(rightv);
                    self.set_szc(u64::from(value), 32, leftv < rightv);
                    pc += placed_insn.length;
                }
                Insn::Sub32 { dst, src } => {
                    let left = self.regs[*dst as usize] as u32;
                    let right = self.regs[*src as usize] as u32;
                    let value = left.wrapping_sub(right);
                    self.regs[*dst as usize] = u64::from(value);
                    self.set_szc(u64::from(value), 32, left < right);
                    pc += placed_insn.length;
                }
                Insn::Cmov32 {
                    condition,
                    dst,
                    src,
                } => {
                    let fire = match condition {
                        CmovCondition::AboveEqual => !self.cf,
                        CmovCondition::Nonzero => !self.zf,
                        CmovCondition::Sign => self.sf,
                    };
                    // The upper half of the destination is zeroed whether
                    // or not the move fires: IA-32e mode treats the 32-bit
                    // operand write as zero-extending in both arms.
                    let kept = if fire {
                        self.regs[*src as usize]
                    } else {
                        self.regs[*dst as usize]
                    };
                    self.regs[*dst as usize] = u64::from(kept as u32);
                    pc += placed_insn.length;
                }
                Insn::And32Imm { reg, imm } => {
                    let value = (self.regs[*reg as usize] as u32) & imm;
                    self.regs[*reg as usize] = u64::from(value);
                    self.set_szc(u64::from(value), 32, false);
                    pc += placed_insn.length;
                }
                Insn::Neg32 { reg } => {
                    let value = (self.regs[*reg as usize] as u32).wrapping_neg();
                    self.regs[*reg as usize] = u64::from(value);
                    self.set_szc(u64::from(value), 32, (self.regs[*reg as usize] as u32) != 0);
                    pc += placed_insn.length;
                }
                Insn::Not32 { reg } => {
                    self.regs[*reg as usize] = u64::from(!(self.regs[*reg as usize] as u32));
                    pc += placed_insn.length;
                }
                Insn::Mov32 { dst, src } => {
                    self.regs[*dst as usize] = u64::from(self.regs[*src as usize] as u32);
                    pc += placed_insn.length;
                }
                Insn::Mov32Imm { reg, imm } => {
                    self.regs[*reg as usize] = u64::from(*imm);
                    pc += placed_insn.length;
                }
                Insn::MovzxLoad8 { dst32, base, disp } => {
                    let address = (self.regs[*base as usize] as i64 + i64::from(*disp)) as u64;
                    match self.read8(address) {
                        Ok(byte) => {
                            self.regs[*dst32 as usize] = u64::from(byte);
                            pc += placed_insn.length;
                        }
                        Err(reason) => return Outcome::Fault(reason),
                    }
                }
                Insn::Add32 { dst, src } => {
                    let value = (self.regs[*dst as usize] as u32)
                        .wrapping_add(self.regs[*src as usize] as u32);
                    let cf = u64::from(value) < u64::from(self.regs[*dst as usize] as u32);
                    self.regs[*dst as usize] = u64::from(value);
                    self.set_szc(u64::from(value), 32, cf);
                    pc += placed_insn.length;
                }
                Insn::Inc64 { reg } => {
                    let value = self.regs[*reg as usize].wrapping_add(1);
                    self.regs[*reg as usize] = value;
                    self.set_sz_keep_cf(value, 64);
                    pc += placed_insn.length;
                }
                Insn::Dec64 { reg } => {
                    let value = self.regs[*reg as usize].wrapping_sub(1);
                    self.regs[*reg as usize] = value;
                    self.set_sz_keep_cf(value, 64);
                    pc += placed_insn.length;
                }
                Insn::Shr32 { reg, imm } => {
                    let value = (self.regs[*reg as usize] as u32) >> imm;
                    let original = self.regs[*reg as usize] as u32;
                    let cf = *imm > 0 && ((original >> (*imm - 1)) & 1) != 0;
                    self.regs[*reg as usize] = u64::from(value);
                    self.set_szc(u64::from(value), 32, cf);
                    pc += placed_insn.length;
                }
                Insn::Shr64 { reg, imm } => {
                    let value = self.regs[*reg as usize] >> imm;
                    let original = self.regs[*reg as usize];
                    let cf = *imm > 0 && ((original >> (*imm - 1)) & 1) != 0;
                    self.regs[*reg as usize] = value;
                    self.set_szc(value, 64, cf);
                    pc += placed_insn.length;
                }
                Insn::Store8 { base, disp, src8 } => {
                    let address = (self.regs[*base as usize] as i64 + i64::from(*disp)) as u64;
                    let value = self.regs[*src8 as usize] as u8;
                    match self.write8(address, value) {
                        Ok(()) => pc += placed_insn.length,
                        Err(reason) => return Outcome::Fault(reason),
                    }
                }
                Insn::Mov64 { dst, src } => {
                    self.regs[*dst as usize] = self.regs[*src as usize];
                    pc += placed_insn.length;
                }
                Insn::Add64 { dst, src } => {
                    let value = self.regs[*dst as usize].wrapping_add(self.regs[*src as usize]);
                    let cf = value < self.regs[*dst as usize];
                    self.regs[*dst as usize] = value;
                    self.set_szc(value, 64, cf);
                    pc += placed_insn.length;
                }
                Insn::Sub64 { dst, src } => {
                    let left = self.regs[*dst as usize];
                    let right = self.regs[*src as usize];
                    let value = left.wrapping_sub(right);
                    self.regs[*dst as usize] = value;
                    self.set_szc(value, 64, left < right);
                    pc += placed_insn.length;
                }
                Insn::Mov64Imm32 { reg, imm } => {
                    self.regs[*reg as usize] = *imm as i64 as u64;
                    pc += placed_insn.length;
                }
                Insn::Jz { target } => {
                    pc = if self.zf {
                        *target
                    } else {
                        pc + placed_insn.length
                    };
                }
                Insn::Jnz { target } => {
                    pc = if self.zf {
                        pc + placed_insn.length
                    } else {
                        *target
                    };
                }
                Insn::Jb { target } => {
                    pc = if self.cf {
                        *target
                    } else {
                        pc + placed_insn.length
                    };
                }
                Insn::Jae { target } => {
                    pc = if self.cf {
                        pc + placed_insn.length
                    } else {
                        *target
                    };
                }
                Insn::Jmp { target } => pc = *target,
                Insn::Call { target } => {
                    // Concrete execution does not need the compositional
                    // abstraction: it simply follows the call.  The return
                    // stack depth is the call nesting depth; the entry's own
                    // ret with an empty stack ends execution.
                    self.ret_stack.push(pc + placed_insn.length);
                    pc = *target;
                }
                Insn::Ret => match self.ret_stack.pop() {
                    Some(return_pc) => pc = return_pc,
                    None => return Outcome::Returned { steps },
                },
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn byte_sum_body() -> Vec<u8> {
        vec![
            0x31,
            0xc0,
            0x48,
            0x85,
            0xd2,
            0x74,
            15,
            0x44,
            0x0f,
            0xb6,
            0x06,
            0x44,
            0x01,
            0xc0,
            0x48,
            0xff,
            0xc6,
            0x48,
            0xff,
            0xca,
            0x75,
            (-15i8) as u8,
            0x88,
            0x07,
            0xc1,
            0xe8,
            0x08,
            0x88,
            0x47,
            0x01,
            0xc1,
            0xe8,
            0x08,
            0x88,
            0x47,
            0x02,
            0xc1,
            0xe8,
            0x08,
            0x88,
            0x47,
            0x03,
            0xc3,
        ]
    }

    fn run_byte_sum(source: &[u8]) -> (Outcome, Vec<u8>) {
        let regions = vec![
            ConcreteRegion {
                base: 0,
                writable: true,
                bytes: vec![0x93; 64],
            },
            ConcreteRegion {
                base: 65536,
                writable: false,
                bytes: source.to_vec(),
            },
        ];
        let mut machine = Concrete::entry(0, 65536, source.len() as u64, regions);
        let outcome = machine.run(&byte_sum_body(), 1_000_000_000);
        let output = machine.regions[0].bytes.clone();
        (outcome, output)
    }

    #[test]
    fn concrete_byte_sum_matches_oracle() {
        for len in [0usize, 1, 15, 16, 17, 63, 64, 65, 4095, 4096, 4097] {
            let source: Vec<u8> = (0..len).map(|i| (i * 31 + 7) as u8).collect();
            let (outcome, output) = run_byte_sum(&source);
            assert!(
                matches!(outcome, Outcome::Returned { .. }),
                "len {len}: {outcome:?}"
            );
            let total: u32 = source.iter().map(|b| u32::from(*b)).sum();
            let want = total.to_le_bytes();
            assert_eq!(&output[..4], &want, "len {len}");
            assert!(
                output[4..].iter().all(|b| *b == 0x93),
                "len {len} preserves output tail"
            );
        }
    }

    #[test]
    fn unsigned_branches_follow_carry_polarity() {
        // cmp ecx,ebx; jcc +5; mov eax,1; ret.  A taken jump skips the
        // mov, so the two conditional senses must produce opposite
        // results for the same comparison.
        for (opcode, below_result, above_result) in [(0x82u8, 0u64, 1u64), (0x83, 1, 0)] {
            let body = [
                0x39, 0xd9, // cmp ecx, ebx
                0x0f, opcode, 0x05, 0, 0, 0, // jb/jae near +5
                0xb8, 1, 0, 0, 0, // mov eax, 1
                0xc3,
            ];
            let mut machine = Concrete::entry(0, 0, 0, vec![]);
            machine.regs[1] = 3;
            machine.regs[3] = 7;
            assert!(matches!(machine.run(&body, 100), Outcome::Returned { .. }));
            assert_eq!(machine.regs[0], below_result, "opcode {opcode:#x} below");

            let mut machine = Concrete::entry(0, 0, 0, vec![]);
            machine.regs[1] = 7;
            machine.regs[3] = 3;
            assert!(matches!(machine.run(&body, 100), Outcome::Returned { .. }));
            assert_eq!(machine.regs[0], above_result, "opcode {opcode:#x} above");
        }
    }

    #[test]
    fn concrete_byte_sum_one_mebibyte() {
        let len = 1024 * 1024;
        let source: Vec<u8> = (0..len).map(|i| (i % 251) as u8).collect();
        let (outcome, output) = run_byte_sum(&source);
        assert!(matches!(outcome, Outcome::Returned { .. }), "{outcome:?}");
        let total: u32 = source.iter().map(|b| u32::from(*b)).sum();
        assert_eq!(&output[..4], &total.to_le_bytes());
    }

    #[test]
    fn concrete_executes_calls_with_return_stack() {
        // A copy callee followed by a caller that invokes it twice,
        // re-establishing arguments across calls — the copy2 shape.
        // Layout in one text: caller first (offset 0), callee after.
        // caller:
        //   mov r8, rdi ; mov r9, rsi ; mov r10, rdx   (save masters)
        //   call callee                                (first copy)
        //   add rdi, r10 ; add rsi, r10                (advance by n)
        //   mov rdx, r10
        //   call callee                                (second copy)
        //   ret
        // callee (offset 42): copy loop as in the artifact.
        let callee: &[u8] = &[
            0x48,
            0x85,
            0xd2,
            0x74,
            16,
            0x0f,
            0xb6,
            0x06,
            0x88,
            0x07,
            0x48,
            0xff,
            0xc6,
            0x48,
            0xff,
            0xc7,
            0x48,
            0xff,
            0xca,
            0x75,
            (-16i8) as u8,
            0xc3,
        ];
        // caller body, hand-assembled with correct displacements:
        //   4c 89 c7  mov rdi, r8    -- wait: masters must be set before use;
        // simplest correct order: move args into r8-r10 first.
        let mut caller: Vec<u8> = vec![
            0x4c, 0x89, 0xc7, // mov rdi, r8 -- placeholder, fixed below
        ];
        // Build precisely instead: masters first.
        caller = vec![
            0x49, 0x89, 0xf8, // mov r8, rdi
            0x49, 0x89, 0xf1, // mov r9, rsi
            0x49, 0x89, 0xd2, // mov r10, rdx
        ];
        let call1_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]); // call, disp patched below
        caller.extend([
            0x4c, 0x89, 0xc7, // mov rdi, r8   (recompute from masters:
            0x4c, 0x01, 0xd7, // add rdi, r10    the call clobbered arg regs)
            0x4c, 0x89, 0xce, // mov rsi, r9
            0x4c, 0x01, 0xd6, // add rsi, r10
            0x4c, 0x89, 0xd2, // mov rdx, r10
        ]);
        let call2_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]); // call
        caller.push(0xc3); // ret
        let callee_at = caller.len();
        let patch = |at: usize, bytes: &mut Vec<u8>| {
            let end = at + 5;
            let disp = (callee_at as i64 - end as i64) as i32;
            bytes[at + 1..at + 5].copy_from_slice(&disp.to_le_bytes());
        };
        let mut text = caller.clone();
        patch(call1_at, &mut text);
        patch(call2_at, &mut text);
        text.extend_from_slice(callee);

        let source: Vec<u8> = (0..10u8).collect();
        let regions = vec![
            ConcreteRegion {
                base: 0,
                writable: true,
                bytes: vec![0x93; 32],
            },
            ConcreteRegion {
                base: 4096,
                writable: false,
                bytes: source.clone(),
            },
        ];
        let mut machine = Concrete::entry(0, 4096, 5, regions);
        let outcome = machine.run(&text, 1_000_000);
        assert!(matches!(outcome, Outcome::Returned { .. }), "{outcome:?}");
        assert_eq!(
            &machine.regions[0].bytes[..10],
            &source[..],
            "two adjacent 5-byte copies"
        );
        assert!(machine.regions[0].bytes[10..].iter().all(|b| *b == 0x93));
    }

    #[test]
    fn concrete_execution_faults_on_overrun() {
        // Shrink the input region by one byte relative to len: the loop
        // reads one byte past the region and must fault, mirroring the
        // guard page of the real engine.
        let source: Vec<u8> = vec![1; 16];
        let regions = vec![
            ConcreteRegion {
                base: 0,
                writable: true,
                bytes: vec![0x93; 64],
            },
            ConcreteRegion {
                base: 65536,
                writable: false,
                bytes: vec![1; 15], // one byte short
            },
        ];
        let mut machine = Concrete::entry(0, 65536, 16, regions);
        let outcome = machine.run(&byte_sum_body(), 1_000_000);
        assert!(
            matches!(outcome, Outcome::Fault(_)),
            "overrun must fault: {outcome:?}"
        );
        let _ = source;
    }
}
