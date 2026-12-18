//! x86-64 final-bytes decoding and control-flow extraction (Stage 3, B2).
//!
//! The input is the final artifact byte sequence — never the source text —
//! per the Stage 3 design: verification is of what actually ships.  The
//! decoder is deliberately fail-closed over a small exact vocabulary: any
//! byte sequence outside it is `unsupported`, never guessed.  The initial
//! vocabulary covers the straight-line + natural-loop subset needed for
//! `copy_disjoint` and `byte_sum32` (B3/B4); widening the vocabulary is
//! additive future work.
//!
//! Control flow extraction covers every edge and every exit, and rejects
//! cycles it cannot classify as single-entry natural loops — the B2
//! completion condition.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// The exact flag condition a 32-bit conditional move reads.
#[derive(Debug, Clone, Copy, Eq, PartialEq, Hash)]
pub enum CmovCondition {
    AboveEqual,
    Nonzero,
    Sign,
}

/// A decoded instruction.  Branch targets are absolute byte offsets within
/// the decoded slice, resolved at decode time — the relative encoding is
/// part of the byte-level exactness the decoder checks.
#[derive(Debug, Clone, Eq, PartialEq)]
pub enum Insn {
    /// xor r32, r32 — also the idiom for zeroing (and zero-extending into
    /// the upper half).  Writes all arithmetic flags exactly per the ISA:
    /// ZF/SF/PF from the result (here always zero), CF/OF cleared.
    Xor32 {
        dst: u8,
        src: u8,
    },
    /// test r64, r64 — ZF/SF/PF from the bitwise and, CF/OF cleared.
    Test64 {
        a: u8,
        b: u8,
    },
    /// test r32, r32 — same flag semantics at width 32.
    Test32 {
        a: u8,
        b: u8,
    },
    /// cmp r32, r32 — flags of the 32-bit difference, no destination write.
    Cmp32 {
        left: u8,
        right: u8,
    },
    /// sub r32, r32 — wrapping difference, destination write, exact flags.
    Sub32 {
        dst: u8,
        src: u8,
    },
    /// cmovcc r32, r32 — conditional dataflow choice, no flag writes.
    Cmov32 {
        condition: CmovCondition,
        dst: u8,
        src: u8,
    },
    /// movzx r32, byte [r64] — load one byte, zero-extended to 32 bits
    /// (and the upper 32 zeroed by the 32-bit write rule).
    MovzxLoad8 {
        dst32: u8,
        base: u8,
        disp: i8,
    },
    /// add r32, r32 — wrapping, writes all arithmetic flags.
    Add32 {
        dst: u8,
        src: u8,
    },
    /// inc/dec r64 — writes ZF/SF/OF/PF but NOT CF (exact ISA behavior).
    Inc64 {
        reg: u8,
    },
    Dec64 {
        reg: u8,
    },
    /// shr r32, imm8 — writes CF from the last shifted bit, ZF/SF/PF from
    /// the result; OF is defined for the count-1 case only.  Counts are
    /// literals here so the semantics is exact.
    Shr32 {
        reg: u8,
        imm: u8,
    },
    /// shr r64, imm8 - the full-width logical right shift.  The natural
    /// correspondence floor(value/2^imm) is unconditional here: the nat
    /// is the exact value of the 64-bit register, always below 2^64 by
    /// typing, so no range obligation is ever needed.  This is the shift
    /// strided division shapes should use.
    Shr64 {
        reg: u8,
        imm: u8,
    },
    /// and r32, imm8 - bitwise and with a zero-extended byte immediate,
    /// writes ZF/SF/PF from the result and clears CF/OF.  The byte-extraction
    /// instruction: and r32, 255 isolates exactly the low byte, which is the
    /// lane-byte discipline of the PNG avg/paeth reconstructions.
    And32Imm {
        reg: u8,
        imm: u32,
    },
    /// neg r32 - two's complement negation, exactly BvSub(0, x) at width 32
    /// with the 32-bit-write zero-extension.  The CRC bit-step mask shape
    /// and(neg(x & 1), poly) is the all-ones-or-zero selector this exists
    /// for.
    Neg32 {
        reg: u8,
    },
    /// not r32 — bitwise complement; importantly writes no flags.
    Not32 {
        reg: u8,
    },
    /// mov r32, r32 - copy the low 32 bits; the 32-bit write rule
    /// zero-extends into the upper half, exactly as every width-32 write.
    Mov32 {
        dst: u8,
        src: u8,
    },
    /// mov r32, imm32 - load a 32-bit immediate, zero-extended.  The nat
    /// correspondence is exact and unconditional: the value IS the
    /// immediate, a literal natural.
    Mov32Imm {
        reg: u8,
        imm: u32,
    },
    /// mov byte [r64 + disp], r8 — byte store.
    Store8 {
        base: u8,
        disp: i8,
        src8: u8,
    },
    /// mov r64, r64 — register move, no flags.
    Mov64 {
        dst: u8,
        src: u8,
    },
    /// add r64, r64 — wrapping 64-bit addition, writes all arithmetic flags.
    Add64 {
        dst: u8,
        src: u8,
    },
    /// sub r64, r64 — wrapping 64-bit subtraction, writes all arithmetic flags.
    Sub64 {
        dst: u8,
        src: u8,
    },
    /// mov r64, imm32 sign-extended — for loop setup constants.
    Mov64Imm32 {
        reg: u8,
        imm: i32,
    },
    /// jz/jnz with absolute byte target in the decoded slice.
    Jz {
        target: usize,
    },
    Jnz {
        target: usize,
    },
    /// jb/jae with absolute byte target in the decoded slice.  These are
    /// the unsigned carry-flag branches: jb reads CF=1 (the first compare
    /// operand is strictly below the second), jae reads CF=0 (greater or
    /// equal).  The vocabulary admits only their rel32 forms; the rel8
    /// spellings stay fail-closed exactly like every unlisted encoding.
    Jb {
        target: usize,
    },
    Jae {
        target: usize,
    },
    /// Unconditional jump.
    Jmp {
        target: usize,
    },
    /// Direct call rel32 — target is an absolute byte offset within the
    /// decoded slice.  Cross-entry calls resolve against the whole linked
    /// text, so the target may lie outside the calling entry's own span;
    /// validating that target against the callee's span is the audit's
    /// compositional obligation, not the decoder's.
    Call {
        target: usize,
    },
    /// ret — returns to the caller; an exit of the entry's control flow.
    Ret,
}

impl Insn {
    /// Register names for diagnostics, indexed by encoding number.
    pub fn reg64(index: u8) -> &'static str {
        const NAMES: [&str; 16] = [
            "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11",
            "r12", "r13", "r14", "r15",
        ];
        NAMES[index as usize]
    }

    pub fn reg32(index: u8) -> &'static str {
        const NAMES: [&str; 16] = [
            "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d",
            "r12d", "r13d", "r14d", "r15d",
        ];
        NAMES[index as usize]
    }
}

impl fmt::Display for Insn {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Xor32 { dst, src } => {
                write!(f, "xor {}, {}", Self::reg32(*dst), Self::reg32(*src))
            }
            Self::Test64 { a, b } => write!(f, "test {}, {}", Self::reg64(*a), Self::reg64(*b)),
            Self::Test32 { a, b } => write!(f, "test {}, {}", Self::reg32(*a), Self::reg32(*b)),
            Self::Cmp32 { left, right } => {
                write!(f, "cmp {}, {}", Self::reg32(*left), Self::reg32(*right))
            }
            Self::Sub32 { dst, src } => {
                write!(f, "sub {}, {}", Self::reg32(*dst), Self::reg32(*src))
            }
            Self::Cmov32 {
                condition,
                dst,
                src,
            } => {
                let mnemonic = match condition {
                    CmovCondition::AboveEqual => "cmovae",
                    CmovCondition::Nonzero => "cmovnz",
                    CmovCondition::Sign => "cmovs",
                };
                write!(
                    f,
                    "{} {}, {}",
                    mnemonic,
                    Self::reg32(*dst),
                    Self::reg32(*src)
                )
            }
            Self::MovzxLoad8 { dst32, base, disp } => {
                if *disp == 0 {
                    write!(
                        f,
                        "movzx {}, byte [{}]",
                        Self::reg32(*dst32),
                        Self::reg64(*base)
                    )
                } else {
                    write!(
                        f,
                        "movzx {}, byte [{}+{}]",
                        Self::reg32(*dst32),
                        Self::reg64(*base),
                        disp
                    )
                }
            }
            Self::Mov64 { dst, src } => {
                write!(f, "mov {}, {}", Self::reg64(*dst), Self::reg64(*src))
            }
            Self::Add64 { dst, src } => {
                write!(f, "add {}, {}", Self::reg64(*dst), Self::reg64(*src))
            }
            Self::Sub64 { dst, src } => {
                write!(f, "sub {}, {}", Self::reg64(*dst), Self::reg64(*src))
            }
            Self::Add32 { dst, src } => {
                write!(f, "add {}, {}", Self::reg32(*dst), Self::reg32(*src))
            }
            Self::Inc64 { reg } => write!(f, "inc {}", Self::reg64(*reg)),
            Self::Dec64 { reg } => write!(f, "dec {}", Self::reg64(*reg)),
            Self::And32Imm { reg, imm } => write!(f, "and {}, {}", Self::reg32(*reg), imm),
            Self::Neg32 { reg } => write!(f, "neg {}", Self::reg32(*reg)),
            Self::Not32 { reg } => write!(f, "not {}", Self::reg32(*reg)),
            Self::Mov32 { dst, src } => {
                write!(f, "mov {}, {}", Self::reg32(*dst), Self::reg32(*src))
            }
            Self::Mov32Imm { reg, imm } => write!(f, "mov {}, {}", Self::reg32(*reg), imm),
            Self::Shr32 { reg, imm } => write!(f, "shr {}, {}", Self::reg32(*reg), imm),
            Self::Shr64 { reg, imm } => write!(f, "shr {}, {}", Self::reg64(*reg), imm),
            Self::Store8 { base, disp, src8 } => {
                let reg8 = [
                    "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b",
                    "r11b", "r12b", "r13b", "r14b", "r15b",
                ][*src8 as usize];
                if *disp == 0 {
                    write!(f, "mov byte [{}], {}", Self::reg64(*base), reg8)
                } else {
                    write!(f, "mov byte [{}+{}], {}", Self::reg64(*base), disp, reg8)
                }
            }
            Self::Mov64Imm32 { reg, imm } => write!(f, "mov {}, {}", Self::reg64(*reg), imm),
            Self::Jz { target } => write!(f, "jz {target:#x}"),
            Self::Jnz { target } => write!(f, "jnz {target:#x}"),
            Self::Jb { target } => write!(f, "jb {target:#x}"),
            Self::Jae { target } => write!(f, "jae {target:#x}"),
            Self::Jmp { target } => write!(f, "jmp {target:#x}"),
            Self::Call { target } => write!(f, "call {target:#x}"),
            Self::Ret => write!(f, "ret"),
        }
    }
}

/// One decoded instruction with its byte offset and exact length.
#[derive(Debug, Clone)]
pub struct Placed {
    pub offset: usize,
    pub length: usize,
    pub insn: Insn,
}

/// The decode failure classification: `Unsupported` is a definitive verdict
/// about the byte sequence (not a solver timeout) — the bytes are outside
/// the checkable vocabulary.
#[derive(Debug, Clone)]
pub struct Unsupported {
    pub offset: usize,
    pub bytes: Vec<u8>,
    pub reason: String,
}

impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(
            f,
            "unsupported instruction at byte {:#x}: {} ({})",
            self.offset,
            self.bytes
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<Vec<_>>()
                .join(""),
            self.reason
        )
    }
}

fn unsupported(offset: usize, bytes: &[u8], reason: &str) -> Unsupported {
    Unsupported {
        offset,
        bytes: bytes.iter().take(8).copied().collect(),
        reason: reason.into(),
    }
}

/// REX prefix decomposition: returns (w, r, x, b, rest).
fn rex(bytes: &[u8]) -> (bool, bool, bool, bool, &[u8]) {
    if let Some(first) = bytes.first() {
        if (0x40..0x50).contains(first) {
            return (
                first & 8 != 0,
                first & 4 != 0,
                first & 2 != 0,
                first & 1 != 0,
                &bytes[1..],
            );
        }
    }
    (false, false, false, false, bytes)
}

/// Decode a modrm byte in the register-direct mode; returns (reg, rm).
fn modrm_direct(byte: u8) -> Option<(u8, u8)> {
    if byte & 0xc0 != 0xc0 {
        return None;
    }
    Some(((byte >> 3) & 7, byte & 7))
}

/// Decode the complete instruction at `bytes[0..]`, returning the
/// instruction and its exact byte length.  Fail-closed: anything outside
/// the vocabulary is Err.
pub fn decode_one(at: usize, bytes: &[u8]) -> Result<(Insn, usize), Unsupported> {
    let fail = |reason: &str| Err(unsupported(at, bytes, reason));
    if bytes.is_empty() {
        return fail("unexpected end of bytes");
    }
    let (w, r, _x, b, rest) = rex(bytes);
    let rex_len = bytes.len() - rest.len();
    if rest.is_empty() {
        return fail("lone REX prefix with no opcode");
    }
    let op = rest[0];

    // ret
    if rex_len == 0 && op == 0xc3 {
        return Ok((Insn::Ret, 1));
    }
    // xor r32, r32 — 31 /r (no REX.W)
    if !w && op == 0x31 {
        if rest.len() < 2 {
            return fail("truncated xor");
        }
        if let Some((reg, rm)) = modrm_direct(rest[1]) {
            let dst = rm | if b { 8 } else { 0 };
            let src = reg | if r { 8 } else { 0 };
            return Ok((Insn::Xor32 { dst, src }, rex_len + 2));
        }
        return fail("xor with memory operand is outside the vocabulary");
    }
    // cmp r32, r32 — 39 /r (no REX.W).  The first text operand is rm.
    if !w && op == 0x39 {
        if rest.len() < 2 {
            return fail("truncated cmp");
        }
        if let Some((reg, rm)) = modrm_direct(rest[1]) {
            let left = rm | if b { 8 } else { 0 };
            let right = reg | if r { 8 } else { 0 };
            return Ok((Insn::Cmp32 { left, right }, rex_len + 2));
        }
        return fail("cmp with memory operand is outside the vocabulary");
    }
    // sub r32, r32 — 29 /r (no REX.W), same operand layout as cmp.
    if !w && op == 0x29 {
        if rest.len() < 2 {
            return fail("truncated sub32");
        }
        if let Some((reg, rm)) = modrm_direct(rest[1]) {
            let dst = rm | if b { 8 } else { 0 };
            let src = reg | if r { 8 } else { 0 };
            return Ok((Insn::Sub32 { dst, src }, rex_len + 2));
        }
        return fail("sub32 with memory operand is outside the vocabulary");
    }
    // test r32, r32 — 85 /r (no REX.W).
    if !w && op == 0x85 {
        if rest.len() < 2 {
            return fail("truncated test32");
        }
        if let Some((reg, rm)) = modrm_direct(rest[1]) {
            let a = rm | if b { 8 } else { 0 };
            let bb = reg | if r { 8 } else { 0 };
            return Ok((Insn::Test32 { a, b: bb }, rex_len + 2));
        }
        return fail("test32 with memory operand is outside the vocabulary");
    }
    // cmovcc r32, r32 — 0f 43/45/48 /r, register-direct only.  The modrm
    // reg field is the destination, rm the source.
    if !w && op == 0x0f && matches!(rest.get(1), Some(0x43 | 0x45 | 0x48)) {
        if rest.len() < 3 {
            return fail("truncated cmov");
        }
        let condition = match rest[1] {
            0x43 => CmovCondition::AboveEqual,
            0x45 => CmovCondition::Nonzero,
            0x48 => CmovCondition::Sign,
            _ => unreachable!(),
        };
        if let Some((reg, rm)) = modrm_direct(rest[2]) {
            let dst = reg | if r { 8 } else { 0 };
            let src = rm | if b { 8 } else { 0 };
            return Ok((
                Insn::Cmov32 {
                    condition,
                    dst,
                    src,
                },
                rex_len + 3,
            ));
        }
        return fail("cmov with memory operand is outside the vocabulary");
    }
    // test r64, r64 — REX.W 85 /r
    if w && op == 0x85 {
        if rest.len() < 2 {
            return fail("truncated test");
        }
        if let Some((reg, rm)) = modrm_direct(rest[1]) {
            let a = rm | if b { 8 } else { 0 };
            let bb = reg | if r { 8 } else { 0 };
            return Ok((Insn::Test64 { a, b: bb }, rex_len + 2));
        }
        return fail("test with memory operand is outside the vocabulary");
    }
    // add r32, r32 — 01 /r (no REX.W)
    if !w && op == 0x01 {
        if rest.len() < 2 {
            return fail("truncated add");
        }
        if let Some((reg, rm)) = modrm_direct(rest[1]) {
            let dst = rm | if b { 8 } else { 0 };
            let src = reg | if r { 8 } else { 0 };
            return Ok((Insn::Add32 { dst, src }, rex_len + 2));
        }
        return fail("add with memory operand is outside the vocabulary");
    }
    // mov r32, r32 - 89 /r register-direct WITHOUT REX.W: the width-32
    // write zero-extends, which is exactly the representation discipline.
    if !w && op == 0x89 {
        if rest.len() < 2 {
            return fail("truncated mov");
        }
        if let Some((reg, rm)) = modrm_direct(rest[1]) {
            let dst = rm | if b { 8 } else { 0 };
            let src = reg | if r { 8 } else { 0 };
            return Ok((Insn::Mov32 { dst, src }, rex_len + 2));
        }
        return fail("mov with memory operand is outside the vocabulary");
    }
    // mov r32, imm32 - b8+rd io, with REX.B extending the register.
    if !w && 0xb8 <= op && op <= 0xbf {
        if rest.len() < 5 {
            return fail("truncated mov immediate");
        }
        let reg = (op - 0xb8) | if b { 8 } else { 0 };
        let imm = u32::from_le_bytes([rest[1], rest[2], rest[3], rest[4]]);
        return Ok((Insn::Mov32Imm { reg, imm }, rex_len + 5));
    }
    // mov r64, r64 — REX.W 89 /r in register-direct mode.
    if w && op == 0x89 {
        if rest.len() < 2 {
            return fail("truncated mov");
        }
        if let Some((reg, rm)) = modrm_direct(rest[1]) {
            let dst = rm | if b { 8 } else { 0 };
            let src = reg | if r { 8 } else { 0 };
            return Ok((Insn::Mov64 { dst, src }, rex_len + 2));
        }
        return fail("mov with memory operand is outside the vocabulary");
    }
    // add r64, r64 — REX.W 01 /r in register-direct mode.
    if w && op == 0x01 {
        if rest.len() < 2 {
            return fail("truncated add");
        }
        if let Some((reg, rm)) = modrm_direct(rest[1]) {
            let dst = rm | if b { 8 } else { 0 };
            let src = reg | if r { 8 } else { 0 };
            return Ok((Insn::Add64 { dst, src }, rex_len + 2));
        }
        return fail("add with memory operand is outside the vocabulary");
    }
    // sub r64, r64 — REX.W 29 /r in register-direct mode.
    if w && op == 0x29 {
        if rest.len() < 2 {
            return fail("truncated sub64");
        }
        if let Some((reg, rm)) = modrm_direct(rest[1]) {
            let dst = rm | if b { 8 } else { 0 };
            let src = reg | if r { 8 } else { 0 };
            return Ok((Insn::Sub64 { dst, src }, rex_len + 2));
        }
        return fail("sub64 with memory operand is outside the vocabulary");
    }
    // inc/dec r64 — REX.W ff /0 or /1
    if w && op == 0xff {
        if rest.len() < 2 {
            return fail("truncated inc/dec");
        }
        if let Some((group, rm)) = modrm_direct(rest[1]) {
            let reg = rm | if b { 8 } else { 0 };
            return match group {
                0 => Ok((Insn::Inc64 { reg }, rex_len + 2)),
                1 => Ok((Insn::Dec64 { reg }, rex_len + 2)),
                _ => fail("ff-group other than inc/dec is outside the vocabulary"),
            };
        }
        return fail("inc/dec with memory operand is outside the vocabulary");
    }
    // movzx r32, byte [r64] — 0f b6 /r with mod=00, rm != 4/5 (no SIB, no
    // rip-relative in this vocabulary).
    if !w && op == 0x0f && rest.len() >= 3 && rest[1] == 0xb6 {
        let modrm = rest[2];
        if modrm & 7 != 4 && (modrm & 0xc0 == 0 && modrm & 7 != 5 || modrm & 0xc0 == 0x40) {
            let base = (modrm & 7) | if b { 8 } else { 0 };
            let dst32 = ((modrm >> 3) & 7) | if r { 8 } else { 0 };
            let disp = if modrm & 0xc0 == 0x40 {
                if rest.len() < 4 {
                    return fail("truncated movzx displacement");
                }
                rest[3] as i8
            } else {
                0
            };
            let len = rex_len + if modrm & 0xc0 == 0x40 { 4 } else { 3 };
            return Ok((Insn::MovzxLoad8 { dst32, base, disp }, len));
        }
        return fail("movzx addressing form is outside the vocabulary");
    }
    // and r32, imm32 - 81 /4 id (no REX.W).  The byte-extraction mask 255
    // requires this form: the 83 imm8 form sign-extends, so 0xff would be
    // the identity mask, never the byte extraction.
    if !w && op == 0x81 {
        if rest.len() < 6 {
            return fail("truncated and");
        }
        if let Some((4, rm)) = modrm_direct(rest[1]) {
            let reg = rm | if b { 8 } else { 0 };
            let imm = u32::from_le_bytes([rest[2], rest[3], rest[4], rest[5]]);
            return Ok((Insn::And32Imm { reg, imm }, rex_len + 6));
        }
        return fail("81-group other than and is outside the vocabulary");
    }
    // neg r32 - f7 /3 with mod=11.  Only the register-direct form is in
    // the vocabulary; memory operands and the other f7 group members
    // (test/not/mul/imul/div/idiv) stay fail-closed.
    if !w && op == 0xf7 {
        if rest.len() < 2 {
            return fail("truncated neg");
        }
        if let Some((3, rm)) = modrm_direct(rest[1]) {
            let reg = rm | if b { 8 } else { 0 };
            return Ok((Insn::Neg32 { reg }, rex_len + 2));
        }
        if let Some((2, rm)) = modrm_direct(rest[1]) {
            let reg = rm | if b { 8 } else { 0 };
            return Ok((Insn::Not32 { reg }, rex_len + 2));
        }
        return fail("f7-group other than neg/not is outside the vocabulary");
    }
    // and r32, imm8 - 83 /4 ib, the short form real assemblers prefer
    // when the immediate fits a byte.  The immediate sign-extends to 32
    // bits exactly per the ISA: the decoded imm is the sign-extended
    // value, so mask 1 is exactly 1 while byte 0xff would be the
    // identity mask 0xffffffff - never a byte extraction, which is why
    // the extraction shape uses the 81 form.
    if !w && op == 0x83 {
        if rest.len() < 3 {
            return fail("truncated and");
        }
        if let Some((4, rm)) = modrm_direct(rest[1]) {
            let reg = rm | if b { 8 } else { 0 };
            let imm = rest[2] as i8 as i32 as u32;
            return Ok((Insn::And32Imm { reg, imm }, rex_len + 3));
        }
        return fail("83-group other than and is outside the vocabulary");
    }
    // shr r32, 1 — d1 /5, the one-bit short form real assemblers prefer
    // for count-1 shifts.  Semantically identical to c1 with imm 1.
    if !w && op == 0xd1 {
        if rest.len() < 2 {
            return fail("truncated shr");
        }
        if let Some((5, rm)) = modrm_direct(rest[1]) {
            let reg = rm | if b { 8 } else { 0 };
            return Ok((Insn::Shr32 { reg, imm: 1 }, rex_len + 2));
        }
        return fail("d1-group other than shr is outside the vocabulary");
    }
    // shr r32, imm8 — c1 /5 (no REX.W)
    if !w && op == 0xc1 {
        if rest.len() < 3 {
            return fail("truncated shr");
        }
        if let Some((5, rm)) = modrm_direct(rest[1]) {
            let reg = rm | if b { 8 } else { 0 };
            let imm = rest[2];
            if imm == 0 || imm >= 32 {
                return fail("shr count outside 1..32");
            }
            return Ok((Insn::Shr32 { reg, imm }, rex_len + 3));
        }
        return fail("c1-group other than shr is outside the vocabulary");
    }
    // shr r64, 1 - d1 /5 with REX.W: the one-bit short form, full width.
    if w && op == 0xd1 {
        if rest.len() < 2 {
            return fail("truncated shr");
        }
        if let Some((5, rm)) = modrm_direct(rest[1]) {
            let reg = rm | if b { 8 } else { 0 };
            return Ok((Insn::Shr64 { reg, imm: 1 }, rex_len + 2));
        }
        return fail("d1-group other than shr is outside the vocabulary");
    }
    // shr r64, imm8 - c1 /5 with REX.W: same group, full width.
    if w && op == 0xc1 {
        if rest.len() < 3 {
            return fail("truncated shr");
        }
        if let Some((5, rm)) = modrm_direct(rest[1]) {
            let reg = rm | if b { 8 } else { 0 };
            let imm = rest[2];
            if imm == 0 || imm >= 64 {
                return fail("shr count outside 1..64");
            }
            return Ok((Insn::Shr64 { reg, imm }, rex_len + 3));
        }
        return fail("c1-group other than shr is outside the vocabulary");
    }
    // mov byte [r64 + disp8], r8 — 88 /r, mod 00 (disp 0) or 01 (disp8),
    // rm != 4/5.
    if op == 0x88 {
        if rest.len() < 2 {
            return fail("truncated store");
        }
        let modrm = rest[1];
        let mode = modrm >> 6;
        if modrm & 7 != 4 && modrm & 7 != 5 && (mode == 0 || mode == 1) {
            // Without a REX prefix, byte-register numbers 4..=7 are the
            // HIGH bytes AH/CH/DH/BH — not the low bytes of rsp/rbp/rsi/rdi
            // the flat register model would assume.  Reject them: the
            // honest encoding for byte stores from those registers carries
            // any REX prefix, which rebinds 4..=7 to SPL/BPL/SIL/DIL.
            if rex_len == 0 && (4..=7).contains(&((modrm >> 3) & 7)) {
                return fail(
                    "high-byte register (AH/CH/DH/BH) byte stores are outside the vocabulary",
                );
            }
            let base = (modrm & 7) | if b { 8 } else { 0 };
            let src8 = ((modrm >> 3) & 7) | if r { 8 } else { 0 };
            let (disp, length) = if mode == 1 {
                if rest.len() < 3 {
                    return fail("truncated store displacement");
                }
                (rest[2] as i8, rex_len + 3)
            } else {
                (0i8, rex_len + 2)
            };
            return Ok((Insn::Store8 { base, disp, src8 }, length));
        }
        return fail("store addressing form is outside the vocabulary");
    }
    // mov r64, imm32 — REX.W c7 /0 (sign-extended imm32)
    if w && op == 0xc7 {
        if rest.len() < 6 {
            return fail("truncated mov imm32");
        }
        if let Some((0, rm)) = modrm_direct(rest[1]) {
            let reg = rm | if b { 8 } else { 0 };
            let imm = i32::from_le_bytes([rest[2], rest[3], rest[4], rest[5]]);
            return Ok((Insn::Mov64Imm32 { reg, imm }, rex_len + 6));
        }
        return fail("mov imm32 with memory operand is outside the vocabulary");
    }
    // Branches: rel8 (eb, 74, 75) and rel32 (e9, 0f 82/83/84/85).
    // Targets are resolved to absolute offsets in the decoded slice.
    let branch =
        |op_len: usize, disp: i64, kind: fn(usize) -> Insn| -> Result<(Insn, usize), Unsupported> {
            let length = rex_len + op_len;
            let next = at + length;
            let target = next as i64 + disp;
            if target < 0 {
                return fail("branch target before the slice");
            }
            Ok((kind(target as usize), length))
        };
    if rex_len == 0 {
        match op {
            0xeb if rest.len() >= 2 => {
                return branch(2, rest[1] as i8 as i64, |target| Insn::Jmp { target });
            }
            0x74 if rest.len() >= 2 => {
                return branch(2, rest[1] as i8 as i64, |target| Insn::Jz { target });
            }
            0x75 if rest.len() >= 2 => {
                return branch(2, rest[1] as i8 as i64, |target| Insn::Jnz { target });
            }
            0xe9 if rest.len() >= 5 => {
                let disp = i32::from_le_bytes([rest[1], rest[2], rest[3], rest[4]]) as i64;
                return branch(5, disp, |target| Insn::Jmp { target });
            }
            0x0f if rest.len() >= 6 && rest[1] == 0x82 => {
                let disp = i32::from_le_bytes([rest[2], rest[3], rest[4], rest[5]]) as i64;
                return branch(6, disp, |target| Insn::Jb { target });
            }
            0x0f if rest.len() >= 6 && rest[1] == 0x83 => {
                let disp = i32::from_le_bytes([rest[2], rest[3], rest[4], rest[5]]) as i64;
                return branch(6, disp, |target| Insn::Jae { target });
            }
            0x0f if rest.len() >= 6 && rest[1] == 0x84 => {
                let disp = i32::from_le_bytes([rest[2], rest[3], rest[4], rest[5]]) as i64;
                return branch(6, disp, |target| Insn::Jz { target });
            }
            0x0f if rest.len() >= 6 && rest[1] == 0x85 => {
                let disp = i32::from_le_bytes([rest[2], rest[3], rest[4], rest[5]]) as i64;
                return branch(6, disp, |target| Insn::Jnz { target });
            }
            0xe8 if rest.len() >= 5 => {
                let disp = i32::from_le_bytes([rest[1], rest[2], rest[3], rest[4]]) as i64;
                return branch(5, disp, |target| Insn::Call { target });
            }
            _ => {}
        }
    }
    fail("byte sequence is outside the vocabulary")
}

/// Decode a complete slice linearly.  Every byte must decode as exactly one
/// instruction with no gaps and no trailing data — the final artifact's
/// entry body is consumed whole.
pub fn decode_all(bytes: &[u8]) -> Result<Vec<Placed>, Unsupported> {
    let mut placed = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let (insn, length) = decode_one(at, &bytes[at..])?;
        placed.push(Placed {
            offset: at,
            length,
            insn,
        });
        at += length;
    }
    Ok(placed)
}

/// A basic block: a maximal straight-line instruction run.
#[derive(Debug)]
pub struct Block {
    pub start: usize,
    /// Instructions in order; the last may be a branch or ret.
    pub instructions: Vec<Placed>,
}

/// The control-flow graph over final bytes.
#[derive(Debug)]
pub struct Cfg {
    pub blocks: Vec<Block>,
    /// Edges as (from block, to block).  Conditional branches have two
    /// edges — every edge is represented, per the B2 completion condition.
    pub edges: Vec<(usize, usize)>,
    /// Natural loops: back-edge target (loop head block) with the latch
    /// block.  Only single-latch natural loops are supported; anything else
    /// is a hard error at construction.
    pub loops: Vec<NaturalLoop>,
    /// Blocks that end in ret — every exit of the entry.
    pub exits: Vec<usize>,
    pub block_of_offset: BTreeMap<usize, usize>,
}

#[derive(Debug)]
pub struct NaturalLoop {
    pub head: usize,
    pub latch: usize,
    /// All blocks belonging to the loop body, computed by backward reach
    /// from latch to head.
    pub body: BTreeSet<usize>,
}

/// Build the CFG from decoded instructions.  Rejects:
/// - branch targets that land mid-instruction or outside the slice,
/// - cycles that are not single-entry natural loops (irreducible or
///   multi-latch control flow),
/// - entries with no exit at all.
pub fn build_cfg(instructions: &[Placed], total_len: usize) -> Result<Cfg, String> {
    if instructions.is_empty() {
        return Err("empty instruction sequence".into());
    }
    let at_index: BTreeMap<usize, usize> = instructions
        .iter()
        .enumerate()
        .map(|(i, p)| (p.offset, i))
        .collect();

    // Validate every branch target lands exactly on an instruction boundary.
    for placed in instructions {
        let targets: Vec<usize> = match &placed.insn {
            Insn::Jz { target }
            | Insn::Jnz { target }
            | Insn::Jb { target }
            | Insn::Jae { target }
            | Insn::Jmp { target } => vec![*target],
            _ => vec![],
        };
        for target in targets {
            if !at_index.contains_key(&target) {
                return Err(format!(
                    "branch target {target:#x} is not an instruction boundary \
                     (mid-instruction or outside the slice) — rejected"
                ));
            }
        }
    }

    // Block leaders: entry, branch targets, and fall-throughs after branches.
    let mut leaders = BTreeSet::new();
    leaders.insert(instructions[0].offset);
    for (i, placed) in instructions.iter().enumerate() {
        let is_branch = matches!(
            placed.insn,
            Insn::Jz { .. }
                | Insn::Jnz { .. }
                | Insn::Jb { .. }
                | Insn::Jae { .. }
                | Insn::Jmp { .. }
                | Insn::Ret
        );
        if is_branch && i + 1 < instructions.len() {
            leaders.insert(instructions[i + 1].offset);
        }
        match &placed.insn {
            Insn::Jz { target }
            | Insn::Jnz { target }
            | Insn::Jb { target }
            | Insn::Jae { target }
            | Insn::Jmp { target } => {
                leaders.insert(*target);
            }
            _ => {}
        }
    }

    // Form blocks.
    let mut blocks: Vec<Block> = Vec::new();
    let mut block_of_offset = BTreeMap::new();
    let mut current: Vec<Placed> = Vec::new();
    for placed in instructions.iter().cloned() {
        if leaders.contains(&placed.offset) && !current.is_empty() {
            let start = current[0].offset;
            block_of_offset.insert(start, blocks.len());
            blocks.push(Block {
                start,
                instructions: std::mem::take(&mut current),
            });
        }
        current.push(placed);
    }
    if !current.is_empty() {
        let start = current[0].offset;
        block_of_offset.insert(start, blocks.len());
        blocks.push(Block {
            start,
            instructions: current,
        });
    }

    // Edges: conditional fall-through + taken; jmp taken only; ret none.
    let mut edges = Vec::new();
    let block_index_of = |offset: usize| -> Result<usize, String> {
        // The block containing this offset is the latest leader at or below it.
        blocks
            .iter()
            .position(|b| {
                b.start <= offset
                    && offset < b.start + b.instructions.iter().map(|p| p.length).sum::<usize>()
            })
            .ok_or_else(|| format!("offset {offset:#x} is in no block"))
    };
    for (bi, block) in blocks.iter().enumerate() {
        let last = block.instructions.last().expect("non-empty block");
        let fall_through = last.offset + last.length;
        match &last.insn {
            Insn::Jz { target }
            | Insn::Jnz { target }
            | Insn::Jb { target }
            | Insn::Jae { target } => {
                if fall_through < total_len {
                    edges.push((bi, block_index_of(fall_through)?));
                }
                edges.push((bi, block_index_of(*target)?));
            }
            Insn::Jmp { target } => {
                edges.push((bi, block_index_of(*target)?));
            }
            Insn::Ret => {}
            _ => {
                if fall_through < total_len {
                    edges.push((bi, block_index_of(fall_through)?));
                }
            }
        }
    }

    // Dominators, by iterative dataflow.  A genuine natural-loop back edge
    // is an edge whose target dominates its source; backward-in-layout
    // edges failing that test are irreducible control flow and rejected.
    let count = blocks.len();
    let mut dominators: Vec<BTreeSet<usize>> = vec![(0..count).collect(); count];
    dominators[0] = BTreeSet::from([0]);
    loop {
        let mut changed = false;
        for node in 1..count {
            let preds: Vec<usize> = edges
                .iter()
                .filter(|&&(_, b)| b == node)
                .map(|&(a, _)| a)
                .collect();
            let mut next = if preds.is_empty() {
                BTreeSet::new()
            } else {
                let mut acc = dominators[preds[0]].clone();
                for pred in &preds[1..] {
                    acc = acc.intersection(&dominators[*pred]).copied().collect();
                }
                acc
            };
            next.insert(node);
            if next != dominators[node] {
                dominators[node] = next;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Classify every backward-in-layout edge: dominance back edge or
    // rejection.  Multi-latch loops are rejected as well.
    let mut loops = Vec::new();
    let mut heads = BTreeSet::new();
    for &(from, to) in &edges {
        if blocks[to].start <= blocks[from].start {
            if !dominators[from].contains(&to) {
                return Err(format!(
                    "backward edge from block {:#x} to {:#x} is not a dominance back edge — \
                     irreducible or multi-entry control flow, rejected",
                    blocks[from].start, blocks[to].start
                ));
            }
            if !heads.insert(to) {
                return Err(
                    "multi-latch loop: more than one back edge to the same head — rejected".into(),
                );
            }
            // Body: backward reachability from latch, stopping at the head.
            let mut body = BTreeSet::new();
            let mut work = vec![from];
            body.insert(to);
            while let Some(node) = work.pop() {
                if body.insert(node) && node != to {
                    for &(a, b) in &edges {
                        if b == node && !body.contains(&a) {
                            work.push(a);
                        }
                    }
                }
            }
            loops.push(NaturalLoop {
                head: to,
                latch: from,
                body,
            });
        }
    }

    let exits: Vec<usize> = blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| matches!(b.instructions.last().map(|p| &p.insn), Some(Insn::Ret)))
        .map(|(i, _)| i)
        .collect();
    if exits.is_empty() {
        return Err("no exit block (ret) — the entry never returns".into());
    }

    // Every block end must be a defined transfer: fall-through past the
    // final byte without ret/branch is a rejection, not an implicit exit.
    for block in &blocks {
        let last = block.instructions.last().expect("non-empty");
        let defined = matches!(
            last.insn,
            Insn::Jz { .. }
                | Insn::Jnz { .. }
                | Insn::Jb { .. }
                | Insn::Jae { .. }
                | Insn::Jmp { .. }
                | Insn::Ret
        );
        if !defined && last.offset + last.length >= total_len {
            return Err("control falls off the end of the final bytes — not a defined exit".into());
        }
    }

    Ok(Cfg {
        blocks,
        edges,
        loops,
        exits,
        block_of_offset,
    })
}

#[cfg(test)]
mod tests {
    #[test]
    fn rejects_high_byte_register_stores_without_rex() {
        // 88 37 would be mov [rdi], dh on real hardware — the flat model
        // cannot represent it, so it must be rejected rather than
        // misdecoded as a store from sil.
        assert!(decode_all(&[0x88, 0x37, 0xc3]).is_err());
        // With any REX prefix the same reg number is sil — representable.
        assert!(decode_all(&[0x40, 0x88, 0x37, 0xc3]).is_ok());
    }

    #[test]
    fn decodes_neg_and_rejects_f7_group_relatives() {
        // neg eax = f7 d8; neg ecx = f7 d9; neg r8d = 41 f7 d8.
        let placed = decode_all(&[0xf7, 0xd8, 0xc3]).expect("neg eax decodes");
        assert!(matches!(placed[0].insn, Insn::Neg32 { reg: 0 }));
        assert_eq!(placed[0].length, 2);
        let placed = decode_all(&[0x41, 0xf7, 0xd8, 0xc3]).expect("neg r8d decodes");
        assert!(matches!(placed[0].insn, Insn::Neg32 { reg: 8 }));
        assert_eq!(placed[0].length, 3);
        let placed = decode_all(&[0xf7, 0xd0, 0xc3]).expect("not eax decodes");
        assert!(matches!(placed[0].insn, Insn::Not32 { reg: 0 }));
        assert!(decode_all(&[0xf7, 0x18, 0xc3]).is_err());
    }

    #[test]
    fn decodes_call_mov64_add64() {
        // mov rdi, r8 (4c 89 c7) ; add rdi, rdx (48 01 d7) ; call +0 (e8 00 00 00 00)
        let bytes = [0x4c, 0x89, 0xc7, 0x48, 0x01, 0xd7, 0xe8, 0, 0, 0, 0];
        let placed = decode_all(&bytes).expect("decodes");
        assert!(matches!(placed[0].insn, Insn::Mov64 { dst: 7, src: 8 }));
        assert!(matches!(placed[1].insn, Insn::Add64 { dst: 7, src: 2 }));
        assert!(matches!(placed[2].insn, Insn::Call { target: 11 }));
    }

    use super::*;

    /// The byte_sum loop body encoding, matching the pinned bytes in
    /// examples/byte-sum.amber with branches assembled manually:
    ///   xor eax, eax        31 c0
    ///   test rdx, rdx       48 85 d2
    ///   jz store            74 xx
    ///  again:
    ///   movzx r8d, byte [rsi]  44 0f b6 06
    ///   add eax, r8d        44 01 c0
    ///   inc rsi             48 ff c6
    ///   dec rdx             48 ff ca
    ///   jnz again           75 xx
    ///  store:
    ///   mov byte [rdi], al  88 07
    ///   ret                 c3
    fn byte_sum_fragment() -> Vec<u8> {
        // Layout: 0: xor(2) 2: test(3) 5: jz(2)->19 7: movzx(4) 11: add(3)
        // 14: inc(3) 17: dec(3) 20: jnz(2)->7 22: store(2) 24: ret(1)
        let jz_disp = 22 - 7; // target 22, next 7
        let jnz_disp = 7i32 - 22; // target 7, next 22
        vec![
            0x31,
            0xc0, // xor eax, eax
            0x48,
            0x85,
            0xd2, // test rdx, rdx
            0x74,
            jz_disp as u8, // jz store
            0x44,
            0x0f,
            0xb6,
            0x06, // movzx r8d, byte [rsi]
            0x44,
            0x01,
            0xc0, // add eax, r8d
            0x48,
            0xff,
            0xc6, // inc rsi
            0x48,
            0xff,
            0xca, // dec rdx
            0x75,
            jnz_disp as i8 as u8, // jnz again
            0x88,
            0x07, // mov byte [rdi], al
            0xc3, // ret
        ]
    }

    #[test]
    fn decodes_rows2_arithmetic_and_displaced_loads() {
        let placed = decode_all(&[
            0x44, 0x29, 0xc1, // sub ecx, r8d
            0xf7, 0xd0, // not eax
            0x44, 0x0f, 0xb6, 0x56, 0x01, // movzx r10d, byte [rsi+1]
            0x49, 0x29, 0xc9, // sub r9, rcx
            0xc3,
        ])
        .expect("rows2 fragment decodes");
        assert!(matches!(placed[0].insn, Insn::Sub32 { dst: 1, src: 8 }));
        assert!(matches!(placed[1].insn, Insn::Not32 { reg: 0 }));
        assert!(matches!(
            placed[2].insn,
            Insn::MovzxLoad8 {
                dst32: 10,
                base: 6,
                disp: 1
            }
        ));
        assert!(matches!(placed[3].insn, Insn::Sub64 { dst: 9, src: 1 }));
    }

    #[test]
    fn decodes_conditional_move_fragment() {
        let bytes = [
            0x39, 0xd9, // cmp ecx, ebx
            0x85, 0xc9, // test ecx, ecx
            0x0f, 0x43, 0xc1, // cmovae eax, ecx
            0x45, 0x0f, 0x45, 0xca, // cmovnz r9d, r10d
            0x41, 0x0f, 0x48, 0xc1, // cmovs eax, r9d
        ];
        let placed = decode_all(&bytes).expect("conditional fragment decodes");
        assert!(matches!(placed[0].insn, Insn::Cmp32 { left: 1, right: 3 }));
        assert!(matches!(placed[1].insn, Insn::Test32 { a: 1, b: 1 }));
        assert!(matches!(
            placed[2].insn,
            Insn::Cmov32 {
                condition: CmovCondition::AboveEqual,
                dst: 0,
                src: 1
            }
        ));
        assert!(matches!(
            placed[3].insn,
            Insn::Cmov32 {
                condition: CmovCondition::Nonzero,
                dst: 9,
                src: 10
            }
        ));
        assert!(matches!(
            placed[4].insn,
            Insn::Cmov32 {
                condition: CmovCondition::Sign,
                dst: 0,
                src: 9
            }
        ));
    }

    #[test]
    fn decodes_byte_sum_fragment_exactly() {
        let bytes = byte_sum_fragment();
        let placed = decode_all(&bytes).expect("fragment decodes");
        assert_eq!(placed.len(), 10);
        assert!(matches!(placed[0].insn, Insn::Xor32 { dst: 0, src: 0 }));
        assert!(matches!(placed[1].insn, Insn::Test64 { a: 2, b: 2 }));
        assert!(matches!(placed[2].insn, Insn::Jz { target: 22 }));
        assert!(matches!(
            placed[3].insn,
            Insn::MovzxLoad8 {
                dst32: 8,
                base: 6,
                disp: 0
            }
        ));
        assert!(matches!(placed[4].insn, Insn::Add32 { dst: 0, src: 8 }));
        assert!(matches!(placed[5].insn, Insn::Inc64 { reg: 6 }));
        assert!(matches!(placed[6].insn, Insn::Dec64 { reg: 2 }));
        assert!(matches!(placed[7].insn, Insn::Jnz { target: 7 }));
        assert!(matches!(
            placed[8].insn,
            Insn::Store8 {
                base: 7,
                disp: 0,
                src8: 0
            }
        ));
        assert!(matches!(placed[9].insn, Insn::Ret));
        // Byte-exact: lengths sum to the slice.
        assert_eq!(placed.iter().map(|p| p.length).sum::<usize>(), bytes.len());
    }

    #[test]
    fn cfg_finds_the_natural_loop() {
        let bytes = byte_sum_fragment();
        let placed = decode_all(&bytes).unwrap();
        let cfg = build_cfg(&placed, bytes.len()).expect("cfg");
        assert_eq!(cfg.loops.len(), 1, "exactly one natural loop");
        assert_eq!(cfg.exits.len(), 1, "exactly one exit");
        // The whole loop body falls in one block: head and latch coincide
        // at the movzx block, which is correct for a single-block loop.
        let natural = &cfg.loops[0];
        assert_eq!(cfg.blocks[natural.head].start, 7);
        assert_eq!(natural.head, natural.latch);
        // Every block end is covered by an edge or is the exit.
        for block in &cfg.blocks {
            let bi = cfg.block_of_offset[&block.start];
            let is_exit = cfg.exits.contains(&bi);
            let has_edge = cfg.edges.iter().any(|&(a, _)| a == bi);
            assert!(
                is_exit || has_edge,
                "block at {:#x} is fully covered",
                block.start
            );
        }
    }

    #[test]
    fn decodes_near_unsigned_branches_and_rejects_rel8_forms() {
        let bytes = [
            0x39, 0xd9, // cmp ecx, ebx
            0x0f, 0x82, 0x00, 0x00, 0x00, 0x00, // jb near +0 (target 8)
            0x0f, 0x83, 0xf4, 0xff, 0xff, 0xff, // jae near -12 (target 2)
        ];
        let placed = decode_all(&bytes).expect("near unsigned branches decode");
        assert!(matches!(placed[1].insn, Insn::Jb { target: 8 }));
        assert!(matches!(placed[2].insn, Insn::Jae { target: 2 }));
        // The scoped vocabulary admits only the rel32 forms.  The rel8
        // encodings remain outside it rather than acquiring a second,
        // separately-audited branch spelling.
        assert!(decode_all(&[0x72, 0x00]).is_err());
        assert!(decode_all(&[0x73, 0x00]).is_err());
    }

    #[test]
    fn cfg_classifies_unsigned_conditional_edges() {
        let bytes = [
            0x39, 0xd9, // 0: cmp ecx, ebx
            0x0f, 0x83, 0x08, 0x00, 0x00, 0x00, // 2: jae near 16
            0x48, 0xff, 0xc1, // 8: inc rcx
            0xe9, 0xf0, 0xff, 0xff, 0xff, // 11: jmp near 0
            0xc3, // 16: ret
        ];
        let placed = decode_all(&bytes).expect("unsigned loop decodes");
        let cfg = build_cfg(&placed, bytes.len()).expect("unsigned loop cfg");
        assert_eq!(cfg.loops.len(), 1);
        assert_eq!(cfg.exits.len(), 1);
        let natural = &cfg.loops[0];
        assert_eq!(cfg.blocks[natural.head].start, 0);
        assert_eq!(cfg.blocks[natural.latch].start, 8);
    }

    #[test]
    fn rejects_out_of_vocabulary_bytes() {
        // int3 (cc) is outside the vocabulary.
        let err = decode_all(&[0xcc]).unwrap_err();
        assert!(err.reason.contains("outside the vocabulary"));
        // Truncated instruction is rejected, never guessed.
        assert!(decode_all(&[0x48]).is_err());
    }

    #[test]
    fn rejects_mid_instruction_branch_targets() {
        // jmp -1 into the middle of itself.
        let bytes = [0xeb, 0xff];
        let placed = decode_all(&bytes).unwrap();
        let err = build_cfg(&placed, bytes.len()).unwrap_err();
        assert!(err.contains("instruction boundary"), "{err}");
    }

    #[test]
    fn rejects_control_falling_off_the_end() {
        // xor eax,eax with no ret afterwards.
        let bytes = [0x31, 0xc0];
        let placed = decode_all(&bytes).unwrap();
        let err = build_cfg(&placed, bytes.len()).unwrap_err();
        assert!(
            err.contains("never returns") || err.contains("falls off"),
            "{err}"
        );
    }

    #[test]
    fn rejects_non_single_entry_loops() {
        // 0: jmp 5 (skip into the loop body past the head)
        // 2: inc rsi ; 5: dec rdx ; 8: jnz 2  -- head at 2, but entry at 5
        let bytes = [
            0xeb, 0x03, // jmp 5
            0x48, 0xff, 0xc6, // inc rsi  (offset 2)
            0x48, 0xff, 0xca, // dec rdx  (offset 5)
            0x75, 0xf8, // jnz 2
            0xc3, // ret
        ];
        let placed = decode_all(&bytes).unwrap();
        let err = build_cfg(&placed, bytes.len()).unwrap_err();
        assert!(
            err.contains("multi-entry") || err.contains("irreducible"),
            "{err}"
        );
    }
}

/// The control-flow character of an instruction, for the effects table.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum Control {
    /// Falls through to the next instruction.
    Linear,
    /// A direct call — atomically abstracted by compositional checking.
    Call,
    /// A conditional or unconditional branch.
    Branch,
    /// Return to the caller.
    Return,
}

/// Everything an instruction touches, as data.  This table is the single
/// source of truth the clobber computation, the ABI-preservation check
/// and the rsp-observation ban are all driven from: the match in
/// `Insn::effects` has no wildcard arm BY DESIGN, so adding a variant to
/// the vocabulary without defining its effects is a compile error, never
/// a silent soundness gap.
#[derive(Debug, Clone)]
pub struct Effects {
    /// Registers whose values the instruction reads.
    pub reads: Vec<u8>,
    /// The register the instruction writes, if any.
    pub writes: Option<u8>,
    /// Memory is read.
    pub memory_read: bool,
    /// Memory is written.
    pub memory_write: bool,
    /// Arithmetic flags are written (any of ZF/SF/CF/OF/PF — the
    /// per-flag detail is irrelevant to every consumer of this table).
    pub flags_write: bool,
    /// Flags are read (conditional moves and branches).
    pub flags_read: bool,
    /// Control-flow character.
    pub control: Control,
}

impl Insn {
    /// The exact effect of every instruction in the vocabulary.  Every
    /// variant is named explicitly — adding an instruction to the enum
    /// without updating this table fails compilation, which is the point.
    pub fn effects(&self) -> Effects {
        let linear = |reads: Vec<u8>, writes: Option<u8>, flags_write: bool| Effects {
            reads,
            writes,
            memory_read: false,
            memory_write: false,
            flags_write,
            flags_read: false,
            control: Control::Linear,
        };
        match self {
            Insn::Xor32 { dst, src } => linear(vec![*dst, *src], Some(*dst), true),
            Insn::Test64 { a, b } | Insn::Test32 { a, b } => linear(vec![*a, *b], None, true),
            Insn::Cmp32 { left, right } => linear(vec![*left, *right], None, true),
            Insn::Sub32 { dst, src } => linear(vec![*dst, *src], Some(*dst), true),
            Insn::Cmov32 { dst, src, .. } => {
                let mut effects = linear(vec![*dst, *src], Some(*dst), false);
                effects.flags_read = true;
                effects
            }
            Insn::MovzxLoad8 { dst32, base, .. } => {
                let mut effects = linear(vec![*base], Some(*dst32), false);
                effects.memory_read = true;
                effects
            }
            Insn::Add32 { dst, src } | Insn::Add64 { dst, src } | Insn::Sub64 { dst, src } => {
                linear(vec![*dst, *src], Some(*dst), true)
            }
            Insn::Inc64 { reg } | Insn::Dec64 { reg } => linear(vec![*reg], Some(*reg), true),
            Insn::Shr32 { reg, .. } | Insn::Shr64 { reg, .. } => {
                linear(vec![*reg], Some(*reg), true)
            }
            Insn::And32Imm { reg, .. } => linear(vec![*reg], Some(*reg), true),
            Insn::Neg32 { reg } => linear(vec![*reg], Some(*reg), true),
            // `not` is the one arithmetic instruction that writes no flags.
            Insn::Not32 { reg } => linear(vec![*reg], Some(*reg), false),
            Insn::Mov32 { dst, src } => linear(vec![*src], Some(*dst), false),
            Insn::Mov32Imm { reg, .. } => linear(vec![], Some(*reg), false),
            Insn::Store8 { base, src8, .. } => {
                let mut effects = linear(vec![*base, *src8], None, false);
                effects.memory_write = true;
                effects
            }
            Insn::Mov64 { dst, src } => linear(vec![*src], Some(*dst), false),
            Insn::Mov64Imm32 { reg, .. } => linear(vec![], Some(*reg), false),
            Insn::Jz { .. } | Insn::Jnz { .. } | Insn::Jb { .. } | Insn::Jae { .. } => Effects {
                reads: vec![],
                writes: None,
                memory_read: false,
                memory_write: false,
                flags_write: false,
                flags_read: true,
                control: Control::Branch,
            },
            Insn::Jmp { .. } => Effects {
                reads: vec![],
                writes: None,
                memory_read: false,
                memory_write: false,
                flags_write: false,
                flags_read: false,
                control: Control::Branch,
            },
            Insn::Call { .. } => Effects {
                reads: vec![],
                writes: None,
                memory_read: false,
                memory_write: false,
                flags_write: false,
                flags_read: false,
                control: Control::Call,
            },
            Insn::Ret => Effects {
                reads: vec![],
                writes: None,
                memory_read: false,
                memory_write: false,
                flags_write: false,
                flags_read: false,
                control: Control::Return,
            },
        }
    }
}
