//! x86-64 backend for the Core IR proof of concept: lowering into the
//! exact encoding vocabulary the independent audit decodes.
//!
//! Generation-side only - the audit re-derives everything from the final
//! bytes; correctness here is convenience, never trust.  The instruction
//! selection is deliberately simple and honest about its limitations:
//!
//! - comparisons are never materialized as `i1` machine state: a `cbr`
//!   whose condition is an equality or narrow unsigned-less-than defined
//!   as the final instruction of the branching block fuses the comparison
//!   into flags plus a conditional jump, while a select fuses it into the
//!   cmp+cmov chain - the only consumption shapes the vocabulary
//!   supports.  The select chain is the ONLY shape data-dependent values
//!   can take: the bounded control-flow discipline admits no
//!   input-dependent branch, so selection is cmov or rejection, never
//!   control flow.  Its fusion is the branch's discipline tightened for
//!   the mid-block position - the comparison immediately precedes the
//!   select and is used nowhere else, so neither emission nor register
//!   recycling can separate the operands from the cmp the chain opens
//!   with, and the uniform scratch-register sequence answers every
//!   aliasing case the allocator can produce.  Signedness enters through
//!   exactly one fused shape: the sign test `slt(x, 0)` at width 32
//!   lowers to the width-32 `test` plus `cmovs` - the width is the
//!   semantics, because the width-64 test latches bit 63, which a
//!   zero-extended width-32 value never sets.  A general signed
//!   comparison (the SF-xor-OF discipline of cmovl) and every
//!   sign-conditioned branch are outside the audit's vocabulary and
//!   reject;
//! - constants are rematerialized at use sites (`mov r32, imm32`, which
//!   zero-extends into the 64-bit register exactly as the machine does);
//!   `add/sub` of one fuse to `inc/dec` - exact value semantics;
//! - parallel copies at branches are real `mov`s with correct cycle
//!   resolution through a scratch register.  Conditional edges are split
//!   structurally: the fallthrough edge's copies sit after the conditional
//!   jump (movs do not disturb the latched flags), while the taken edge's
//!   copies live in a trampoline when they cannot ride that edge.  Copies
//!   into a single-predecessor target sink to the target head instead;
//!   block 0 is deliberately excluded because its implicit caller edge is
//!   a second parameter-binding edge even when the CFG has one backedge;
//! - every `i8`/`i32` value is represented zero-extended in its register:
//!   byte loads are zero-extending, every 32-bit write zero-extends on
//!   x86-64, and additive arithmetic below width 32 masks the carry-out
//!   back to the IR width.  `zext` is therefore a width-32 move; `trunc`
//!   to byte is a move plus exact mask.  Width-32 logical right shift by
//!   a constant in 1..=31 lowers to the exact c1-form machine shift -
//!   zero-extension means no mask follows, and counts outside the range
//!   are rejected rather than hitting the machine's count masking.
//!   Wider truncations, i64 `ult`, i64 select (the cmov chain moves low
//!   halves only), shifts at other widths, and materialized comparisons
//!   are outside the initial backend and rejected rather than
//!   approximated.  Entry parameters are i64-only
//!   except for the contract length parameter whose declared maximum fits
//!   the narrow width: the ABI passes that mathematical length in the full
//!   register, so the domain itself is exactly the zero-extension proof.
//!   Any other narrow entry input would copy or compare stray upper bits
//!   and is rejected rather than sanitized silently.

use crate::coreir::*;
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Reg(pub u8);

pub const RAX: Reg = Reg(0);
pub const RCX: Reg = Reg(1);
pub const RDX: Reg = Reg(2);
pub const RSI: Reg = Reg(6);
pub const RDI: Reg = Reg(7);
pub const R8: Reg = Reg(8);
pub const R9: Reg = Reg(9);
pub const R10: Reg = Reg(10);
pub const R11: Reg = Reg(11);

impl Reg {
    fn high(self) -> bool {
        self.0 >= 8
    }
    fn low3(self) -> u8 {
        self.0 & 7
    }
}

fn reg_name(r: Reg, w: bool) -> String {
    let names64 = [
        "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11",
    ];
    let names32 = [
        "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d",
    ];
    if w {
        names64[r.0 as usize].into()
    } else {
        names32[r.0 as usize].into()
    }
}

fn rex(w: bool, r: bool, x: bool, b: bool) -> u8 {
    0x40 | ((w as u8) << 3) | ((r as u8) << 2) | ((x as u8) << 1) | (b as u8)
}

/// One output line of the lowering.  Position-independent instructions
/// carry their exact byte encoding - the `.amber` annotation mechanism
/// revalidates the text against these bytes at build time, so the two
/// cannot silently diverge.  Branches are symbolic: their displacement
/// encoding is layout-dependent, exactly why the implementation format
/// leaves them unannotated for the assembler to resolve.
#[derive(Debug, Clone)]
pub enum Line {
    Label(String),
    Inst { text: String, bytes: Vec<u8> },
    Branch { text: String },
}

/// One lowered function: the annotated line stream plus the flat machine
/// bytes with branch displacements resolved by this backend's own fixup
/// pass.  The flat bytes are the proof-of-concept demonstration that the
/// backend performs genuine machine-code generation; the line stream is
/// what flows into the artifact-first pipeline.
pub struct Lowered {
    pub lines: Vec<Line>,
    pub bytes: Vec<u8>,
    /// The register homes the allocator chose: SSA value to machine
    /// register encoding number, for every value with a register home.
    /// Constants (rematerialized) and fused comparisons are absent - they
    /// never occupy a register.  This is the placement correspondence the
    /// evidence derivation consumes: the compiler is the evidence's
    /// author, the audit never trusts it, and a wrong table simply
    /// produces a certificate the audit refutes.
    pub homes: std::collections::HashMap<crate::coreir::ValueId, u8>,
}

struct Emit {
    lines: Vec<Line>,
}

impl Emit {
    fn new() -> Self {
        Emit { lines: Vec::new() }
    }
    fn ins(&mut self, bytes: &[u8], asm: String) {
        self.lines.push(Line::Inst {
            text: asm,
            bytes: bytes.to_vec(),
        });
    }
    fn branch(&mut self, asm: String) {
        self.lines.push(Line::Branch { text: asm });
    }
    fn label(&mut self, name: String) {
        self.lines.push(Line::Label(name));
    }
}

fn mov_rr(e: &mut Emit, dst: Reg, src: Reg, w: bool) {
    if dst == src {
        return;
    }
    let need_rex = w || dst.high() || src.high();
    let mut bytes = Vec::new();
    if need_rex {
        bytes.push(rex(w, src.high(), false, dst.high()));
    }
    bytes.push(0x89);
    bytes.push(0xC0 | (src.low3() << 3) | dst.low3());
    e.ins(
        &bytes,
        format!("mov {}, {}", reg_name(dst, w), reg_name(src, w)),
    );
}

fn mov_imm32(e: &mut Emit, dst: Reg, imm: u32) {
    let mut bytes = Vec::new();
    if dst.high() {
        bytes.push(rex(false, false, false, true));
    }
    bytes.push(0xB8 + dst.low3());
    bytes.extend_from_slice(&imm.to_le_bytes());
    e.ins(&bytes, format!("mov {}, {}", reg_name(dst, false), imm));
}

fn binop_rr(e: &mut Emit, opcode: u8, mnemonic: &str, dst: Reg, src: Reg, w: bool) {
    let need_rex = w || dst.high() || src.high();
    let mut bytes = Vec::new();
    if need_rex {
        bytes.push(rex(w, src.high(), false, dst.high()));
    }
    bytes.push(opcode);
    bytes.push(0xC0 | (src.low3() << 3) | dst.low3());
    e.ins(
        &bytes,
        format!("{} {}, {}", mnemonic, reg_name(dst, w), reg_name(src, w)),
    );
}

fn movzx_load(e: &mut Emit, dst: Reg, base: Reg) {
    assert!(
        base.0 != 4 && base.0 != 5 && base.0 != 12 && base.0 != 13,
        "mod=00 addressing through rsp/rbp/r12/r13 needs forms outside the initial backend"
    );
    let modrm = (dst.low3() << 3) | base.low3();
    let mut bytes = vec![0x0f, 0xb6, modrm];
    if dst.high() || base.high() {
        bytes.insert(0, rex(false, dst.high(), false, base.high()));
    }
    e.ins(
        &bytes,
        format!(
            "movzx {}, byte [{}]",
            reg_name(dst, false),
            reg_name(base, true)
        ),
    );
}

fn test_rr(e: &mut Emit, a: Reg, b: Reg) {
    let mut bytes = vec![rex(true, b.high(), false, a.high())];
    bytes.push(0x85);
    bytes.push(0xC0 | (b.low3() << 3) | a.low3());
    e.ins(
        &bytes,
        format!("test {}, {}", reg_name(a, true), reg_name(b, true)),
    );
}

fn cmp_rr(e: &mut Emit, a: Reg, b: Reg) {
    let mut bytes = vec![rex(true, b.high(), false, a.high())];
    bytes.push(0x39);
    bytes.push(0xC0 | (b.low3() << 3) | a.low3());
    e.ins(
        &bytes,
        format!("cmp {}, {}", reg_name(a, true), reg_name(b, true)),
    );
}

/// Width-32 register comparison: no REX.W, exactly the `cmp r32,r32`
/// instruction the audit's unsigned-branch semantics reads.  Narrow IR
/// values are zero-extended in their register homes, so the low-half
/// comparison is exactly their unsigned ordering.
fn cmp32_rr(e: &mut Emit, a: Reg, b: Reg) {
    let need_rex = a.high() || b.high();
    let mut bytes = Vec::new();
    if need_rex {
        bytes.push(rex(false, b.high(), false, a.high()));
    }
    bytes.push(0x39);
    bytes.push(0xC0 | (b.low3() << 3) | a.low3());
    e.ins(
        &bytes,
        format!("cmp {}, {}", reg_name(a, false), reg_name(b, false)),
    );
}

/// Width-32 register test: no REX.W, exactly the `test r32,r32`
/// instruction the audit's sign-flag semantics reads.  The width is the
/// semantics here, never an optimization: the sign flag latches bit 31
/// of the width-32 operation, where the width-64 form would latch bit
/// 63 - always zero on a zero-extended width-32 value, which is a
/// different (and silently dead) condition.
fn test32_rr(e: &mut Emit, a: Reg, b: Reg) {
    let need_rex = a.high() || b.high();
    let mut bytes = Vec::new();
    if need_rex {
        bytes.push(rex(false, b.high(), false, a.high()));
    }
    bytes.push(0x85);
    bytes.push(0xC0 | (b.low3() << 3) | a.low3());
    e.ins(
        &bytes,
        format!("test {}, {}", reg_name(a, false), reg_name(b, false)),
    );
}

/// Width-32 conditional move: `0f 4x /r` with the destination in the
/// modrm reg field and no REX.W - exactly the cmov shape the audit's
/// decoder resolves.  Narrow IR values are zero-extended in their
/// register homes, so moving the low halves moves the values, and the
/// 32-bit write discipline keeps the upper half zero on either arm.
fn cmov32_rr(e: &mut Emit, opcode: u8, mnemonic: &str, dst: Reg, src: Reg) {
    let need_rex = dst.high() || src.high();
    let mut bytes = Vec::new();
    if need_rex {
        bytes.push(rex(false, dst.high(), false, src.high()));
    }
    bytes.push(0x0f);
    bytes.push(opcode);
    bytes.push(0xC0 | (dst.low3() << 3) | src.low3());
    e.ins(
        &bytes,
        format!(
            "{} {}, {}",
            mnemonic,
            reg_name(dst, false),
            reg_name(src, false)
        ),
    );
}

fn incdec(e: &mut Emit, inc: bool, r: Reg) {
    let mut bytes = vec![rex(true, false, false, r.high())];
    bytes.push(0xff);
    bytes.push((if inc { 0xC0 } else { 0xC8 }) | r.low3());
    e.ins(
        &bytes,
        format!("{} {}", if inc { "inc" } else { "dec" }, reg_name(r, true)),
    );
}

// ---------------------------------------------------------------------------
// fused comparisons: the flag emission shared by branches and selects
// ---------------------------------------------------------------------------

/// The comparisons the backend fuses into a consuming branch or select:
/// the comparison instruction itself emits no code, and the consumer
/// emits the flag-establishing instruction exactly where the flags are
/// read.  Operands must still occupy their registers at the consumption
/// point, which the adjacency disciplines of the two consumers guarantee.
#[derive(Clone, Copy, PartialEq, Eq)]
enum FusedComparison {
    Eq,
    Ult,
    SltSign,
}

/// Emit the flag-establishing instruction(s) for one fused comparison.
/// Equality emits at width 64 regardless of the comparison's own width:
/// the representation invariant - every narrow value lives zero-extended
/// in its register - makes the wider test answer exactly the same
/// zero-equality question.  Unsigned less-than instead emits cmp32: CF
/// is the low-half borrow, which is exactly the narrow unsigned ordering
/// under the same zero-extension invariant.  Constants materialize into
/// the scratch register through operand_reg, whose mov-imm32 form the
/// lowering-wide constant guard keeps exact.
fn emit_comparison_flags(
    e: &mut Emit,
    f: &Function,
    alloc: &Allocation,
    comparison: FusedComparison,
    x: ValueId,
    y: ValueId,
) -> Result<(), String> {
    match comparison {
        FusedComparison::Eq => {
            // zero-test idiom when one side is a zero constant
            let zx = const_of(f, x) == Some(0);
            let zy = const_of(f, y) == Some(0);
            if zy {
                let rx = operand_reg(e, f, alloc, x);
                test_rr(e, rx, rx);
            } else if zx {
                let ry = operand_reg(e, f, alloc, y);
                test_rr(e, ry, ry);
            } else {
                let rx = operand_reg(e, f, alloc, x);
                let ry = operand_reg(e, f, alloc, y);
                cmp_rr(e, rx, ry);
            }
        }
        FusedComparison::Ult => {
            let rx = operand_reg(e, f, alloc, x);
            let ry = operand_reg(e, f, alloc, y);
            cmp32_rr(e, rx, ry);
        }
        FusedComparison::SltSign => {
            // test x, x AT WIDTH 32 - exactly the flag-establishing
            // instruction the hand-written absolute-difference artifacts
            // validate: the sign flag latches bit 31 of the operand,
            // which IS the signed-less-than-zero answer at width 32, and
            // the audit's cmovs semantics reads it back as the top-bit
            // extraction.  The width is load-bearing: the width-64 test
            // latches bit 63 instead, which the zero-extended value
            // never sets - a silently dead condition, not the sign test.
            let rx = operand_reg(e, f, alloc, x);
            test32_rr(e, rx, rx);
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// liveness
// ---------------------------------------------------------------------------

struct Liveness {
    live_out: Vec<HashSet<ValueId>>,
}

fn successors(term: &Terminator) -> Vec<BlockId> {
    match term {
        Terminator::Br(t, _) => vec![*t],
        Terminator::Cbr(_, tt, _, ft, _) => vec![*tt, *ft],
        Terminator::Ret(_) => Vec::new(),
    }
}

fn term_uses(term: &Terminator) -> Vec<ValueId> {
    match term {
        Terminator::Br(_, args) => args.clone(),
        Terminator::Cbr(cond, _, ta, _, fa) => {
            let mut v = vec![*cond];
            v.extend(ta.iter().copied());
            v.extend(fa.iter().copied());
            v
        }
        Terminator::Ret(v) => vec![*v],
    }
}

fn liveness(f: &Function) -> Liveness {
    let n = f.blocks.len();
    let mut uses: Vec<HashSet<ValueId>> = vec![HashSet::new(); n];
    let mut defs: Vec<HashSet<ValueId>> = vec![HashSet::new(); n];
    for (b, block) in f.blocks.iter().enumerate() {
        let mut defined: HashSet<ValueId> = HashSet::new();
        for (v, _) in &block.params {
            defined.insert(*v);
            defs[b].insert(*v);
        }
        for inst in &block.insts {
            for operand in inst.op.operands() {
                if !defined.contains(&operand) {
                    uses[b].insert(operand);
                }
            }
            defined.insert(inst.result);
            defs[b].insert(inst.result);
        }
        for v in term_uses(&block.term) {
            if !defined.contains(&v) {
                uses[b].insert(v);
            }
        }
    }
    let mut live_in: Vec<HashSet<ValueId>> = vec![HashSet::new(); n];
    let mut live_out: Vec<HashSet<ValueId>> = vec![HashSet::new(); n];
    loop {
        let mut changed = false;
        for b in (0..n).rev() {
            // Branch arguments are uses AT the terminator, not beyond it:
            // the target block's parameter is a fresh value there, so the
            // argument itself dies at the edge.  Only values a successor
            // uses upward-exposed (live-in) survive the edge as themselves.
            let mut new_out: HashSet<ValueId> = HashSet::new();
            for s in successors(&f.blocks[b].term) {
                for v in &live_in[s as usize] {
                    new_out.insert(*v);
                }
            }
            let mut new_in = uses[b].clone();
            for v in new_out.difference(&defs[b]) {
                new_in.insert(*v);
            }
            if new_in != live_in[b] || new_out != live_out[b] {
                live_in[b] = new_in;
                live_out[b] = new_out;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    Liveness { live_out }
}

// ---------------------------------------------------------------------------
// register allocation - linear scan, honest rejection on pressure
// ---------------------------------------------------------------------------

/// The allocation pool: volatile registers in encoding-friendly order.
/// rsp is untouchable, rbx/rbp stay outside the initial vocabulary, r11
/// is the scratch for copies and constant rematerialization.  rax is in
/// the pool but comes last - the result must land there at return.
// rsi enters the pool alongside the positional ABI registers: it is
// pinned only while the second entry parameter lives, and linear scan
// returns it to the free list exactly like rdx and rcx once that value
// dies.  The two-input map shape's loop body peaks at six simultaneous
// values - four loop-carried cursors/countdown plus the two widened
// bytes at the add - which the pool covers only with rsi included.
const POOL: &[Reg] = &[RSI, RCX, RDX, R8, R9, R10, RAX];
const SCRATCH: Reg = R11;

struct Allocation {
    map: HashMap<ValueId, Reg>,
    /// Copies the entry block must perform before anything else -
    /// `(destination, source)`.  The store discipline uses exactly one:
    /// the first parameter arrives in rdi, and rdi is scratch for the
    /// store shims, so the value moves into the allocation pool up
    /// front.
    entry_copies: Vec<(Reg, Reg)>,
}

fn allocate(f: &Function) -> Result<Allocation, String> {
    let lv = liveness(f);
    // The store discipline: shims clobber rdi and rax at every store
    // point, so neither may hold a live SSA value anywhere.  rax leaves
    // the allocation pool outright; rdi never was in it, but the first
    // entry parameter arrives there - it copies into the pool up front
    // and rdi becomes pure scratch.
    let has_stores = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .any(|i| matches!(i.op, Op::Store8(..)));
    let pool: Vec<Reg> = POOL
        .iter()
        .copied()
        .filter(|r| !(has_stores && *r == RAX))
        .collect();
    let mut map: HashMap<ValueId, Reg> = HashMap::new();
    let mut free: Vec<Reg> = pool.clone();
    let mut entry_copies: Vec<(Reg, Reg)> = Vec::new();
    // ABI pinning: rdi/rsi/rdx/rcx positional - the SysV argument order,
    // covering the output-input-length shape, its prefixes, and the
    // output-input-previous-length shape whose fourth parameter is the
    // length.
    let abi = [RDI, RSI, RDX, RCX];
    for (i, (v, _)) in f.blocks[0].params.iter().enumerate() {
        let reg = abi.get(i).copied().ok_or_else(|| {
            "entry ABI supports at most four parameters in this proof of concept".to_string()
        })?;
        if has_stores && i == 0 {
            // rdi is scratch under the store discipline: the parameter
            // lives in the pool instead, copied at entry.
            let home = free.pop().ok_or_else(|| {
                "register pressure exceeds the proof-of-concept pool at the entry".to_string()
            })?;
            map.insert(*v, home);
            entry_copies.push((home, RDI));
            continue;
        }
        map.insert(*v, reg);
        free.retain(|r| *r != reg);
    }
    for (b, block) in f.blocks.iter().enumerate() {
        if b != 0 {
            for (v, _) in &block.params {
                let reg = free.pop().ok_or_else(|| {
                    format!("register pressure exceeds the proof-of-concept pool at block {b}")
                })?;
                map.insert(*v, reg);
            }
        }
        // last in-block use position per value; terminator uses sit at
        // position insts.len().
        let mut last_use: HashMap<ValueId, usize> = HashMap::new();
        for (i, inst) in block.insts.iter().enumerate() {
            for operand in inst.op.operands() {
                last_use.insert(operand, i);
            }
        }
        for v in term_uses(&block.term) {
            last_use.insert(v, block.insts.len());
        }
        let live_out = &lv.live_out[b];
        let release_if_dead =
            |v: ValueId, pos: usize, free: &mut Vec<Reg>, map: &HashMap<ValueId, Reg>| {
                let last = last_use.get(&v).copied().unwrap_or(0);
                if last <= pos && !live_out.contains(&v) {
                    if let Some(reg) = map.get(&v) {
                        if pool.contains(reg) && !free.contains(reg) {
                            free.push(*reg);
                        }
                    }
                }
            };
        for (i, inst) in block.insts.iter().enumerate() {
            // release dead operands first: the result may reuse a register
            // whose previous tenant dies at exactly this instruction -
            // the machine reads operands before writing the result.
            for operand in inst.op.operands() {
                release_if_dead(operand, i, &mut free, &map);
            }
            // constants rematerialize at use sites and comparisons fuse
            // into their consumer: neither occupies a register.
            if !matches!(
                inst.op,
                Op::Const(..) | Op::Eq(..) | Op::Ult(..) | Op::Slt(..) | Op::Store8(..)
            ) && !map.contains_key(&inst.result)
            {
                let reg = free.pop().ok_or_else(|| {
                    format!("register pressure exceeds the proof-of-concept pool in block {b}")
                })?;
                map.insert(inst.result, reg);
            }
        }
        for v in term_uses(&block.term) {
            release_if_dead(v, block.insts.len(), &mut free, &map);
        }
    }
    Ok(Allocation { map, entry_copies })
}

// ---------------------------------------------------------------------------
// lowering
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq)]
enum Src {
    R(Reg),
    K(u64),
}

fn const_of(f: &Function, v: ValueId) -> Option<u64> {
    for block in &f.blocks {
        for inst in &block.insts {
            if inst.result == v {
                return match inst.op {
                    Op::Const(_, value) => Some(value),
                    _ => None,
                };
            }
        }
    }
    None
}

fn def_of(f: &Function, v: ValueId) -> Option<(usize, &Op)> {
    for (b, block) in f.blocks.iter().enumerate() {
        for inst in &block.insts {
            if inst.result == v {
                return Some((b, &inst.op));
            }
        }
    }
    None
}

fn src_of(f: &Function, alloc: &Allocation, v: ValueId) -> Src {
    if let Some(value) = const_of(f, v) {
        return Src::K(value);
    }
    Src::R(alloc.map[&v])
}

/// Emit a parallel copy with correct cycle resolution through the scratch
/// register.  Self-copies drop away; constants materialize first since
/// they can never participate in a cycle.
fn emit_parallel_copy(e: &mut Emit, mut copies: Vec<(Reg, Src)>, w: bool) {
    copies.retain(|(dst, src)| match src {
        Src::R(r) => *r != *dst,
        Src::K(_) => true,
    });
    // Constant materializations emit LAST, never first: a constant's
    // destination register may still be the source of a register copy
    // in the same parallel batch - the edge transfer is where the
    // source's last use sits, so its register is free to reuse as a
    // home exactly here, and writing the constant early would clobber
    // the value the copy still has to read.  Constants depend on
    // nothing, so deferring them past every register copy is always
    // correct; the copies read the old values, then the constants land.
    let mut constants: Vec<(Reg, u64)> = Vec::new();
    copies.retain(|(dst, src)| {
        if let Src::K(value) = src {
            constants.push((*dst, *value));
            false
        } else {
            true
        }
    });
    while !copies.is_empty() {
        if let Some(pos) = copies.iter().position(|(dst, _)| {
            !copies
                .iter()
                .any(|(_, s)| matches!(s, Src::R(r) if r == dst))
        }) {
            let (dst, src) = copies.remove(pos);
            if let Src::R(r) = src {
                mov_rr(e, dst, r, w);
            }
            continue;
        }
        let (_, src) = copies[0];
        if let Src::R(r) = src {
            mov_rr(e, SCRATCH, r, w);
            for c in copies.iter_mut() {
                if matches!(c.1, Src::R(x) if x == r) {
                    c.1 = Src::R(SCRATCH);
                }
            }
        }
    }
    for (dst, value) in constants {
        mov_imm32(e, dst, value as u32);
    }
}

/// Materialize a value into the scratch register if it is a constant,
/// or return its home register.
fn operand_reg(e: &mut Emit, f: &Function, alloc: &Allocation, v: ValueId) -> Reg {
    match src_of(f, alloc, v) {
        Src::R(r) => r,
        Src::K(value) => {
            mov_imm32(e, SCRATCH, value as u32);
            SCRATCH
        }
    }
}

fn lower_binop(
    e: &mut Emit,
    f: &Function,
    alloc: &Allocation,
    inst: &Inst,
    opcode: u8,
    mnemonic: &str,
    commutative: bool,
    w: bool,
    a: ValueId,
    b: ValueId,
) -> Result<(), String> {
    let result = alloc.map[&inst.result];
    let sa = src_of(f, alloc, a);
    let sb = src_of(f, alloc, b);
    if matches!(sa, Src::K(_)) && matches!(sb, Src::K(_)) {
        return Err("binary operation on two constants is constant folding, a later pass".into());
    }
    // inc/dec fusion: exact value semantics for width-64 +/- 1.
    if w {
        if let Src::K(1) = sb {
            if opcode == 0x01 || opcode == 0x29 {
                if let Src::R(ra) = sa {
                    mov_rr(e, result, ra, true);
                } else if let Src::K(value) = sa {
                    mov_imm32(e, result, value as u32);
                }
                incdec(e, opcode == 0x01, result);
                return Ok(());
            }
        }
    }
    // Two-operand destruction care: the result register must receive the
    // first operand before the destructive update, and when the result
    // aliases the second operand's home the first operand would be
    // clobbered before being read.  Commutative operations swap roles;
    // subtraction routes through the scratch register.
    match (sa, sb) {
        (Src::R(ra), Src::R(rb)) => {
            if result == ra {
                binop_rr(e, opcode, mnemonic, result, rb, w);
            } else if result == rb && commutative {
                binop_rr(e, opcode, mnemonic, result, ra, w);
            } else if result == rb {
                mov_rr(e, SCRATCH, ra, w);
                binop_rr(e, opcode, mnemonic, SCRATCH, rb, w);
                mov_rr(e, result, SCRATCH, w);
            } else {
                mov_rr(e, result, ra, w);
                binop_rr(e, opcode, mnemonic, result, rb, w);
            }
        }
        (Src::R(ra), Src::K(value)) => {
            mov_rr(e, result, ra, w);
            mov_imm32(e, SCRATCH, value as u32);
            binop_rr(e, opcode, mnemonic, result, SCRATCH, w);
        }
        (Src::K(value), Src::R(rb)) => {
            if commutative {
                mov_rr(e, result, rb, w);
                mov_imm32(e, SCRATCH, value as u32);
                binop_rr(e, opcode, mnemonic, result, SCRATCH, w);
            } else if result == rb {
                // const - rb cannot materialize the constant in the
                // result when that register is still the right operand:
                // doing so turns the operation into const - const.
                // Evaluate through scratch exactly like the register/
                // register aliasing case above.
                mov_imm32(e, SCRATCH, value as u32);
                binop_rr(e, opcode, mnemonic, SCRATCH, rb, w);
                mov_rr(e, result, SCRATCH, w);
            } else {
                mov_imm32(e, result, value as u32);
                binop_rr(e, opcode, mnemonic, result, rb, w);
            }
        }
        (Src::K(_), Src::K(_)) => unreachable!(),
    }
    Ok(())
}

fn mask_to_width(e: &mut Emit, result: Reg, width: u32) {
    if width >= 32 {
        return;
    }
    let mask = (1u32 << width) - 1;
    let mut bytes = Vec::new();
    if result.high() {
        bytes.push(rex(false, false, false, true));
    }
    bytes.push(0x81);
    bytes.push(0xC0 | (4 << 3) | result.low3());
    bytes.extend_from_slice(&mask.to_le_bytes());
    e.ins(&bytes, format!("and {}, {}", reg_name(result, false), mask));
}

fn lower_inst(
    e: &mut Emit,
    f: &Function,
    alloc: &Allocation,
    block: &Block,
    index: usize,
) -> Result<(), String> {
    let inst = &block.insts[index];
    match &inst.op {
        Op::Const(..) => Ok(()),
        Op::Eq(..) | Op::Ult(..) | Op::Slt(..) => Ok(()), // fused at the consuming conditional branch or select
        Op::Add(ty, a, b) => {
            lower_binop(e, f, alloc, inst, 0x01, "add", true, *ty == Ty::I64, *a, *b)?;
            // A machine-width operation below 32 bits is performed in
            // 32-bit registers.  The low byte/bits wrap correctly, but
            // the carry-out stays visible above the IR width, breaking
            // the zero-extended narrow-value invariant; restore it with
            // an exact mask.  Xor/and cannot manufacture high bits from
            // zero-extended inputs, so only additive operations need it.
            mask_to_width(e, alloc.map[&inst.result], ty.width());
            Ok(())
        }
        Op::Sub(ty, a, b) => {
            lower_binop(
                e,
                f,
                alloc,
                inst,
                0x29,
                "sub",
                false,
                *ty == Ty::I64,
                *a,
                *b,
            )?;
            mask_to_width(e, alloc.map[&inst.result], ty.width());
            Ok(())
        }
        Op::Xor(ty, a, b) => {
            lower_binop(e, f, alloc, inst, 0x31, "xor", true, *ty == Ty::I64, *a, *b)
        }
        Op::And(ty, a, b) => {
            // And-with-immediate is the only masking shape the artifact
            // vocabulary carries: the register-register and is outside
            // the custom-entry encoding slice entirely, so a masking
            // operation is expressible exactly when one operand is a
            // constant.  The canonical encoding is mask-dependent -
            // masks that round-trip through the sign-extended byte
            // immediate take the short 83 form, all others the long 81
            // form, because 0xff in the short form would sign-extend
            // to the identity mask rather than extract a byte.  The
            // emission mirrors the assembler's discipline exactly.
            if *ty != Ty::I32 {
                return Err("and at widths other than i32 is outside the initial backend".into());
            }
            let (ra, mask) = match (src_of(f, alloc, *a), src_of(f, alloc, *b)) {
                (Src::R(ra), Src::K(mask)) => (ra, mask),
                (Src::K(mask), Src::R(ra)) => (ra, mask),
                _ => {
                    return Err(
                        "and without a constant mask operand is outside the backend slice - the register-register form is not in the artifact vocabulary"
                            .into(),
                    )
                }
            };
            let result = alloc.map[&inst.result];
            mov_rr(e, result, ra, false);
            let mask32 = mask as u32;
            let mut bytes = Vec::new();
            if result.high() {
                bytes.push(rex(false, false, false, true));
            }
            if mask32 as u8 as i8 as i32 as u32 == mask32 {
                bytes.push(0x83);
                bytes.push(0xC0 | (4 << 3) | result.low3());
                bytes.push(mask32 as u8);
            } else {
                bytes.push(0x81);
                bytes.push(0xC0 | (4 << 3) | result.low3());
                bytes.extend_from_slice(&mask32.to_le_bytes());
            }
            e.ins(
                &bytes,
                format!("and {}, {}", reg_name(result, false), mask32),
            );
            Ok(())
        }
        Op::Zext(target, v) => {
            // The representation invariant - every narrow value lives
            // zero-extended in its register - makes extension a width-32
            // move: exact, and zero-extending again into 64 bits for free.
            if target.width() < 32 {
                return Err("zext below width 32 is outside the initial backend".into());
            }
            let result = alloc.map[&inst.result];
            match src_of(f, alloc, *v) {
                Src::R(r) => mov_rr(e, result, r, false),
                Src::K(value) => mov_imm32(e, result, value as u32),
            }
            Ok(())
        }
        Op::Trunc(target, v) => {
            // The representation invariant makes truncation a mask:
            // every narrow value lives zero-extended in its register, so
            // truncating to the byte width is a 32-bit move followed by
            // and-with-255.  The long imm32 form is the only correct
            // emission: the short 83 form sign-extends its byte
            // immediate, making 0xff the identity mask rather than a
            // byte extraction, which is exactly why the audit decodes
            // the extraction shape from the 81 form.  The 32-bit writes
            // zero the upper half for free, so the mask is exact for a
            // source of either width.  Narrowing to widths other than
            // the byte stays outside the slice honestly.
            if *target != Ty::I8 {
                return Err(
                    "trunc to widths other than byte is outside the initial backend".into(),
                );
            }
            let result = alloc.map[&inst.result];
            match src_of(f, alloc, *v) {
                Src::R(r) => mov_rr(e, result, r, false),
                Src::K(value) => mov_imm32(e, result, value as u32),
            }
            let mut bytes = Vec::new();
            if result.high() {
                bytes.push(rex(false, false, false, true));
            }
            bytes.push(0x81);
            bytes.push(0xC0 | (4 << 3) | result.low3());
            bytes.extend_from_slice(&0xffu32.to_le_bytes());
            e.ins(&bytes, format!("and {}, 255", reg_name(result, false)));
            Ok(())
        }
        Op::Select(width, cond, then, otherwise) => {
            // The cmp+cmov chain is the ONLY lowering: a data-dependent
            // branch is unverifiable in the bounded discipline by
            // construction, so selection never becomes control flow.
            //
            // The fusion discipline mirrors the branch's, tightened for
            // the mid-block position: the comparison must be defined by
            // the immediately preceding instruction of this block, so
            // nothing - neither emission nor register reuse - can
            // intervene between the comparison operands and the cmp the
            // chain opens with, and the comparison's only use in the
            // whole function must be this select, so no second consumer
            // can ask for the flags a re-emitted cmp would answer with
            // the wrong values.
            if *width == Ty::I64 {
                return Err("i64 select is outside the cmov32-backed backend slice".into());
            }
            let preceding = index
                .checked_sub(1)
                .map(|p| &block.insts[p])
                .ok_or_else(|| {
                    "select condition comparison must immediately precede the select - the flags die otherwise".to_owned()
                })?;
            if preceding.result != *cond {
                return Err(
                    "select condition comparison must immediately precede the select - the flags die otherwise".into(),
                );
            }
            let (comparison, x, y) = match &preceding.op {
                Op::Eq(_, x, y) => (FusedComparison::Eq, *x, *y),
                Op::Ult(ty, x, y) => {
                    if *ty == Ty::I64 {
                        return Err(
                            "i64 ult is outside the cmp32-backed unsigned select slice".into()
                        );
                    }
                    (FusedComparison::Ult, *x, *y)
                }
                Op::Slt(ty, x, y) => {
                    // Exactly the sign test lowers: the audit's signed
                    // conditional-move vocabulary is cmovs alone, whose
                    // condition is bit 31 of the tested value - slt(x, 0)
                    // at width 32 and nothing else.  A general signed
                    // comparison is the SF-xor-OF discipline of cmovl,
                    // which no decoder answers.
                    if *ty != Ty::I32 {
                        return Err(
                            "slt at widths other than i32 is outside the cmovs-backed signed select slice".into(),
                        );
                    }
                    if const_of(f, *y) != Some(0) {
                        return Err(
                            "only the sign test slt(x, 0) lowers - general signed comparison is the cmovl vocabulary the audit does not carry".into(),
                        );
                    }
                    (FusedComparison::SltSign, *x, *y)
                }
                _ => {
                    return Err(
                        "the backend selects only on equality, unsigned-less-than, and sign-test conditions"
                            .into(),
                    );
                }
            };
            // the comparison's use count must be exactly one: this select.
            let mut uses = 0usize;
            for bl in &f.blocks {
                for i in &bl.insts {
                    uses += i.op.operands().iter().filter(|u| **u == *cond).count();
                }
                uses += term_uses(&bl.term).iter().filter(|u| **u == *cond).count();
            }
            if uses != 1 {
                return Err(
                    "a select comparison with further uses is outside the fused backend - re-emitted cmps would read clobbered operands".into(),
                );
            }
            if const_of(f, x).is_some() && const_of(f, y).is_some() {
                return Err("comparison of two constants is constant folding, a later pass".into());
            }
            emit_comparison_flags(e, f, alloc, comparison, x, y)?;
            // The chain, uniform in every aliasing case: the scratch
            // register - never an SSA home - carries the then-arm into
            // the cmov, so the select's own result register cannot
            // hazard against either arm regardless of which dead
            // comparison operand the allocator recycled it from.
            //   cmp/test  a, b        flags latch the ordering
            //   mov       r11, then   default arm, exact at width 32
            //   [mov      s, imm]     constant else-arm pre-materialized
            //   cmovCC    r11, else   overwrite precisely on complement
            //   mov       s, r11      the result lands in its home
            // cmovae covers ult (fires exactly when the strict ordering
            // fails), cmovnz covers eq (fires exactly when equality
            // fails) - the inverted sense of the single unsigned/zero
            // cmov conditions is absorbed by which arm is the default.
            // cmovs covers the sign test with the polarity flipped:
            // it fires exactly when the sign test PASSES, so the else
            // arm is the default and the cmov carries the then-arm.
            let result = alloc.map[&inst.result];
            let (default_arm, cmov_arm) = match comparison {
                FusedComparison::Ult | FusedComparison::Eq => (*then, *otherwise),
                FusedComparison::SltSign => (*otherwise, *then),
            };
            match src_of(f, alloc, default_arm) {
                Src::R(r) => mov_rr(e, SCRATCH, r, false),
                Src::K(value) => mov_imm32(e, SCRATCH, value as u32),
            }
            let cmov_src = match src_of(f, alloc, cmov_arm) {
                Src::R(r) => r,
                Src::K(value) => {
                    // cmov has no immediate source: the constant
                    // materializes in the result register, which nothing
                    // live can still need - its assignment is this very
                    // instruction - once the then-arm is safe in scratch.
                    mov_imm32(e, result, value as u32);
                    result
                }
            };
            let (opcode, mnemonic) = match comparison {
                FusedComparison::Ult => (0x43u8, "cmovae"),
                FusedComparison::Eq => (0x45u8, "cmovnz"),
                FusedComparison::SltSign => (0x48u8, "cmovs"),
            };
            cmov32_rr(e, opcode, mnemonic, SCRATCH, cmov_src);
            mov_rr(e, result, SCRATCH, false);
            Ok(())
        }
        Op::Shr(ty, v, amount) => {
            // Width-32 logical right shift by a constant in 1..=31 -
            // exactly the spec language's shr32/shr32one vocabulary, so
            // the audit's shr32 semantics answers the congruence with
            // no new machine vocabulary.  The amount discipline is the
            // decoder's own: counts outside 1..=31 hit the machine's
            // five-bit count masking, where the IR's shift and the
            // machine's shift stop agreeing - rejecting is the only
            // honest answer.  Zero-extension makes the width exact:
            // shifting a zero-extended value right can never
            // manufacture high bits, so no mask follows.  Other widths
            // are outside the slice - width 64 would be shr64's
            // six-bit count discipline, and narrower widths have no
            // spec-language counterpart the evidence could express.
            if *ty != Ty::I32 {
                return Err("shr at widths other than i32 is outside the initial backend".into());
            }
            if *amount == 0 || *amount >= 32 {
                return Err(format!(
                    "shr count {amount} is outside 1..=31 - the machine's count masking would answer a different question"
                ));
            }
            let result = alloc.map[&inst.result];
            match src_of(f, alloc, *v) {
                Src::R(r) => mov_rr(e, result, r, false),
                Src::K(value) => mov_imm32(e, result, value as u32),
            }
            // The canonical encoding is register-dependent at count one:
            // the vocabulary carries the two-byte d1 short form real
            // assemblers prefer for the exact texts shr eax/ecx/edx, 1 -
            // the hand-written migrations were assembled that way - and
            // the exact-encoding resolution reaches those literal forms
            // before the generic imm8 assembler, so any other bytes for
            // the same text are not the artifact's canonical encoding.
            // Every other register or count rides the generic c1 /5 ib
            // form.  The backend speaks the vocabulary exactly as it
            // stands: the annotation is checked byte-for-byte against
            // the canonical encoding, and "a valid x86 encoding" is not
            // the same thing as the canonical one.
            let bytes = if *amount == 1 && !result.high() && result.low3() <= 2 {
                vec![0xd1, 0xC0 | (5 << 3) | result.low3()]
            } else {
                let mut bytes = Vec::new();
                if result.high() {
                    bytes.push(rex(false, false, false, true));
                }
                bytes.push(0xc1);
                bytes.push(0xC0 | (5 << 3) | result.low3());
                bytes.push(*amount as u8);
                bytes
            };
            e.ins(
                &bytes,
                format!("shr {}, {}", reg_name(result, false), amount),
            );
            Ok(())
        }
        Op::Load8(_, addr) => {
            let result = alloc.map[&inst.result];
            let base = operand_reg(e, f, alloc, *addr);
            movzx_load(e, result, base);
            Ok(())
        }
        Op::Call(name, ..) => {
            return Err(format!(
                "call to {name} reached machine-code lowering - calls are compile-time                  composition and must be inlined away first (coreir_compose)"
            ));
        }
        Op::Store8(_, addr, byte) => {
            // The pinned shim: the audit's decode vocabulary covers byte
            // stores in the ABI-fixed output form, so the address moves
            // to rdi and the byte to rax first.  Both are pure scratch
            // under the store discipline - rax is out of the allocation
            // pool and the entry parameter left rdi at the prologue, so
            // the clobbering is exact rather than careful.  Only the low
            // byte of rax is read by the store, so the full-width move
            // needs no masking regardless of how the byte was computed.
            match src_of(f, alloc, *addr) {
                Src::R(r) => mov_rr(e, RDI, r, true),
                Src::K(value) => mov_imm32(e, RDI, value as u32),
            }
            match src_of(f, alloc, *byte) {
                Src::R(r) => mov_rr(e, RAX, r, true),
                Src::K(value) => mov_imm32(e, RAX, value as u32),
            }
            e.ins(&[0x88, 0x07], "mov byte [rdi], al".into());
            Ok(())
        }
    }
}

/// The copies a branch edge needs: target block parameter registers on
/// the left, argument sources on the right.
fn edge_copies(
    f: &Function,
    alloc: &Allocation,
    target: BlockId,
    args: &[ValueId],
) -> Vec<(Reg, Src)> {
    // identity copies are semantically void and emit nothing - filter
    // them here, at the source, so the trampoline decision sees the same
    // emptiness the emission would produce
    f.blocks[target as usize]
        .params
        .iter()
        .zip(args.iter())
        .map(|((pv, _), av)| (alloc.map[pv], src_of(f, alloc, *av)))
        .filter(|(dst, src)| match src {
            Src::R(r) => *r != *dst,
            Src::K(_) => true,
        })
        .collect()
}

fn lower_term(
    e: &mut Emit,
    f: &Function,
    alloc: &Allocation,
    block: &Block,
    b: usize,
    trampolines: &mut Vec<(String, BlockId, Vec<(Reg, Src)>)>,
    sunk: &HashMap<BlockId, Vec<(Reg, Src)>>,
) -> Result<(), String> {
    let next = b + 1;
    // copies towards a single-predecessor target never ride the edge -
    // they execute at the target's head instead - so the edge discipline
    // here treats them as copy-free exactly when the sink table carries
    // them
    let edge = |target: BlockId, args: &[ValueId]| -> Vec<(Reg, Src)> {
        if sunk.contains_key(&target) {
            Vec::new()
        } else {
            edge_copies(f, alloc, target, args)
        }
    };
    match &block.term {
        Terminator::Br(target, args) => {
            let copies = edge(*target, args);
            emit_parallel_copy(e, copies, true);
            if *target as usize != next {
                e.branch(format!("jmp near block{target}"));
            }
            Ok(())
        }
        Terminator::Cbr(cond, tt, targs, ft, fargs) => {
            // The comparison fusion: the condition must be an equality
            // defined as the final instruction of this block, so its
            // operands still occupy their registers here.
            let (db, op) = def_of(f, *cond)
                .ok_or_else(|| format!("branch condition %{cond} is never defined"))?;
            if db != b {
                return Err(
                    "comparison fusion requires the comparison in the branching block".into(),
                );
            }
            let (comparison, x, y) = match op {
                Op::Eq(_, x, y) => (FusedComparison::Eq, *x, *y),
                Op::Ult(ty, x, y) => {
                    if *ty == Ty::I64 {
                        return Err(
                            "i64 ult is outside the cmp32-backed unsigned branch slice".into()
                        );
                    }
                    (FusedComparison::Ult, *x, *y)
                }
                _ => {
                    return Err(
                        "the backend fuses only equality and unsigned-less-than conditions".into(),
                    );
                }
            };
            if block.insts.last().map(|i| i.result) != Some(*cond) {
                return Err(
                    "comparison fusion requires the comparison as the block's final instruction"
                        .into(),
                );
            }
            if const_of(f, x).is_some() && const_of(f, y).is_some() {
                return Err("comparison of two constants is constant folding, a later pass".into());
            }
            emit_comparison_flags(e, f, alloc, comparison, x, y)?;
            let (jump_taken, jump_not_taken) = match comparison {
                FusedComparison::Eq => ("jz ", "jnz "),
                // The scoped audit vocabulary carries the unsigned branches
                // in rel32 form only.  Emitting the near spelling uniformly
                // keeps one exact encoding shape on both the generation and
                // audit sides; the rel8 forms remain outside the vocabulary.
                FusedComparison::Ult => ("jb near ", "jae near "),
                FusedComparison::SltSign => {
                    // Unreachable in practice: the branch fusion match
                    // above rejects every comparison shape that is not
                    // equality or unsigned-less-than, because the audit's
                    // branch vocabulary carries no sign-conditioned jump.
                    // Fail closed rather than panic if that ever changes.
                    return Err(
                        "the sign test has no branch lowering - the audit's vocabulary carries no sign-conditioned jump".into(),
                    );
                }
            };
            // Edge splitting through trampolines: each edge's copies
            // execute only on that edge, so the two edges can never
            // conflict over a destination register - the critical-edge
            // problem is solved structurally rather than constrained
            // against in the allocator.  The fallthrough edge's copies
            // sit inline after the conditional jump; the taken edge's
            // copies live in a trampoline emitted after the function
            // body, ending in a jump to the real target.  movs never
            // touch flags, so the inline copies cannot disturb the
            // already-latched condition - and they execute only when the
            // jump is not taken, exactly the fallthrough edge.
            let fcopies = edge(*ft, fargs);
            let tcopies = edge(*tt, targs);
            // Trampolines exist to carry edge copies that cannot execute
            // inline.  An empty trampoline is worse than useless: emitted
            // at the end of the function it jumps BACK to its target, and
            // a backward jump to a block that does not dominate it is
            // exactly the irreducible-control-flow shape the inductive
            // audit's CFG analysis rejects.  Copy-free edges jump
            // directly - the reducible natural-loop shape the audit
            // validates is preserved by construction.
            if *ft as usize == next {
                // else edge falls through: jump to the then-trampoline
                // when the condition holds, else copies inline.
                if tcopies.is_empty() {
                    e.branch(format!("{jump_taken}block{tt}"));
                    emit_parallel_copy(e, fcopies, true);
                } else {
                    let tramp = format!("tramp{b}t");
                    e.branch(format!("{jump_taken}{tramp}"));
                    emit_parallel_copy(e, fcopies, true);
                    trampolines.push((tramp, *tt, tcopies));
                }
            } else if *tt as usize == next {
                // then edge falls through: jump to the else-trampoline
                // when the condition fails, then copies inline.  The
                // jump edge's copies can never ride along - they belong
                // to the other path - so the else edge gets its own
                // trampoline exactly like the then edge does above.
                if fcopies.is_empty() {
                    e.branch(format!("{jump_not_taken}block{ft}"));
                    emit_parallel_copy(e, tcopies, true);
                } else {
                    let tramp = format!("tramp{b}f");
                    e.branch(format!("{jump_not_taken}{tramp}"));
                    emit_parallel_copy(e, tcopies, true);
                    trampolines.push((tramp, *ft, fcopies));
                }
            } else {
                // neither edge adjacent: the else copies still execute
                // inline (the conditional jump bypasses them when taken),
                // followed by the explicit jump to the else target.
                if tcopies.is_empty() {
                    e.branch(format!("{jump_taken}block{tt}"));
                    emit_parallel_copy(e, fcopies, true);
                    e.branch(format!("jmp near block{ft}"));
                } else {
                    let tramp = format!("tramp{b}t");
                    e.branch(format!("{jump_taken}{tramp}"));
                    emit_parallel_copy(e, fcopies, true);
                    e.branch(format!("jmp near block{ft}"));
                    trampolines.push((tramp, *tt, tcopies));
                }
            }
            Ok(())
        }
        Terminator::Ret(v) => {
            // The return move is width-aware: for a width-64 result the
            // width-32 form would silently truncate the upper half when
            // the allocator homes the result outside rax — wrong code —
            // while a self-copy drop when the home is rax accidentally
            // did the right thing.  Narrow results keep the width-32
            // form: its zero-extension is exact because the backend's
            // representation invariant zero-extends narrow values in
            // their register homes already.  Constants materialize
            // through the zero-extending imm32 form either way, exact
            // for every width the constant discipline admits.
            let w = f.result_ty == Ty::I64;
            match src_of(f, alloc, *v) {
                Src::R(r) => mov_rr(e, RAX, r, w),
                Src::K(value) => mov_imm32(e, RAX, value as u32),
            }
            e.ins(&[0xc3], "ret".into());
            Ok(())
        }
    }
}

/// Lower a type-checked function to x86-64 machine code inside the audit
/// vocabulary.  Every unsupported shape is an honest error, never a
/// guess.
pub fn lower(f: &Function) -> Result<Lowered, String> {
    type_check(f).map_err(|e| format!("lowering requires a type-correct function: {e}"))?;
    // Constants rematerialize through `mov r32, imm32`, whose x86-64
    // zero-extension is exact only for values below 2^32.  Wider i64
    // constants need a different instruction form outside the audit
    // vocabulary of this slice; truncating them to imm32 would silently
    // change the program, so reject them here.
    for block in &f.blocks {
        for inst in &block.insts {
            if let Op::Const(Ty::I64, value) = inst.op {
                if value > u64::from(u32::MAX) {
                    return Err(format!(
                        "i64 constant {value:#x} is outside the backend's zero-extending imm32 materialization"
                    ));
                }
            }
        }
    }
    crate::coreir_region::check_memory(f)
        .map_err(|e| format!("lowering requires a memory-legal function: {e}"))?;
    crate::coreir::check_contract(f)
        .map_err(|e| format!("lowering requires a consistent contract annotation: {e}"))?;
    let spec = match &f.contract {
        Some(text) => Some(
            crate::spec::parse_spec(text)
                .map_err(|e| format!("lowering requires a parseable contract annotation: {e}"))?,
        ),
        None => None,
    };
    // The backend's representation invariant is that narrow values are
    // zero-extended in their register homes.  Instructions establish that
    // invariant internally.  Entry parameters are still i64-only except
    // for the contract's length parameter when its declared domain itself
    // proves the upper bits zero: the ABI passes the mathematical length
    // in the full register, so a length bounded by the narrow width is
    // already zero-extended exactly.  Any other narrow entry value would
    // compare or copy stray upper bits; reject it rather than sanitize
    // silently.
    let bounded_length_position = match (&f.contract, spec.as_ref().map(|s| s.abi)) {
        (Some(_), Some(crate::spec::Abi::InputLen)) => Some(1usize),
        (Some(_), Some(crate::spec::Abi::OutputInputLen)) => Some(2usize),
        (Some(_), Some(crate::spec::Abi::OutputInputPreviousLen)) => Some(3usize),
        _ => None,
    };
    for (position, (value, ty)) in f.blocks[0].params.iter().enumerate() {
        if *ty == Ty::I64 {
            continue;
        }
        let width_max = (1u64 << ty.width()) - 1;
        let contract_width_exact = bounded_length_position == Some(position)
            && spec
                .as_ref()
                .is_some_and(|s| (s.max_len as u64) <= width_max);
        if !contract_width_exact {
            return Err(format!(
                "entry parameter %{value} has width {} outside the backend's contract-bounded narrow ABI",
                ty.name()
            ));
        }
    }
    // Comparisons have no register home: their only admitted consumption is
    // fusion into the consuming conditional branch.  A return or edge
    // argument would ask `src_of` for a nonexistent allocation, so reject
    // that shape here as an ordinary lowering error rather than panicking.
    let comparisons: HashSet<ValueId> = f
        .blocks
        .iter()
        .flat_map(|block| block.insts.iter())
        .filter(|inst| matches!(inst.op, Op::Eq(..) | Op::Ult(..)))
        .map(|inst| inst.result)
        .collect();
    for block in &f.blocks {
        let bad_edge_use = |args: &[ValueId]| args.iter().any(|v| comparisons.contains(v));
        match &block.term {
            Terminator::Br(_, args) if bad_edge_use(args) => {
                return Err("comparison passed as a branch argument is outside the fused-comparison backend".into());
            }
            Terminator::Cbr(_, _, targs, _, fargs)
                if bad_edge_use(targs) || bad_edge_use(fargs) =>
            {
                return Err("comparison passed as a branch argument is outside the fused-comparison backend".into());
            }
            Terminator::Ret(v) if comparisons.contains(v) => {
                return Err(
                    "materialized comparison results are outside the fused-comparison backend"
                        .into(),
                );
            }
            _ => {}
        }
    }
    let alloc = allocate(f)?;
    let mut e = Emit::new();
    // Edge copies into a block with exactly one incoming edge execute at
    // the block's head rather than on the edge: the edge transfer and
    // the block head are adjacent in the control flow, so the parallel
    // copy semantics is identical - and sinking them means the edges
    // they came from carry no copies at all, so no trampoline is ever
    // needed for a single-predecessor target.  This is what keeps the
    // natural loop's exit reducible in the audit's eyes: the exit edge
    // of a loop head typically carries the result copies and its target
    // is reached from nowhere else, so the copies sink and the
    // conditional jump goes straight to the exit block - no backward
    // non-dominance edge is ever emitted.  Multi-predecessor targets
    // keep the edge discipline exactly: their copies cannot sink,
    // because different edges bind the parameters differently.
    let mut inbound: HashMap<BlockId, Vec<&[ValueId]>> = HashMap::new();
    for block in &f.blocks {
        match &block.term {
            Terminator::Br(target, args) => {
                inbound.entry(*target).or_default().push(args);
            }
            Terminator::Cbr(_, tt, targs, ft, fargs) => {
                inbound.entry(*tt).or_default().push(targs);
                inbound.entry(*ft).or_default().push(fargs);
            }
            Terminator::Ret(_) => {}
        }
    }
    let mut sunk: HashMap<BlockId, Vec<(Reg, Src)>> = HashMap::new();
    for (target, edges) in &inbound {
        // Block 0 also has the implicit caller edge that establishes its
        // parameters on initial function entry.  It is never a
        // single-predecessor target for copy sinking, even when the CFG
        // itself contains exactly one backedge to it.
        if *target != 0 && edges.len() == 1 {
            let copies = edge_copies(f, &alloc, *target, edges[0]);
            if !copies.is_empty() {
                sunk.insert(*target, copies);
            }
        }
    }
    let mut trampolines: Vec<(String, BlockId, Vec<(Reg, Src)>)> = Vec::new();
    for (b, block) in f.blocks.iter().enumerate() {
        e.label(format!("block{b}"));
        if b == 0 {
            for (dst, src) in &alloc.entry_copies {
                mov_rr(&mut e, *dst, *src, true);
            }
        }
        if let Some(copies) = sunk.get(&(b as BlockId)) {
            emit_parallel_copy(&mut e, copies.clone(), true);
        }
        for index in 0..block.insts.len() {
            lower_inst(&mut e, f, &alloc, block, index)?;
        }
        lower_term(&mut e, f, &alloc, block, b, &mut trampolines, &sunk)?;
    }
    for (name, target, copies) in trampolines {
        e.label(name);
        emit_parallel_copy(&mut e, copies, true);
        e.branch(format!("jmp near block{target}"));
    }
    // The backend's own branch resolution: lay the lines out flat, then
    // patch displacements.  Conditional branches enter as their short
    // forms; any whose displacement then exceeds the rel8 range widens
    // to the near form and the layout repeats - widening is monotone
    // and bounded, so the iteration terminates, and the widened text is
    // what flows into the rendered implementation: the assembler in the
    // artifact pipeline resolves exactly the same mnemonics, the two
    // derivations agreeing checked by the end-to-end acceptance test.
    // Position-independent instructions carry exact bytes throughout.
    let label_pos;
    let mut fixups: Vec<(usize, usize, String)> = Vec::new(); // (position, width, target label)
    loop {
        let mut positions: HashMap<String, usize> = HashMap::new();
        let mut sites: Vec<(usize, usize, usize, String)> = Vec::new(); // (line, position, width, target)
        let mut cursor = 0usize;
        let mut layout_error = None;
        for (index, line) in e.lines.iter().enumerate() {
            match line {
                Line::Label(name) => {
                    positions.insert(name.clone(), cursor);
                }
                Line::Inst { bytes: enc, .. } => cursor += enc.len(),
                Line::Branch { text } => match parse_branch(text) {
                    Ok((opcode, width, target)) => {
                        cursor += opcode.len();
                        sites.push((index, cursor, width, target));
                        cursor += width;
                    }
                    Err(err) => {
                        layout_error = Some(err);
                        break;
                    }
                },
            }
        }
        if let Some(err) = layout_error {
            return Err(err);
        }
        let mut widened = false;
        fixups.clear();
        for (index, pos, width, target) in sites {
            let tpos = *positions
                .get(&target)
                .ok_or_else(|| format!("undefined label {target}"))?;
            let end = pos + width;
            let disp = tpos as isize - end as isize;
            if width == 1 && !(-128..=127).contains(&disp) {
                // widen in place: the text the implementation renders
                // is the near mnemonic, so the artifact pipeline's own
                // assembler encodes the identical form
                if let Some(Line::Branch { text }) = e.lines.get_mut(index) {
                    if let Some(rest) = text.strip_prefix("jz ") {
                        *text = format!("jz near {rest}");
                    } else if let Some(rest) = text.strip_prefix("jnz ") {
                        *text = format!("jnz near {rest}");
                    }
                }
                widened = true;
            } else {
                fixups.push((pos, width, target));
            }
        }
        if !widened {
            label_pos = positions;
            break;
        }
    }
    let mut bytes = Vec::new();
    for line in &e.lines {
        match line {
            Line::Label(_) => {}
            Line::Inst { bytes: enc, .. } => bytes.extend_from_slice(enc),
            Line::Branch { text } => {
                let (opcode, width, _) = parse_branch(text)?;
                bytes.extend_from_slice(&opcode);
                bytes.extend(std::iter::repeat(0).take(width));
            }
        }
    }
    for (pos, width, target) in fixups {
        let tpos = *label_pos
            .get(&target)
            .ok_or_else(|| format!("undefined label {target}"))?;
        let end = pos + width;
        let disp = tpos as isize - end as isize;
        if width == 1 {
            bytes[pos] = disp as i8 as u8;
        } else {
            bytes[pos..pos + 4].copy_from_slice(&(disp as i32).to_le_bytes());
        }
    }
    Ok(Lowered {
        lines: e.lines,
        bytes,
        homes: alloc.map.iter().map(|(v, r)| (*v, r.0)).collect(),
    })
}

/// Branch encodings: short forms carry opcode + rel8, the near form
/// opcode + rel32 - exactly the shapes the audit decoder resolves.
fn parse_branch(text: &str) -> Result<(Vec<u8>, usize, String), String> {
    if let Some(rest) = text.strip_prefix("jmp near ") {
        return Ok((vec![0xe9u8], 4, rest.trim().to_string()));
    }
    for (mnemonic, op) in [
        ("jb near ", 0x82u8),
        ("jae near ", 0x83u8),
        ("jz near ", 0x84u8),
        ("jnz near ", 0x85u8),
    ] {
        if let Some(rest) = text.strip_prefix(mnemonic) {
            return Ok((vec![0x0fu8, op], 4, rest.trim().to_string()));
        }
    }
    for (mnemonic, op) in [("jz ", 0x74u8), ("jnz ", 0x75u8)] {
        if let Some(rest) = text.strip_prefix(mnemonic) {
            return Ok((vec![op], 1, rest.trim().to_string()));
        }
    }
    Err(format!("unrecognized branch line: {text}"))
}

/// Render the lowered function as an `.amber` implementation body: labels
/// and branch mnemonics bare, position-independent instructions carrying
/// their exact encodings as annotations - the format whose build-time
/// check revalidates text against bytes independently of this backend.
pub fn render_implementation(lowered: &Lowered) -> String {
    let mut out = String::new();
    for line in &lowered.lines {
        match line {
            Line::Label(name) => {
                let _ = writeln!(out, "{name}:");
            }
            Line::Inst { text, bytes } => {
                let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
                let _ = writeln!(out, "  {text} @ {hex}");
            }
            Line::Branch { text } => {
                let _ = writeln!(out, "  {text}");
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sum32_example_type_checks() {
        type_check(&crate::coreir::sum32_example()).unwrap();
    }

    /// A comparison has no machine register home: returning it (or using it
    /// as an edge argument) is outside the fused-comparison slice and must
    /// reject as an ordinary lowering error rather than indexing allocation
    /// state blindly.
    #[test]
    fn materialized_comparison_result_rejects_instead_of_panicking() {
        let f = Function {
            name: "return_eq".into(),
            result_ty: Ty::I1,
            mem: vec![],
            invariants: std::collections::HashMap::new(),
            contract: None,
            loop_annotations: std::collections::HashMap::new(),
            blocks: vec![Block {
                params: vec![(0, Ty::I64)],
                insts: vec![
                    Inst {
                        result: 1,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: 2,
                        op: Op::Eq(Ty::I64, 0, 1),
                    },
                ],
                term: Terminator::Ret(2),
            }],
        };
        type_check(&f).expect("the comparison-returning function is type-correct");
        let err = match lower(&f) {
            Ok(_) => panic!("materialized comparison must not lower"),
            Err(err) => err,
        };
        assert!(err.contains("comparison"), "unexpected error: {err}");
    }

    fn ult_fixture(true_target: u32, false_target: u32) -> Function {
        // block0 loads one byte, zero-extends it to i32, compares it
        // against constant ten, and branches.  The branch arm bodies are
        // adjacent in an order the caller chooses, so the test controls
        // which conditional sense the lowering must emit.
        Function {
            name: "ult_fixture".into(),
            result_ty: Ty::I32,
            mem: vec![MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(0),
                length: RegionTerm::Const(1),
                readable: true,
                writable: false,
                initialized: true,
            }],
            invariants: std::collections::HashMap::new(),
            contract: None,
            loop_annotations: std::collections::HashMap::new(),
            blocks: vec![
                Block {
                    params: vec![(0, Ty::I64)],
                    insts: vec![
                        Inst {
                            result: 1,
                            op: Op::Load8(MemObj("mem0"), 0),
                        },
                        Inst {
                            result: 2,
                            op: Op::Zext(Ty::I32, 1),
                        },
                        Inst {
                            result: 3,
                            op: Op::Const(Ty::I32, 10),
                        },
                        Inst {
                            result: 4,
                            op: Op::Ult(Ty::I32, 2, 3),
                        },
                    ],
                    term: Terminator::Cbr(4, true_target, vec![], false_target, vec![]),
                },
                Block {
                    params: vec![],
                    insts: vec![Inst {
                        result: 5,
                        op: Op::Const(Ty::I32, 1),
                    }],
                    term: Terminator::Ret(5),
                },
                Block {
                    params: vec![],
                    insts: vec![Inst {
                        result: 6,
                        op: Op::Const(Ty::I32, 0),
                    }],
                    term: Terminator::Ret(6),
                },
            ],
        }
    }

    #[test]
    fn narrow_ult_fuses_through_cmp32_and_unsigned_branches() {
        // True target adjacent: the false edge needs the complementary
        // jae.  False target adjacent: the true edge is jb.  Both use
        // near forms, the only unsigned-branch spellings the audit
        // vocabulary admits.
        for (tt, ft, want) in [(1u32, 2u32, "jae near block2"), (2, 1, "jb near block2")] {
            let f = ult_fixture(tt, ft);
            type_check(&f).expect("ult fixture type-checks");
            let lowered = lower(&f).expect("narrow ult lowers");
            let text: Vec<&str> = lowered
                .lines
                .iter()
                .map(|l| match l {
                    Line::Label(n) => n.as_str(),
                    Line::Inst { text, .. } => text.as_str(),
                    Line::Branch { text } => text.as_str(),
                })
                .collect();
            assert!(
                text.iter().any(|line| *line == want),
                "missing {want} in {text:?}"
            );
            let cmp = lowered
                .lines
                .iter()
                .find_map(|line| match line {
                    Line::Inst { text, bytes } if text.starts_with("cmp ") => Some(bytes),
                    _ => None,
                })
                .expect("fused ult emits cmp");
            assert_eq!(cmp[cmp.len() - 2], 0x39, "cmp opcode: {cmp:x?}");
            if cmp.len() == 3 {
                assert!(
                    cmp[0] < 0x48,
                    "the cmp32 form must not carry REX.W: {cmp:x?}"
                );
            } else {
                assert_eq!(cmp.len(), 2, "cmp32 is opcode+modrm plus at most REX");
            }
        }
    }

    #[test]
    fn sum32_forward_lowers_through_cmp32_and_jae() {
        let f = crate::coreir::sum32_forward_example();
        crate::coreir::type_check(&f).expect("forward example type-checks");
        crate::coreir_region::check_memory(&f).expect("forward example passes memory discipline");
        let lowered = lower(&f).expect("forward example lowers");
        let text: Vec<&str> = lowered
            .lines
            .iter()
            .map(|l| match l {
                Line::Label(n) => n.as_str(),
                Line::Inst { text, .. } => text.as_str(),
                Line::Branch { text } => text.as_str(),
            })
            .collect();
        assert!(
            text.iter().any(|line| line.starts_with("jae near ")),
            "forward-counter exit must use the unsigned complement branch: {text:?}"
        );
        let cmps: Vec<&Vec<u8>> = lowered
            .lines
            .iter()
            .filter_map(|line| match line {
                Line::Inst { text, bytes } if text.starts_with("cmp ") => Some(bytes),
                _ => None,
            })
            .collect();
        assert_eq!(cmps.len(), 1, "exactly one fused comparison: {text:?}");
        let cmp = cmps[0];
        assert_eq!(cmp[cmp.len() - 2], 0x39, "cmp opcode: {cmp:x?}");
        if cmp.len() == 3 {
            assert!(cmp[0] < 0x48, "cmp32 must not carry REX.W: {cmp:x?}");
        }
    }

    /// The clamp capstone lowers through exactly the cmp+cmov chain the
    /// audit validates: one width-32 comparison for the select, one
    /// cmovae implementing the unsigned ordering, and the data-dependent
    /// value never becomes a data-dependent branch - the only branches
    /// in the artifact are the loop's own length-driven control flow.
    #[test]
    fn clamp8_lowers_through_cmp32_and_cmovae() {
        let f = crate::coreir::clamp8_example();
        type_check(&f).expect("clamp8 type-checks");
        let lowered = lower(&f).expect("clamp8 lowers");
        let mut saw_cmp = false;
        let mut saw_cmov = false;
        let mut cmov_after_cmp = false;
        for line in &lowered.lines {
            if let Line::Inst { text, bytes } = line {
                if text.starts_with("cmp ") {
                    assert!(!saw_cmp, "exactly one select comparison: {text}");
                    saw_cmp = true;
                    assert_eq!(bytes[bytes.len() - 2], 0x39, "cmp opcode: {bytes:x?}");
                    assert!(
                        bytes.len() == 2 || bytes[0] < 0x48,
                        "the select cmp is the width-32 form: {bytes:x?}"
                    );
                }
                if text.starts_with("cmovae ") {
                    saw_cmov = true;
                    cmov_after_cmp = saw_cmp;
                    assert_eq!(bytes[bytes.len() - 3], 0x0f, "cmov prefix: {bytes:x?}");
                    assert_eq!(bytes[bytes.len() - 2], 0x43, "cmovae opcode: {bytes:x?}");
                    if bytes.len() == 4 {
                        assert!(
                            bytes[0] < 0x48,
                            "the cmov is the width-32 form, never REX.W: {bytes:x?}"
                        );
                    }
                }
                // the unsigned branch vocabulary exists for the loop's
                // length control only - this example never emits it: the
                // data dependence is the cmov chain, not control flow
                assert!(
                    !text.starts_with("jb ") && !text.starts_with("jae "),
                    "data dependence must never become a data-dependent branch: {text}"
                );
            }
        }
        assert!(saw_cmp, "the select comparison emits cmp");
        assert!(saw_cmov, "the ult select emits cmovae");
        assert!(cmov_after_cmp, "the cmov reads the flags the cmp just set");
    }

    /// The average scan lowers the recurrence step exactly as the
    /// hand-written migration's machine does: mask the accumulator at
    /// width 32 with the long 81 form - the byte extraction, never the
    /// sign-extending short form - halve at count one in the canonical
    /// encoding for whichever register the allocator chose, and add
    /// the input byte.  The shr encoding pin is the artifact
    /// vocabulary's own register-dependent discipline: count-one
    /// shifts in eax/ecx/edx canonicalize to the two-byte d1 short
    /// form real assemblers prefer (the hand-written migrations were
    /// assembled that way), every other register or count rides the
    /// generic c1 form - the exact-encoding check resolves the text
    /// to exactly one byte string, and the backend must speak it.
    #[test]
    fn avgscan_lowers_the_masked_halved_accumulator() {
        let f = crate::coreir::avgscan_example();
        type_check(&f).expect("avgscan type-checks");
        let lowered = lower(&f).expect("avgscan lowers");
        let mut saw_mask = false;
        let mut saw_shr = false;
        for line in &lowered.lines {
            if let Line::Inst { text, bytes } = line {
                if text.starts_with("and ") && text.ends_with(", 255") {
                    // the byte-extraction mask: the long 81 form
                    // exactly, because the short 83 form would
                    // sign-extend 0xff to the identity mask - a
                    // different operation answering a different
                    // question
                    let opcode_at = bytes.len() - 6;
                    assert_eq!(
                        bytes[opcode_at], 0x81,
                        "the byte mask is the long imm32 form: {text} @ {bytes:x?}"
                    );
                    assert_eq!(&bytes[bytes.len() - 4..], &[0xff, 0, 0, 0]);
                    saw_mask = true;
                }
                if text.starts_with("shr ") && text.ends_with(", 1") {
                    // count-one canonical discipline: the d1 short
                    // form exactly for eax/ecx/edx - the registers
                    // the legacy literal forms cover - the c1 form
                    // for every other register
                    let low = text.starts_with("shr eax")
                        || text.starts_with("shr ecx")
                        || text.starts_with("shr edx");
                    let reg_low3: u8 = if text.starts_with("shr eax") {
                        0
                    } else if text.starts_with("shr ecx") {
                        1
                    } else if text.starts_with("shr edx") {
                        2
                    } else {
                        9
                    };
                    let high = text.starts_with("shr r8d")
                        || text.starts_with("shr r9d")
                        || text.starts_with("shr r10d")
                        || text.starts_with("shr r11d")
                        || text.starts_with("shr r12d")
                        || text.starts_with("shr r13d")
                        || text.starts_with("shr r14d")
                        || text.starts_with("shr r15d");
                    if low {
                        assert_eq!(
                            bytes.len(),
                            2,
                            "the count-one shift in a legacy literal register is the d1 short form: {text} @ {bytes:x?}"
                        );
                        assert_eq!(bytes[0], 0xd1);
                        assert_eq!(bytes[1], 0xe8 | reg_low3);
                    } else {
                        let base = usize::from(high);
                        assert_eq!(
                            bytes[base], 0xc1,
                            "the count-one shift outside the legacy literal registers is the c1 form: {text} @ {bytes:x?}"
                        );
                        assert_eq!(bytes[bytes.len() - 1], 1);
                    }
                    saw_shr = true;
                }
            }
        }
        assert!(saw_mask, "the recurrence step masks the accumulator");
        assert!(saw_shr, "the recurrence step halves the masked accumulator");
    }

    /// The absmap capstone lowers through exactly the test+cmovs chain
    /// the hand-written Paeth migrations validate: one width-32 test
    /// establishing the sign of the forward difference, one cmovs
    /// selecting the backward difference on the negative case, and the
    /// data dependence never becomes control flow.
    #[test]
    fn absmap_lowers_through_test32_and_cmovs() {
        let f = crate::coreir::absmap_example();
        type_check(&f).expect("absmap type-checks");
        let lowered = lower(&f).expect("absmap lowers");
        let mut saw_cmovs = false;
        let mut cmovs_after_test = false;
        for line in &lowered.lines {
            if let Line::Inst { text, bytes } = line {
                if text.starts_with("cmovs ") {
                    saw_cmovs = true;
                    assert_eq!(bytes[bytes.len() - 3], 0x0f, "cmovs prefix: {bytes:x?}");
                    assert_eq!(bytes[bytes.len() - 2], 0x48, "cmovs opcode: {bytes:x?}");
                    if bytes.len() == 4 {
                        assert!(
                            bytes[0] < 0x48,
                            "the cmov is the width-32 form, never REX.W: {bytes:x?}"
                        );
                    }
                }
                // data dependence must never become control flow: the
                // unsigned branch vocabulary serves the loop length
                // control only, and no sign-conditioned branch exists
                // in the vocabulary at all
                assert!(
                    !text.starts_with("js ") && !text.starts_with("jns "),
                    "the sign test must never become a data-dependent branch: {text}"
                );
            }
        }
        // the sign-establishing test immediately precedes the cmovs in
        // the chain, and THE width discipline the whole construction
        // turns on: it is the width-32 form, never REX.W.  A width-64
        // test latches bit 63, which the zero-extended forward
        // difference never sets - the cmovs would be dead code and the
        // artifact would compute the wrong arithmetic.  This is the
        // regression pin for the bug the certificate generation audit
        // itself caught: the first lowering emitted exactly that
        // width-64 test, and the preservation obligation refused.
        let insts: Vec<(&str, &Vec<u8>)> = lowered
            .lines
            .iter()
            .filter_map(|line| {
                if let Line::Inst { text, bytes } = line {
                    Some((text.as_str(), bytes))
                } else {
                    None
                }
            })
            .collect();
        for (at, (text, _)) in insts.iter().enumerate() {
            if text.starts_with("cmovs ") {
                // walk backwards to the nearest flag-writing instruction:
                // the chain's scratch-arm movs sit between the test and
                // the cmov without touching flags, so the test is not
                // necessarily the immediately preceding instruction
                let flag_source = insts[..at]
                    .iter()
                    .rev()
                    .map(|(t, b)| (*t, *b))
                    .find(|(t, _)| {
                        t.starts_with("test ")
                            || t.starts_with("cmp ")
                            || t.starts_with("sub ")
                            || t.starts_with("add ")
                    });
                let Some((ftext, bytes)) = flag_source else {
                    panic!("the cmovs has no flag-establishing instruction before it");
                };
                cmovs_after_test = ftext.starts_with("test ");
                assert!(
                    bytes.len() == 2 || bytes[0] < 0x48,
                    "the sign-establishing test is the width-32 form, never REX.W: {ftext} @ {bytes:x?}"
                );
                assert_eq!(bytes[bytes.len() - 2], 0x85, "test opcode: {bytes:x?}");
            }
        }
        assert!(saw_cmovs, "the slt select emits cmovs");
        assert!(
            cmovs_after_test,
            "the cmovs reads the flags the width-32 test just set"
        );
    }

    /// A general signed comparison - the right operand anything but the
    /// zero constant - is the SF-xor-OF discipline of cmovl, which the
    /// audit's decode vocabulary does not carry: the backend rejects
    /// rather than guessing.
    #[test]
    fn slt_general_comparison_rejects() {
        let mut f = crate::coreir::absmap_example();
        // rewrite the sign test into a comparison against a computed
        // value: slt(fwd32, byte32) - no longer the sign test
        for block in f.blocks.iter_mut() {
            for inst in block.insts.iter_mut() {
                if matches!(inst.op, Op::Slt(..)) {
                    inst.op = Op::Slt(Ty::I32, 20, 21);
                }
            }
        }
        let err = match lower(&f) {
            Ok(_) => panic!("a general signed comparison must not lower"),
            Err(e) => e,
        };
        assert!(
            err.contains("sign test") || err.contains("slt"),
            "the rejection names the sign-test discipline: {err}"
        );
    }

    /// The sign test at width 64 is outside the cmovs-backed slice:
    /// cmovs is a width-32 conditional move, and the width-64 sign
    /// discipline would be a different machine shape the vocabulary
    /// does not carry either.
    #[test]
    fn slt_at_width64_rejects() {
        let mut f = crate::coreir::absmap_example();
        for block in f.blocks.iter_mut() {
            for inst in block.insts.iter_mut() {
                if matches!(inst.op, Op::Slt(..)) {
                    inst.op = Op::Slt(Ty::I64, 20, 4);
                }
            }
        }
        let err = match lower(&f) {
            Ok(_) => panic!("width-64 slt must not lower"),
            Err(e) => e,
        };
        assert!(
            err.contains("width") || err.contains("i32") || err.contains("slt"),
            "the rejection names the width discipline: {err}"
        );
    }

    /// The sign test in a conditional branch has no lowering at all:
    /// the audit's branch vocabulary carries no sign-conditioned jump,
    /// so the branch fusion rejects it where it stands.
    #[test]
    fn slt_branch_condition_rejects() {
        // the smallest shape: a branch testing slt(x, 0) directly
        let f = Function {
            name: "sltbranch".into(),
            result_ty: Ty::I32,
            mem: vec![MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(0),
                length: RegionTerm::Const(1),
                readable: true,
                writable: false,
                initialized: true,
            }],
            invariants: std::collections::HashMap::new(),
            contract: None,
            loop_annotations: std::collections::HashMap::new(),
            blocks: vec![
                Block {
                    params: vec![(0, Ty::I64)],
                    insts: vec![
                        Inst {
                            result: 1,
                            op: Op::Load8(MemObj("mem0"), 0),
                        },
                        Inst {
                            result: 2,
                            op: Op::Zext(Ty::I32, 1),
                        },
                        Inst {
                            result: 3,
                            op: Op::Const(Ty::I32, 0),
                        },
                        Inst {
                            result: 4,
                            op: Op::Slt(Ty::I32, 2, 3),
                        },
                    ],
                    term: Terminator::Cbr(4, 1, vec![], 2, vec![]),
                },
                Block {
                    params: vec![],
                    insts: vec![Inst {
                        result: 5,
                        op: Op::Const(Ty::I32, 1),
                    }],
                    term: Terminator::Ret(5),
                },
                Block {
                    params: vec![],
                    insts: vec![Inst {
                        result: 6,
                        op: Op::Const(Ty::I32, 2),
                    }],
                    term: Terminator::Ret(6),
                },
            ],
        };
        let err = match lower(&f) {
            Ok(_) => panic!("a sign-test branch condition must not lower"),
            Err(e) => e,
        };
        assert!(
            err.contains("sign") || err.contains("slt") || err.contains("fuses only"),
            "the rejection names the branch discipline: {err}"
        );
    }

    /// The equality select lowers through the same chain shape with
    /// cmovnz covering the equality-failing complement.
    #[test]
    fn select_on_eq_lowers_through_cmovnz() {
        let f = Function {
            name: "select_eq".into(),
            result_ty: Ty::I32,
            mem: vec![MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(0),
                length: RegionTerm::Const(1),
                readable: true,
                writable: false,
                initialized: true,
            }],
            invariants: std::collections::HashMap::new(),
            contract: None,
            loop_annotations: std::collections::HashMap::new(),
            blocks: vec![Block {
                params: vec![(0, Ty::I64)],
                insts: vec![
                    Inst {
                        result: 1,
                        op: Op::Load8(MemObj("mem0"), 0),
                    },
                    Inst {
                        result: 2,
                        op: Op::Zext(Ty::I32, 1),
                    },
                    Inst {
                        result: 3,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: 4,
                        op: Op::Const(Ty::I32, 1),
                    },
                    Inst {
                        result: 5,
                        op: Op::Eq(Ty::I32, 2, 3),
                    },
                    Inst {
                        result: 6,
                        op: Op::Select(Ty::I32, 5, 2, 4),
                    },
                ],
                term: Terminator::Ret(6),
            }],
        };
        type_check(&f).expect("the equality-select function is type-correct");
        let lowered = lower(&f).expect("equality select lowers");
        let cmov = lowered
            .lines
            .iter()
            .find_map(|line| match line {
                Line::Inst { text, bytes } if text.starts_with("cmov") => Some((text, bytes)),
                _ => None,
            })
            .expect("the equality select emits a cmov");
        assert!(
            cmov.0.starts_with("cmovnz "),
            "equality-failing complement is cmovnz: {cmov:?}"
        );
        // the zero comparison is the test idiom, exactly as the branch
        // fusion emits it
        assert!(
            lowered
                .lines
                .iter()
                .any(|line| matches!(line, Line::Inst { text, .. } if text.starts_with("test "))),
            "the zero-equality comparison emits the test idiom"
        );
    }

    /// The fusion discipline is structural, not advisory: a comparison
    /// separated from its select by intervening computation cannot keep
    /// flags across the arithmetic emissions, so the backend refuses the
    /// shape rather than emitting a silently wrong chain.
    #[test]
    fn select_with_non_adjacent_comparison_rejects() {
        let mut f = crate::coreir::clamp8_example();
        // insert an arithmetic instruction between the comparison and
        // the select - the flags die at the insertion's own emission
        let body = &mut f.blocks[2].insts;
        let pos = body
            .iter()
            .position(|i| matches!(i.op, Op::Select(..)))
            .expect("the body carries a select");
        body.insert(
            pos,
            Inst {
                result: 90,
                op: Op::Add(Ty::I32, 15, 15),
            },
        );
        type_check(&f).expect("the reordered body is still type-correct");
        let err = match lower(&f) {
            Ok(_) => panic!("a non-adjacent select comparison must not lower"),
            Err(err) => err,
        };
        assert!(
            err.contains("immediately precede"),
            "unexpected error: {err}"
        );
    }

    /// A comparison feeding anything besides its select would ask for a
    /// second flag consumption the re-emitted cmp cannot answer: the
    /// first consumer's chain may already have clobbered the operands.
    #[test]
    fn select_comparison_with_further_uses_rejects() {
        let mut f = crate::coreir::clamp8_example();
        // duplicate the select with a second consumer of the same
        // comparison, adjacent to the first so adjacency itself passes
        let body = &mut f.blocks[2].insts;
        let pos = body
            .iter()
            .position(|i| matches!(i.op, Op::Select(..)))
            .expect("the body carries a select");
        body.insert(
            pos + 1,
            Inst {
                result: 91,
                op: Op::Select(Ty::I32, 16, 15, 6),
            },
        );
        type_check(&f).expect("the duplicated select is type-correct");
        let err = match lower(&f) {
            Ok(_) => panic!("a multiply-used select comparison must not lower"),
            Err(err) => err,
        };
        assert!(err.contains("further uses"), "unexpected error: {err}");
    }

    /// Width-64 selection is outside the cmov32 chain honestly: moving
    /// only the low halves would truncate the arms.
    #[test]
    fn i64_select_rejects_instead_of_truncating_to_cmov32() {
        let f = Function {
            name: "select64".into(),
            result_ty: Ty::I64,
            mem: vec![],
            invariants: std::collections::HashMap::new(),
            contract: None,
            loop_annotations: std::collections::HashMap::new(),
            blocks: vec![Block {
                params: vec![(0, Ty::I64), (1, Ty::I64)],
                insts: vec![
                    Inst {
                        result: 2,
                        op: Op::Eq(Ty::I64, 0, 1),
                    },
                    Inst {
                        result: 3,
                        op: Op::Select(Ty::I64, 2, 0, 1),
                    },
                ],
                term: Terminator::Ret(3),
            }],
        };
        type_check(&f).expect("the width-64 select is type-correct");
        let err = match lower(&f) {
            Ok(_) => panic!("i64 select must not lower through cmov32"),
            Err(err) => err,
        };
        assert!(err.contains("cmov32"), "unexpected error: {err}");
    }

    #[test]
    fn i64_ult_rejects_instead_of_truncating_to_cmp32() {
        let f = Function {
            name: "ult64".into(),
            result_ty: Ty::I64,
            mem: vec![],
            invariants: std::collections::HashMap::new(),
            contract: None,
            loop_annotations: std::collections::HashMap::new(),
            blocks: vec![
                Block {
                    params: vec![(0, Ty::I64), (1, Ty::I64)],
                    insts: vec![Inst {
                        result: 2,
                        op: Op::Ult(Ty::I64, 0, 1),
                    }],
                    term: Terminator::Cbr(2, 1, vec![], 2, vec![]),
                },
                Block {
                    params: vec![],
                    insts: vec![],
                    term: Terminator::Ret(0),
                },
                Block {
                    params: vec![],
                    insts: vec![],
                    term: Terminator::Ret(1),
                },
            ],
        };
        type_check(&f).expect("i64 ult fixture type-checks");
        let err = match lower(&f) {
            Ok(_) => panic!("i64 ult must not lower through cmp32"),
            Err(err) => err,
        };
        assert!(err.contains("cmp32"), "unexpected error: {err}");
    }

    /// Copies bound on a backedge to the entry block must not execute on
    /// the function's initial entry: block 0 has an implicit caller edge in
    /// addition to its explicit CFG predecessors.
    #[test]
    fn entry_backedge_copies_do_not_execute_on_initial_entry() {
        let f = Function {
            name: "entry_loop".into(),
            result_ty: Ty::I64,
            mem: vec![],
            invariants: std::collections::HashMap::new(),
            contract: None,
            loop_annotations: std::collections::HashMap::new(),
            blocks: vec![
                Block {
                    params: vec![(0, Ty::I64)],
                    insts: vec![
                        Inst {
                            result: 1,
                            op: Op::Const(Ty::I64, 0),
                        },
                        Inst {
                            result: 2,
                            op: Op::Const(Ty::I64, 1),
                        },
                        Inst {
                            result: 3,
                            op: Op::Sub(Ty::I64, 0, 2),
                        },
                        Inst {
                            result: 4,
                            op: Op::Eq(Ty::I64, 0, 1),
                        },
                    ],
                    term: Terminator::Cbr(4, 1, vec![0], 0, vec![3]),
                },
                Block {
                    params: vec![(5, Ty::I64)],
                    insts: vec![],
                    term: Terminator::Ret(5),
                },
            ],
        };
        type_check(&f).expect("the entry-loop function is type-correct");
        let lowered = lower(&f).expect("the entry loop lowers");
        let asm = render_implementation(&lowered);
        assert!(
            !asm.trim_start().starts_with(
                "block0:
  mov rdi, rax"
            ),
            "backedge copy executed unconditionally at initial entry:
{asm}"
        );
        let trampoline = asm
            .find("tramp0f:")
            .expect("the else edge uses a trampoline");
        let copy = asm[trampoline..]
            .find("mov rdi, rax")
            .map(|offset| trampoline + offset)
            .expect("the backedge copy remains edge-local in its trampoline");
        let jump = asm[copy..]
            .find("jmp near block0")
            .map(|offset| copy + offset)
            .expect("the trampoline returns to the entry loop head");
        let head = asm.find("block0:").expect("entry label");
        assert!(
            head < copy && copy < jump,
            "misordered entry-loop lowering:
{asm}"
        );
    }

    /// Two non-zero constants cannot both occupy the scratch register for
    /// a fused comparison; that shape belongs to constant folding and must
    /// reject honestly rather than compare scratch against itself.
    #[test]
    fn fused_comparison_of_two_nonzero_constants_rejects() {
        let f = Function {
            name: "const_eq".into(),
            result_ty: Ty::I64,
            mem: vec![],
            invariants: std::collections::HashMap::new(),
            contract: None,
            loop_annotations: std::collections::HashMap::new(),
            blocks: vec![
                Block {
                    params: vec![(0, Ty::I64)],
                    insts: vec![
                        Inst {
                            result: 1,
                            op: Op::Const(Ty::I64, 1),
                        },
                        Inst {
                            result: 2,
                            op: Op::Const(Ty::I64, 2),
                        },
                        Inst {
                            result: 4,
                            op: Op::Const(Ty::I64, 7),
                        },
                        Inst {
                            result: 5,
                            op: Op::Const(Ty::I64, 8),
                        },
                        Inst {
                            result: 3,
                            op: Op::Eq(Ty::I64, 1, 2),
                        },
                    ],
                    term: Terminator::Cbr(3, 1, vec![], 2, vec![]),
                },
                Block {
                    params: vec![],
                    insts: vec![],
                    term: Terminator::Ret(4),
                },
                Block {
                    params: vec![],
                    insts: vec![],
                    term: Terminator::Ret(5),
                },
            ],
        };
        type_check(&f).expect("the constant-comparison function is type-correct");
        let err = match lower(&f) {
            Ok(_) => panic!("constant comparison must not compare scratch with itself"),
            Err(err) => err,
        };
        assert!(err.contains("constant"), "unexpected error: {err}");
    }

    /// Noncommutative subtraction must not clobber its right operand when
    /// the result reuses that operand's register.  The allocator
    /// deliberately reuses the second entry parameter's pool home here.
    #[test]
    fn constant_minus_register_does_not_clobber_the_right_operand() {
        let f = Function {
            name: "const_sub".into(),
            result_ty: Ty::I64,
            mem: vec![],
            invariants: std::collections::HashMap::new(),
            contract: None,
            loop_annotations: std::collections::HashMap::new(),
            blocks: vec![Block {
                params: vec![(0, Ty::I64), (1, Ty::I64)],
                insts: vec![
                    Inst {
                        result: 2,
                        op: Op::Const(Ty::I64, 10),
                    },
                    Inst {
                        result: 3,
                        op: Op::Sub(Ty::I64, 2, 1),
                    },
                ],
                term: Terminator::Ret(3),
            }],
        };
        type_check(&f).expect("the subtraction function is type-correct");
        let lowered = lower(&f).expect("the subtraction lowers");
        let alloc = allocate(&f).expect("allocation");
        assert_eq!(
            alloc.map[&3], alloc.map[&1],
            "test must exercise the aliasing shape"
        );
        let asm = render_implementation(&lowered);
        assert!(
            !asm.contains("sub rsi, rsi"),
            "the right operand was clobbered before subtraction:
{asm}"
        );
        let materialize = asm
            .find("mov r11d, 10")
            .expect("constant materializes in scratch");
        let subtract = asm
            .find("sub r11, rsi")
            .expect("subtraction reads the original right operand");
        let copy_back = asm
            .find("mov rsi, r11")
            .expect("result copies back to its home");
        assert!(
            materialize < subtract && subtract < copy_back,
            "scratch-mediated subtraction sequence is missing or misordered:
{asm}"
        );
    }

    /// Byte arithmetic wraps at eight bits.  Since narrow values are
    /// zero-extended in machine registers, an i8 add/sub must restore
    /// the invariant with an explicit mask rather than leak carry bits.
    #[test]
    fn i8_addition_masks_back_to_the_byte_width() {
        let f = Function {
            name: "byte_add".into(),
            result_ty: Ty::I32,
            mem: vec![MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(0),
                length: RegionTerm::Const(1),
                readable: true,
                writable: false,
                initialized: true,
            }],
            invariants: std::collections::HashMap::new(),
            contract: None,
            loop_annotations: std::collections::HashMap::new(),
            blocks: vec![Block {
                params: vec![(0, Ty::I64)],
                insts: vec![
                    Inst {
                        result: 1,
                        op: Op::Load8(MemObj("mem0"), 0),
                    },
                    Inst {
                        result: 2,
                        op: Op::Const(Ty::I8, 1),
                    },
                    Inst {
                        result: 3,
                        op: Op::Add(Ty::I8, 1, 2),
                    },
                    Inst {
                        result: 4,
                        op: Op::Zext(Ty::I32, 3),
                    },
                ],
                term: Terminator::Ret(4),
            }],
        };
        type_check(&f).expect("the byte arithmetic function is type-correct");
        let lowered = lower(&f).expect("byte arithmetic lowers");
        let asm = render_implementation(&lowered);
        let masks = asm
            .lines()
            .filter(|line| line.trim_start().starts_with("and "))
            .count();
        assert_eq!(
            masks, 1,
            "the byte result must carry exactly one explicit mask:
{asm}"
        );
        assert!(
            asm.lines()
                .any(|line| line.trim_start().starts_with("and ") && line.contains("255")),
            "the mask must be the byte-width mask:
{asm}"
        );
    }

    /// Narrow entry parameters arrive with unspecified upper register
    /// bits, so the backend must not pretend its zero-extended register
    /// invariant already holds for them.
    #[test]
    fn narrow_entry_parameters_reject_instead_of_comparing_upper_bits() {
        let f = Function {
            name: "narrow_eq".into(),
            result_ty: Ty::I32,
            mem: vec![],
            invariants: std::collections::HashMap::new(),
            contract: None,
            loop_annotations: std::collections::HashMap::new(),
            blocks: vec![
                Block {
                    params: vec![(0, Ty::I32), (1, Ty::I32)],
                    insts: vec![
                        Inst {
                            result: 2,
                            op: Op::Const(Ty::I32, 0),
                        },
                        Inst {
                            result: 3,
                            op: Op::Const(Ty::I32, 1),
                        },
                        Inst {
                            result: 4,
                            op: Op::Eq(Ty::I32, 0, 1),
                        },
                    ],
                    term: Terminator::Cbr(4, 1, vec![], 2, vec![]),
                },
                Block {
                    params: vec![],
                    insts: vec![],
                    term: Terminator::Ret(3),
                },
                Block {
                    params: vec![],
                    insts: vec![],
                    term: Terminator::Ret(2),
                },
            ],
        };
        type_check(&f).expect("the narrow-entry function is type-correct");
        let err = match lower(&f) {
            Ok(_) => panic!("the backend must not silently compare unspecified upper bits"),
            Err(err) => err,
        };
        assert!(err.contains("entry parameter"), "unexpected error: {err}");
    }

    /// Width-64 constants above the zero-extending imm32 materialization
    /// range must reject honestly rather than truncate to imm32.
    #[test]
    fn large_i64_constant_rejects_instead_of_truncating() {
        let mut f = crate::coreir::sum32_example();
        for inst in &mut f.blocks[0].insts {
            if matches!(inst.op, Op::Const(Ty::I64, 1)) {
                inst.op = Op::Const(Ty::I64, 0x1_0000_0001);
            }
        }
        type_check(&f).expect("the constant itself is type-correct");
        let err = match lower(&f) {
            Ok(_) => panic!("the backend must not truncate a large i64 constant"),
            Err(err) => err,
        };
        assert!(err.contains("constant"), "unexpected error: {err}");
    }

    /// The nested-loop backend probe: the smallest nested shape - an
    /// outer countdown reinitializing an inner countdown per iteration -
    /// type checks, lowers to machine bytes, and the recovered CFG is
    /// exactly two nested natural loops: reducible control flow the
    /// audit's hierarchical design then speaks about.  Retiring this
    /// first, ahead of the audit architecture: if the backend could not
    /// lay out nesting, the increment would reshape.
    #[test]
    fn nestprobe_lowers_to_a_reducible_nested_cfg() {
        let f = crate::coreir::nestprobe_example();
        type_check(&f).unwrap();
        let lowered = lower(&f).unwrap();
        let placed = crate::x86::decode_all(&lowered.bytes).unwrap();
        let cfg = crate::x86::build_cfg(&placed, lowered.bytes.len()).unwrap();
        assert_eq!(cfg.loops.len(), 2, "two natural loops in the nest");
        let mut by_size: Vec<_> = cfg.loops.iter().collect();
        by_size.sort_by_key(|l| l.body.len());
        let inner = by_size[0];
        let outer = by_size[1];
        assert!(
            outer.body.contains(&inner.head) && outer.body.contains(&inner.latch),
            "the inner loop is entirely inside the outer body"
        );
        assert!(
            !inner.body.contains(&outer.head),
            "nesting, not interleaving: the outer head is outside the inner body"
        );
    }

    /// The memory-bearing nest: the matrix copy type checks, passes the
    /// compile-time memory discipline across two nesting levels, and
    /// lowers to exactly the nested reducible shape - the cursors live
    /// across the inner loop, the store shim clobbering neither them
    /// nor the counts.
    #[test]
    fn cubecopy_lowers_to_a_reducible_three_level_cfg() {
        let f = crate::coreir::cubecopy_example();
        crate::coreir::type_check(&f).expect("cubecopy type checks");
        let lowered = lower(&f).expect("cubecopy lowers with its contract");
        let placed = crate::x86::decode_all(&lowered.bytes).unwrap();
        let cfg = crate::x86::build_cfg(&placed, lowered.bytes.len()).unwrap();
        assert_eq!(cfg.loops.len(), 3, "three natural loops in the cube nest");
        let mut by_size: Vec<_> = cfg.loops.iter().collect();
        by_size.sort_by_key(|l| l.body.len());
        let inner = by_size[0];
        let middle = by_size[1];
        let outer = by_size[2];
        assert!(
            middle.body.contains(&inner.head) && middle.body.contains(&inner.latch),
            "the inner loop is entirely inside the middle body"
        );
        assert!(
            outer.body.contains(&middle.head) && outer.body.contains(&middle.latch),
            "the middle loop is entirely inside the outer body"
        );
        assert!(
            !inner.body.contains(&middle.head) && !middle.body.contains(&outer.head),
            "nesting, not interleaving"
        );
    }

    #[test]
    fn matcopy_lowers_to_a_reducible_nested_cfg() {
        let f = crate::coreir::matcopy_example();
        type_check(&f).unwrap();
        let lowered = lower(&f).unwrap();
        let placed = crate::x86::decode_all(&lowered.bytes).unwrap();
        let cfg = crate::x86::build_cfg(&placed, lowered.bytes.len()).unwrap();
        assert_eq!(cfg.loops.len(), 2, "two natural loops in the matrix nest");
        let mut by_size: Vec<_> = cfg.loops.iter().collect();
        by_size.sort_by_key(|l| l.body.len());
        let inner = by_size[0];
        let outer = by_size[1];
        assert!(
            outer.body.contains(&inner.head) && outer.body.contains(&inner.latch),
            "the inner loop is entirely inside the outer body"
        );
        assert!(
            !inner.body.contains(&outer.head),
            "nesting, not interleaving: the outer head is outside the inner body"
        );
    }

    /// The inverted layout - then edge fallthrough - exercises the
    /// else-trampoline arm: permuting block order must still lower, and
    /// both edges must keep their copies on their own paths.
    #[test]
    fn inverted_layout_lowers_with_else_trampoline() {
        let mut f = crate::coreir::sum32_example();
        // order [entry, check, exit, body]: the exit block becomes the
        // fallthrough of the check's conditional branch.
        let body = f.blocks.remove(2);
        f.blocks.push(body);
        // renumber: old 2 (body) is now 3, old 3 (exit) is now 2 - the
        // branch targets are block indices, so rewrite them.
        for block in &mut f.blocks {
            let remap = |t: &mut BlockId| {
                *t = match *t {
                    2 => 3,
                    3 => 2,
                    x => x,
                };
            };
            match &mut block.term {
                Terminator::Br(t, _) => remap(t),
                Terminator::Cbr(_, tt, _, ft, _) => {
                    remap(tt);
                    remap(ft);
                }
                Terminator::Ret(_) => {}
            }
        }
        // the ghost invariant anchoring follows the blocks: invariant
        // keys are block indices, so the permutation remaps them exactly
        // as it remaps the branch targets - block 2 (body) is now 3
        let inv2 = f.invariants.remove(&2u32);
        if let Some(facts) = inv2 {
            f.invariants.insert(3u32, facts);
        }
        type_check(&f).unwrap();
        let lowered = lower(&f).unwrap();
        let text: Vec<&str> = lowered
            .lines
            .iter()
            .map(|l| match l {
                Line::Label(n) => n.as_str(),
                Line::Inst { text, .. } => text.as_str(),
                Line::Branch { text } => text.as_str(),
            })
            .collect();
        // the else edge (loop body) is the body's only incoming edge, so
        // the copy-sinking discipline carries its copies at the body
        // block's head and the conditional jump goes DIRECT - no
        // trampoline, no backward non-dominance edge.  This is exactly
        // the reducible shape the inductive audit's CFG analysis
        // validates.
        assert!(
            text.iter().any(|t| *t == "jnz block3"),
            "inverted layout must jump directly to the single-predecessor body: {text:?}"
        );
        assert!(
            !text.iter().any(|t| t.starts_with("tramp")),
            "no trampoline is emitted for single-predecessor targets: {text:?}"
        );
        // the sunk copies execute at the body block's head, before any
        // of the body's own instructions
        let at = text
            .iter()
            .position(|t| *t == "block3")
            .expect("body label");
        assert_eq!(
            &text[at + 1..at + 4],
            ["mov r11, rsi", "mov rsi, r10", "mov r10, r11"],
            "the edge copies sink to the body head: {text:?}"
        );
    }

    /// Trampolines still carry what sinking cannot: edge copies into a
    /// MULTI-predecessor target, where different edges bind the block
    /// parameters differently and no block-head placement can implement
    /// the transfer.  The diamond here branches into a merge block both
    /// directly (the conditional's taken edge, carrying copies) and
    /// through the else arm - the merge has two incoming edges, the
    /// copies cannot sink, and the taken edge trampolines.
    #[test]
    fn multi_predecessor_edge_still_trampolines() {
        // entry (block0) branches on len == 0:
        //   nonzero:  fall through to block1, which jumps the merge with 1
        //   zero:     the jz TAKEN edge jumps the merge directly with 0
        // block2 is the merge with two predecessors (the conditional edge
        // and block1's unconditional edge); it is not adjacent to block0
        // in emission order, so the taken edge cannot fall through and -
        // the target being multi-predecessor - its copies cannot sink.
        let len_in = 0u32;
        let zero64 = 1u32;
        let is_zero = 2u32;
        let one64 = 3u32;
        let vm = 4u32;
        let f = crate::coreir::Function {
            name: "diamond".into(),
            result_ty: crate::coreir::Ty::I64,
            mem: vec![],
            invariants: std::collections::HashMap::new(),
            contract: None,
            loop_annotations: std::collections::HashMap::new(),
            blocks: vec![
                crate::coreir::Block {
                    params: vec![(len_in, crate::coreir::Ty::I64)],
                    insts: vec![
                        crate::coreir::Inst {
                            result: zero64,
                            op: crate::coreir::Op::Const(crate::coreir::Ty::I64, 0),
                        },
                        crate::coreir::Inst {
                            result: is_zero,
                            op: crate::coreir::Op::Eq(crate::coreir::Ty::I64, len_in, zero64),
                        },
                    ],
                    term: crate::coreir::Terminator::Cbr(is_zero, 2, vec![zero64], 1, vec![]),
                },
                crate::coreir::Block {
                    params: vec![],
                    insts: vec![crate::coreir::Inst {
                        result: one64,
                        op: crate::coreir::Op::Const(crate::coreir::Ty::I64, 1),
                    }],
                    term: crate::coreir::Terminator::Br(2, vec![one64]),
                },
                crate::coreir::Block {
                    params: vec![(vm, crate::coreir::Ty::I64)],
                    insts: vec![],
                    term: crate::coreir::Terminator::Ret(vm),
                },
            ],
        };
        crate::coreir::type_check(&f).unwrap();
        let lowered = lower(&f).unwrap();
        let text: Vec<&str> = lowered
            .lines
            .iter()
            .map(|l| match l {
                Line::Label(n) => n.as_str(),
                Line::Inst { text, .. } => text.as_str(),
                Line::Branch { text } => text.as_str(),
            })
            .collect();
        assert!(
            text.iter().any(|t| t.starts_with("tramp")),
            "the multi-predecessor merge edge must trampoline: {text:?}"
        );
    }

    /// The write side compiles: copy8 lowers through the pinned shim
    /// path - every store is the ABI-fixed form, the address and byte
    /// moved into place immediately before it.
    #[test]
    fn copy8_example_lowers_with_pinned_stores() {
        let lowered = lower(&crate::coreir::copy8_example()).unwrap();
        let text: Vec<&str> = lowered
            .lines
            .iter()
            .map(|l| match l {
                Line::Label(n) => n.as_str(),
                Line::Inst { text, .. } => text.as_str(),
                Line::Branch { text } => text.as_str(),
            })
            .collect();
        for line in &text {
            println!("{line}");
        }
        // exactly one store, in the loop body, in the auditable form
        let stores: Vec<&&str> = text
            .iter()
            .filter(|t| **t == "mov byte [rdi], al")
            .collect();
        assert_eq!(
            stores.len(),
            1,
            "the copy loop stores exactly once: {text:?}"
        );
    }

    #[test]
    fn sum32_example_lowers() {
        let lowered = lower(&crate::coreir::sum32_example()).unwrap();
        for line in &lowered.lines {
            match line {
                Line::Label(name) => println!("{name}:"),
                Line::Inst { text, bytes } => {
                    let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
                    println!("  {text} @ {hex}");
                }
                Line::Branch { text } => println!("  {text}"),
            }
        }
        println!("flat bytes: {:02x?}", lowered.bytes);
    }

    /// The return move is width-aware: a width-64 result must copy the
    /// full register into rax, because the width-32 form silently
    /// truncates the upper half whenever the allocator homes the result
    /// elsewhere.  This fixture's result homes in rsi (the second entry
    /// parameter's pool home), so the correct bytes are the REX.W form
    /// `48 89 f0` - never the truncating `89 f0`.
    #[test]
    fn width64_result_returns_through_a_full_width_move() {
        let f = Function {
            name: "wide_ret".into(),
            result_ty: Ty::I64,
            mem: vec![],
            invariants: std::collections::HashMap::new(),
            contract: None,
            loop_annotations: std::collections::HashMap::new(),
            blocks: vec![Block {
                params: vec![(0, Ty::I64), (1, Ty::I64)],
                insts: vec![
                    Inst {
                        result: 2,
                        op: Op::Const(Ty::I64, 10),
                    },
                    Inst {
                        result: 3,
                        op: Op::Sub(Ty::I64, 2, 1),
                    },
                ],
                term: Terminator::Ret(3),
            }],
        };
        type_check(&f).expect("the function is type-correct");
        let lowered = lower(&f).expect("the function lowers");
        let alloc = allocate(&f).expect("allocation");
        assert_eq!(alloc.map[&3], RSI, "fixture must home the result in rsi");
        // mov rax, rsi @ 48 89 f0, then ret @ c3: the last four bytes.
        let tail = &lowered.bytes[lowered.bytes.len() - 4..];
        assert_eq!(
            tail,
            &[0x48, 0x89, 0xf0, 0xc3],
            "width-64 return move must be the REX.W form: {:02x?}",
            lowered.bytes
        );
    }
}
