//! Machine-code minimality evidence for a deliberately small x86-64 slice.
//!
//! This module is the first controlled step of the optimization pivot: it
//! does not make the existing artifact verifier broader, and it does not
//! claim cycle or energy optimality.  It certifies one exact, finite
//! statement:
//!
//! * the candidate straight-line register program computes the specified
//!   width-64 bitvector function for every initial value of every
//!   architectural register in the declared implementation space; and
//! * every strictly byte-cheaper program in that explicitly declared
//!   implementation space is refuted by a concrete initial register state.
//!
//! Correctness is proved by an independently checked LRAT certificate.
//! Minimality is proved by exhaustive enumeration of the finite cheaper
//! implementation set plus one concrete counterexample per member.  The
//! search, the SAT solver, and the deterministic test vectors are all
//! generation-side only: audit re-encodes the formula, checks the LRAT
//! proof, regenerates the enumeration, and concretely evaluates every
//! refutation.  No solver verdict is trusted.
//!
//! Scope boundary (model version 6): register-direct `mov/add/sub` and the
//! bitwise `and/or/xor` forms, the unary single-operand forms
//! `inc/dec/not/neg` (canonically zero in the third wire field), plus the
//! immediate forms `add/sub/and/or/xor r64,imm` in the sign-extended
//! 83/81 group encodings, `mov r64,imm32`, and the constant-count
//! `shl r64,imm8` form whose count discipline is canonically below the
//! width, all at width 64, with
//! immediates restricted to a finite declared set of sign-extended-32
//! values; straight-line code ending in one implicit `ret`; no memory,
//! flags consumption, branches, calls, or resource model beyond exact
//! encoded byte length.  Immediate encodings are canonical minimal-length
//! forms, so cost is a non-trivial function of the operand value.  Flags
//! are written by the x86 instructions but never read inside this
//! vocabulary, so they are irrelevant to the output property certified.

use crate::arena::{Arena, TermId};
use crate::bv::{Blaster, Bvx, Lit, Node as BvNode, Ref};
use crate::cbor::Value;
use crate::certcbor::{Assembler, Tables};
use crate::csat::{Solver, Verdict};
use crate::logic::Sort;
use crate::lrat::{Certificate, check_model};
use crate::refine;
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap, HashSet};

pub const OPTIMALITY_FORMAT_VERSION: u64 = 1;
pub const OPTIMALITY_MODEL_VERSION: u64 = 6;
pub const COST_X86_64_ENCODED_BYTES_V1: u64 = 1;
pub const RET_COST: u64 = 1;
const SCRATCH_PREFIX: &str = "optproof_init_r";

/// The operations admitted by model version 5.  Ids are persistent wire
/// assignments, never Rust enum ordering accidents.  Ids 0-2 are the
/// register-direct forms of model 1; ids 3-5 are the immediate forms added
/// in model 2; ids 6-8 are the bitwise register-direct forms added in
/// model 3; ids 9-12 are the unary single-operand forms added in model 4;
/// ids 13-15 are the bitwise immediate forms added in model 5; id 16 is
/// the constant-count shift-left form added in model 6.
/// The operation id alone determines the operand kind, so the
/// flat `[op, dst, operand]` wire triple is unambiguous.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Binop {
    Mov64,
    Add64,
    Sub64,
    AddImm64,
    SubImm64,
    MovImm64,
    And64,
    Or64,
    Xor64,
    Inc64,
    Dec64,
    Not64,
    Neg64,
    AndImm64,
    OrImm64,
    XorImm64,
    ShlImm64,
}

impl Binop {
    pub fn id(self) -> u64 {
        match self {
            Self::Mov64 => 0,
            Self::Add64 => 1,
            Self::Sub64 => 2,
            Self::And64 => 6,
            Self::Or64 => 7,
            Self::Xor64 => 8,
            Self::Inc64 => 9,
            Self::Dec64 => 10,
            Self::Not64 => 11,
            Self::Neg64 => 12,
            Self::AddImm64 => 3,
            Self::SubImm64 => 4,
            Self::MovImm64 => 5,
            Self::AndImm64 => 13,
            Self::OrImm64 => 14,
            Self::XorImm64 => 15,
            Self::ShlImm64 => 16,
        }
    }

    pub fn from_id(id: u64) -> Result<Binop, String> {
        match id {
            0 => Ok(Binop::Mov64),
            1 => Ok(Binop::Add64),
            2 => Ok(Binop::Sub64),
            3 => Ok(Binop::AddImm64),
            4 => Ok(Binop::SubImm64),
            5 => Ok(Binop::MovImm64),
            6 => Ok(Binop::And64),
            7 => Ok(Binop::Or64),
            8 => Ok(Binop::Xor64),
            9 => Ok(Binop::Inc64),
            10 => Ok(Binop::Dec64),
            11 => Ok(Binop::Not64),
            12 => Ok(Binop::Neg64),
            13 => Ok(Binop::AndImm64),
            14 => Ok(Binop::OrImm64),
            15 => Ok(Binop::XorImm64),
            16 => Ok(Binop::ShlImm64),
            other => Err(format!("unknown optimality instruction op {other}")),
        }
    }

    /// Whether the third wire operand is an immediate value rather than a
    /// source register number.
    pub fn is_immediate_form(self) -> bool {
        matches!(
            self,
            Self::AddImm64
                | Self::SubImm64
                | Self::MovImm64
                | Self::AndImm64
                | Self::OrImm64
                | Self::XorImm64
                | Self::ShlImm64
        )
    }

    /// Whether the operation is a constant-count shift form.  Shift counts
    /// are immediates of a different kind than the ALU operands: the x86
    /// encoding is always exactly one count byte (no imm32 form exists),
    /// hardware masks the count modulo the operand width, and the model
    /// restricts counts below 64 so the masking is unobservable, the byte
    /// encoding is injective in the operand value, and no semantically
    /// redundant instructions enter the implementation space.
    pub fn is_shift_form(self) -> bool {
        matches!(self, Self::ShlImm64)
    }

    /// Whether the operation is a single-operand unary form.  Unary
    /// instructions have no third operand at all: the canonical wire
    /// triple carries zero in the operand field, and validation rejects
    /// any other value so exactly one encoding of the instruction exists.
    pub fn is_unary(self) -> bool {
        matches!(self, Self::Inc64 | Self::Dec64 | Self::Not64 | Self::Neg64)
    }

    /// The (opcode, modrm reg-field digit) of the FF/F7 unary group forms.
    fn unary_group(self) -> (u8, u8) {
        match self {
            Self::Inc64 => (0xff, 0),
            Self::Dec64 => (0xff, 1),
            Self::Not64 => (0xf7, 2),
            Self::Neg64 => (0xf7, 3),
            other => unreachable!("{other:?} is not a unary group operation"),
        }
    }

    fn reg_reg_opcode(self) -> u8 {
        match self {
            // All six forms use the x86 /r register-direct direction in
            // which the modrm reg field is the source and r/m is the dst.
            Self::Mov64 => 0x89,
            Self::Add64 => 0x01,
            Self::Sub64 => 0x29,
            Self::And64 => 0x21,
            Self::Or64 => 0x09,
            Self::Xor64 => 0x31,
            other => unreachable!("{other:?} is not a register-register operation"),
        }
    }

    /// The modrm reg-field extension of the 83/81 group forms.  The digits
    /// are the x86 group1 assignment exactly: 0=add, 1=or, 4=and, 5=sub,
    /// 6=xor — `group1_op` in the Sail model (model/insn_alu.sail lines
    /// 90-101), shared by the imm8 and imm32 encodings alike.
    fn imm_group_digit(self) -> u8 {
        match self {
            Self::AddImm64 | Self::MovImm64 => 0,
            Self::OrImm64 => 1,
            Self::AndImm64 => 4,
            Self::SubImm64 => 5,
            Self::XorImm64 => 6,
            other => unreachable!("{other:?} is not an immediate group operation"),
        }
    }
}

/// One width-64 instruction of the optimality fragment.  Register numbers
/// are the architectural x86-64 encoding numbers (rax=0, rcx=1, ...,
/// r15=15).  `operand` is the source register number for register-direct
/// operations and the immediate value for immediate operations; the
/// operation id fixes which reading applies, so no separate tag exists.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Instruction {
    pub op: Binop,
    pub dst: u8,
    pub operand: u64,
}

impl Instruction {
    pub fn new(op: Binop, dst: u8, src: u8) -> Instruction {
        assert!(
            !op.is_immediate_form() && !op.is_unary(),
            "{op:?} takes no source register operand"
        );
        Instruction {
            op,
            dst,
            operand: src as u64,
        }
    }

    pub fn unary(op: Binop, dst: u8) -> Instruction {
        assert!(op.is_unary(), "{op:?} is not a unary operation");
        Instruction {
            op,
            dst,
            operand: 0,
        }
    }

    pub fn imm(op: Binop, dst: u8, imm: u64) -> Instruction {
        assert!(
            op.is_immediate_form(),
            "{op:?} takes a source register operand, not an immediate"
        );
        Instruction {
            op,
            dst,
            operand: imm,
        }
    }

    /// Source register of a register-direct instruction.  Validation
    /// against the machine contract is what makes the u64 truncation lossless.
    pub fn src(&self) -> u8 {
        debug_assert!(!self.op.is_immediate_form());
        self.operand as u8
    }

    /// Immediate value of an immediate-form instruction.
    pub fn immediate(&self) -> u64 {
        debug_assert!(self.op.is_immediate_form());
        self.operand
    }
}

/// Whether a 64-bit value is exactly the sign extension of its low 32
/// bits - the only values x86 imm32 encodings can denote at width 64.
pub fn imm32_signext_representable(value: u64) -> bool {
    (value as u32 as i32) as i64 as u64 == value
}

/// Whether a 64-bit value is exactly the sign extension of its low 8 bits.
fn imm8_signext_representable(value: u64) -> bool {
    (value as u8 as i8) as i64 as u64 == value
}

pub type Program = Vec<Instruction>;

/// The functional and architectural binding of the finite implementation
/// space.  Registers not appearing in `inputs` are universally quantified
/// scratch inputs: correctness may not depend on their initial values.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineContract {
    pub width: u32,
    pub registers: Vec<u8>,
    /// `(register, specification variable)`, sorted by register.
    pub inputs: Vec<(u8, String)>,
    pub output: u8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchSpace {
    /// Sorted, duplicate-free operation alphabet.
    pub ops: Vec<Binop>,
    /// Sorted, duplicate-free immediate values immediate-form instructions
    /// may use.  Every value must be exactly sign-extended-representable in
    /// 32 bits, since no wider immediate encoding is in the fragment.  An
    /// empty list simply admits no immediate-form instruction.
    pub immediates: Vec<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refutation {
    pub program: Program,
    /// Complete initial state of every machine register, sorted by register.
    pub initial: Vec<(u8, u64)>,
}

/// Generation-time logical content of one optimality document.  `spec`
/// belongs to the arena passed together with this value; document decoding
/// uses the separately owned `DecodedOptimality` representation instead.
#[derive(Debug, Clone)]
pub struct OptimalityEvidence {
    pub machine: MachineContract,
    pub spec: TermId,
    pub candidate: Program,
    pub search: SearchSpace,
    pub correctness: Certificate,
    pub refutations: Vec<Refutation>,
}

pub struct GeneratedDocument {
    pub arena: Arena,
    pub spec: TermId,
    pub evidence: OptimalityEvidence,
    pub bytes: Vec<u8>,
    pub summary: AuditSummary,
}

pub struct DecodedOptimality {
    pub arena: Arena,
    pub spec: TermId,
    pub machine: MachineContract,
    pub candidate: Program,
    pub candidate_bytes: Vec<u8>,
    pub search: SearchSpace,
    pub correctness: Certificate,
    pub refutations: Vec<Refutation>,
}

#[derive(Debug, Clone)]
pub struct AuditSummary {
    pub candidate_cost: u64,
    pub lower_cost_programs: usize,
    pub proof_vars: u32,
    pub proof_input_clauses: usize,
    pub proof_steps: usize,
}

// ---------------------------------------------------------------------------
// Exact instruction encodings and costs.
// ---------------------------------------------------------------------------

/// Encode one width-64 instruction exactly as x86-64 does, in its canonical
/// shortest form.  Register-direct operations are REX.W plus the operation
/// opcode plus one mod=11 modrm byte, with the modrm reg field as the
/// source and the r/m field as the destination.  Immediate operations are
/// the 83-group imm8 sign-extended form when that encoding denotes the
/// value exactly and the 81-group (or C7 mov) imm32 form otherwise; the
/// implementation space contains abstract instructions, so the encoding is
/// always the minimal-length one rather than a producer choice.
pub fn encode_instruction(instruction: Instruction) -> Result<Vec<u8>, String> {
    if instruction.dst >= 16 {
        return Err(format!(
            "destination register {} is outside the x86-64 architectural encoding",
            instruction.dst
        ));
    }
    let bbit = if instruction.dst & 8 != 0 { 0x01 } else { 0 };
    if instruction.op.is_unary() {
        // Single-operand FF/F7 group forms: REX.W, the group opcode, and
        // one mod=11 modrm byte whose reg field is the operation digit and
        // whose r/m field is the operand register.  inc/dec share FF with
        // digits /0 and /1; not/neg share F7 with /2 and /3.  The encoding
        // is three bytes always — one byte shorter than the 83-group imm8
        // form of the equivalent add/sub-immediate, which is exactly why
        // these operations matter to a byte-cost minimality model.
        let rex = 0x48 | bbit;
        let (opcode, digit) = instruction.op.unary_group();
        let modrm = 0xc0 | (digit << 3) | (instruction.dst & 7);
        return Ok(vec![rex, opcode, modrm]);
    }
    if !instruction.op.is_immediate_form() {
        let src = instruction.src();
        if src >= 16 {
            return Err(format!(
                "register pair {}/{src} is outside the x86-64 architectural encoding",
                instruction.dst
            ));
        }
        let rbit = if src & 8 != 0 { 0x04 } else { 0 };
        let rex = 0x48 | rbit | bbit;
        let modrm = 0xc0 | ((src & 7) << 3) | (instruction.dst & 7);
        return Ok(vec![rex, instruction.op.reg_reg_opcode(), modrm]);
    }
    let imm = instruction.immediate();
    if instruction.op.is_shift_form() {
        // C1 group shift by imm8: REX.W, the C1 opcode, one mod=11 modrm
        // byte whose reg field is the shift digit (/4 shl), and one count
        // byte.  The encoding is exactly four bytes always — there is no
        // imm32 shift-count encoding in the architecture — and validation
        // has already restricted the count below 64, so the byte is the
        // count exactly and hardware's modulo-64 masking (exec_shl,
        // model/insn_groups.sail lines 276-285) is unobservable.
        if imm >= 64 {
            return Err(format!(
                "shift count {imm} is outside the canonical below-64 count discipline"
            ));
        }
        let rex = 0x48 | bbit;
        let digit = match instruction.op {
            Binop::ShlImm64 => 4u8,
            other => unreachable!("{other:?} is not a shift operation"),
        };
        let modrm = 0xc0 | (digit << 3) | (instruction.dst & 7);
        return Ok(vec![rex, 0xc1, modrm, imm as u8]);
    }
    if !imm32_signext_representable(imm) {
        return Err(format!(
            "immediate {imm:#x} is not the sign extension of any 32-bit encoding"
        ));
    }
    let rex = 0x48 | bbit;
    let modrm = 0xc0 | (instruction.op.imm_group_digit() << 3) | (instruction.dst & 7);
    if instruction.op == Binop::MovImm64 {
        // mov r/m64, imm32 has only the C7 /0 imm32 form: there is no imm8
        // encoding of a mov-immediate in the x86-64 architecture.
        let mut out = vec![rex, 0xc7, modrm];
        out.extend_from_slice(&(imm as u32).to_le_bytes());
        return Ok(out);
    }
    if imm8_signext_representable(imm) {
        Ok(vec![rex, 0x83, modrm, imm as u8])
    } else {
        let mut out = vec![rex, 0x81, modrm];
        out.extend_from_slice(&(imm as u32).to_le_bytes());
        Ok(out)
    }
}

/// Program bytes include the implicit final `ret`.
pub fn encode_program(program: &[Instruction]) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    for instruction in program {
        out.extend_from_slice(&encode_instruction(*instruction)?);
    }
    out.push(0xc3);
    Ok(out)
}

pub fn program_cost(program: &[Instruction]) -> Result<u64, String> {
    let mut cost = RET_COST;
    for instruction in program {
        cost = cost
            .checked_add(encode_instruction(*instruction)?.len() as u64)
            .ok_or("program cost overflows u64")?;
    }
    Ok(cost)
}

fn validate_registers(registers: &[u8], context: &str) -> Result<(), String> {
    if registers.is_empty() {
        return Err(format!("{context}: register set is empty"));
    }
    for pair in registers.windows(2) {
        if pair[0] >= pair[1] {
            return Err(format!("{context}: registers are not strictly sorted"));
        }
    }
    for reg in registers {
        if *reg >= 16 {
            return Err(format!("{context}: register {reg} is not architectural"));
        }
    }
    Ok(())
}

fn validate_machine(machine: &MachineContract) -> Result<(), String> {
    if machine.width != 64 {
        return Err(format!(
            "optimality model v6 is width 64 exactly, not {}",
            machine.width
        ));
    }
    validate_registers(&machine.registers, "machine")?;
    if !machine.registers.contains(&machine.output) {
        return Err("machine: output register is outside the register set".into());
    }
    if machine.inputs.is_empty() {
        return Err("machine: at least one input binding is required".into());
    }
    let mut symbols = HashSet::new();
    for pair in machine.inputs.windows(2) {
        if pair[0].0 >= pair[1].0 {
            return Err("machine: input bindings are not sorted by register".into());
        }
    }
    for (reg, symbol) in &machine.inputs {
        if !machine.registers.contains(reg) {
            return Err(format!(
                "machine: input register {reg} is outside the register set"
            ));
        }
        if symbol.is_empty() {
            return Err("machine: empty input variable name".into());
        }
        if symbol.starts_with(SCRATCH_PREFIX) {
            return Err(format!(
                "machine: input variable '{symbol}' uses the reserved scratch namespace"
            ));
        }
        if !symbols.insert(symbol.as_str()) {
            return Err(format!(
                "machine: input variable '{symbol}' is bound more than once"
            ));
        }
    }
    Ok(())
}

fn validate_search(search: &SearchSpace) -> Result<(), String> {
    if search.ops.is_empty() {
        return Err("search space: operation alphabet is empty".into());
    }
    for pair in search.ops.windows(2) {
        if pair[0].id() >= pair[1].id() {
            return Err("search space: operations are not strictly sorted by persistent id".into());
        }
    }
    for pair in search.immediates.windows(2) {
        if pair[0] >= pair[1] {
            return Err("search space: immediates are not strictly sorted".into());
        }
    }
    for imm in &search.immediates {
        if !imm32_signext_representable(*imm) {
            return Err(format!(
                "search space: immediate {imm:#x} is not sign-extended-representable in 32 bits"
            ));
        }
    }
    Ok(())
}

fn validate_program(
    machine: &MachineContract,
    search: &SearchSpace,
    program: &[Instruction],
    context: &str,
) -> Result<(), String> {
    for (index, instruction) in program.iter().enumerate() {
        if !search.ops.contains(&instruction.op) {
            return Err(format!(
                "{context}: instruction {index} uses an operation outside the declared alphabet"
            ));
        }
        if instruction.op.is_immediate_form() {
            if !search.immediates.contains(&instruction.immediate()) {
                return Err(format!(
                    "{context}: instruction {index} uses an immediate outside the declared immediates"
                ));
            }
            if instruction.op.is_shift_form() && instruction.immediate() >= 64 {
                // Shift counts are canonically below the width: hardware
                // masks modulo 64, so a count at or above 64 is either a
                // semantically redundant instruction or — through values
                // sharing low encoding bytes — a second abstract form of
                // one encoding.  Neither enters the implementation space.
                return Err(format!(
                    "{context}: instruction {index} uses a shift count outside the below-64 canonical discipline"
                ));
            }
        } else if instruction.op.is_unary() {
            // Unary instructions have no third operand.  The canonical
            // wire triple carries zero there; anything else is a second
            // encoding of the same instruction, which the evidence format
            // does not admit.
            if instruction.operand != 0 {
                return Err(format!(
                    "{context}: instruction {index} is a unary operation with a nonzero operand field"
                ));
            }
        } else if instruction.operand >= 16
            || !machine.registers.contains(&(instruction.operand as u8))
        {
            return Err(format!(
                "{context}: instruction {index} uses a register outside the machine contract"
            ));
        }
        if !machine.registers.contains(&instruction.dst) {
            return Err(format!(
                "{context}: instruction {index} uses a register outside the machine contract"
            ));
        }
    }
    Ok(())
}

fn validate_state(
    machine: &MachineContract,
    initial: &[(u8, u64)],
    context: &str,
) -> Result<(), String> {
    if initial.len() != machine.registers.len() {
        return Err(format!(
            "{context}: initial state has {} registers, expected {}",
            initial.len(),
            machine.registers.len()
        ));
    }
    for (expected, (reg, _)) in machine.registers.iter().zip(initial.iter()) {
        if reg != expected {
            return Err(format!(
                "{context}: initial state is not the complete sorted machine register state"
            ));
        }
    }
    Ok(())
}

fn strict_fragment_children(node: &crate::arena::Node) -> Result<Vec<TermId>, String> {
    use crate::arena::Node;
    match node {
        Node::BvLit(_, _) | Node::Var(_, _) => Ok(Vec::new()),
        Node::BvAdd(a, b) | Node::BvSub(a, b) | Node::BvXor(a, b) | Node::BvAnd(a, b) => {
            Ok(vec![*a, *b])
        }
        Node::Load8(_, _) => {
            Err("memory_content_is_outside_the_register_input_fragment".to_string())
        }
        other => Err(format!(
            "specification term is outside the closed register-input bitvector fragment: {other:?}"
        )),
    }
}

/// Validate the closed specification fragment and return its variable
/// names.  Traversal is iterative and DAG-aware: hash-consing intentionally
/// creates maximal sharing, so occurrence recursion could be exponential
/// even on a small wire table.
fn validate_spec_fragment(arena: &Arena, spec: TermId) -> Result<BTreeMap<String, Sort>, String> {
    use crate::arena::Node;
    let mut seen = HashSet::new();
    let mut work = vec![spec];
    let mut variables = BTreeMap::new();
    while let Some(term) = work.pop() {
        if !seen.insert(term) {
            continue;
        }
        let node = arena.node(term);
        if let Node::Var(symbol, sort) = node {
            let name = arena.symbol_text(symbol);
            if variables
                .insert(name.clone(), sort)
                .is_some_and(|old| old != sort)
            {
                return Err(format!(
                    "specification variable '{name}' occurs at incompatible sorts"
                ));
            }
        }
        for child in strict_fragment_children(&node)? {
            work.push(child);
        }
    }
    Ok(variables)
}

fn validate_spec(arena: &Arena, spec: TermId, machine: &MachineContract) -> Result<(), String> {
    if arena.sort(spec) != Sort::Bv64 {
        return Err("specification root is not a width-64 bitvector".into());
    }
    let variables = validate_spec_fragment(arena, spec)?;
    let input_names: HashSet<&str> = machine
        .inputs
        .iter()
        .map(|(_, name)| name.as_str())
        .collect();
    for (name, sort) in variables {
        if sort != Sort::Bv64 {
            return Err(format!(
                "specification variable '{name}' is not a width-64 bitvector"
            ));
        }
        if !input_names.contains(name.as_str()) {
            return Err(format!(
                "specification variable '{name}' has no machine input binding"
            ));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Symbolic and concrete semantics.
// ---------------------------------------------------------------------------

/// Translate the closed Arena specification fragment to the shared circuit
/// representation.  This is deliberately separate from the general recursive
/// bridge: audit input is a hash-consed DAG, so the trusted path must share
/// subterm translation rather than follow every occurrence exponentially.
fn spec_to_bv_strict(
    bv: &mut Bvx,
    arena: &Arena,
    machine: &MachineContract,
    spec: TermId,
) -> Result<Ref, String> {
    use crate::arena::Node;
    let mut memo: HashMap<TermId, Ref> = HashMap::new();
    let mut work = vec![(spec, false)];
    while let Some((term, expanded)) = work.pop() {
        if memo.contains_key(&term) {
            continue;
        }
        let node = arena.node(term);
        let children = strict_fragment_children(&node)?;
        if !expanded {
            work.push((term, true));
            for child in children {
                if !memo.contains_key(&child) {
                    work.push((child, false));
                }
            }
            continue;
        }
        let translated = match node {
            Node::BvLit(sort, value) => {
                let width = sort
                    .bv_width()
                    .ok_or("specification literal has a non-bitvector sort")?;
                if width != machine.width {
                    return Err(format!(
                        "specification literal width {width} differs from machine width {}",
                        machine.width
                    ));
                }
                bv.constant(width, value)
            }
            Node::Var(symbol, sort) => {
                let width = sort
                    .bv_width()
                    .ok_or("specification variable has a non-bitvector sort")?;
                if width != machine.width {
                    return Err(format!(
                        "specification variable width {width} differs from machine width {}",
                        machine.width
                    ));
                }
                bv.var(&arena.symbol_text(symbol), width)
            }
            Node::BvAdd(a, b) => {
                let ar = memo[&a];
                let br = memo[&b];
                bv.add(ar, br)
            }
            Node::BvSub(a, b) => {
                let ar = memo[&a];
                let br = memo[&b];
                bv.sub(ar, br)
            }
            Node::BvXor(a, b) => {
                let ar = memo[&a];
                let br = memo[&b];
                bv.xor(ar, br)
            }
            Node::BvAnd(a, b) => {
                let ar = memo[&a];
                let br = memo[&b];
                bv.and(ar, br)
            }
            other => {
                return Err(format!(
                    "specification term is outside the closed register-input bitvector fragment: {other:?}"
                ));
            }
        };
        memo.insert(term, translated);
    }
    memo.get(&spec)
        .copied()
        .ok_or_else(|| "specification translation did not reach the root".to_string())
}

fn scratch_name(reg: u8) -> String {
    format!("{SCRATCH_PREFIX}{reg}")
}

fn initial_symbolic_state(bv: &mut Bvx, machine: &MachineContract) -> BTreeMap<u8, Ref> {
    let mut state = BTreeMap::new();
    for reg in &machine.registers {
        let input = machine
            .inputs
            .iter()
            .find(|(input_reg, _)| input_reg == reg)
            .map(|(_, name)| name.clone());
        let name = input.unwrap_or_else(|| scratch_name(*reg));
        state.insert(*reg, bv.var(&name, 64));
    }
    state
}

fn symbolic_execute_with_state(
    bv: &mut Bvx,
    machine: &MachineContract,
    program: &[Instruction],
    initial: &BTreeMap<u8, Ref>,
) -> Result<Ref, String> {
    let mut state = initial.clone();
    for (index, instruction) in program.iter().enumerate() {
        let dst = *state
            .get(&instruction.dst)
            .ok_or_else(|| format!("instruction {index}: missing destination state"))?;
        let result = match instruction.op {
            Binop::Mov64
            | Binop::Add64
            | Binop::Sub64
            | Binop::And64
            | Binop::Or64
            | Binop::Xor64 => {
                let src = *state
                    .get(&instruction.src())
                    .ok_or_else(|| format!("instruction {index}: missing source state"))?;
                match instruction.op {
                    Binop::Mov64 => src,
                    Binop::Add64 => bv.add(dst, src),
                    Binop::Sub64 => bv.sub(dst, src),
                    Binop::And64 => bv.and(dst, src),
                    Binop::Or64 => bv.or(dst, src),
                    Binop::Xor64 => bv.xor(dst, src),
                    _ => unreachable!(),
                }
            }
            Binop::MovImm64 => bv.constant(64, instruction.immediate()),
            Binop::AddImm64 => {
                let imm = bv.constant(64, instruction.immediate());
                bv.add(dst, imm)
            }
            Binop::SubImm64 => {
                let imm = bv.constant(64, instruction.immediate());
                bv.sub(dst, imm)
            }
            // The bitwise immediate forms share the register-direct Sail
            // semantics exactly: the group1 encodings sign-extend the
            // immediate operand and then run the same `alu_compute`
            // primitive (model/insn_alu.sail lines 17-21/32-36/42-46),
            // so the result is the primitive bitvector operation applied
            // to the sign-extended immediate value the wire already
            // carries as a u64.
            Binop::AndImm64 => {
                let imm = bv.constant(64, instruction.immediate());
                bv.and(dst, imm)
            }
            Binop::OrImm64 => {
                let imm = bv.constant(64, instruction.immediate());
                bv.or(dst, imm)
            }
            Binop::XorImm64 => {
                let imm = bv.constant(64, instruction.immediate());
                bv.xor(dst, imm)
            }
            // The shift semantics is `a << count` with the count masked
            // modulo 64 in hardware (exec_shl, model/insn_groups.sail
            // lines 276-285: `unsigned(count_raw) % 64` then `a << count`).
            // Validation restricts counts below 64, so the masking is
            // unobservable and the constant count folds at circuit
            // construction time: the blast is pure rewiring.
            Binop::ShlImm64 => {
                let count = bv.constant(64, instruction.immediate());
                bv.shl(dst, count)
            }
            Binop::Inc64 | Binop::Dec64 | Binop::Not64 | Binop::Neg64 => {
                // Sail citations: exec_inc/exec_dec are literally `a + 1`
                // and `a - 1` (model/insn_groups.sail lines 5-18); NOT is
                // `~(x)` and NEG is `zeros() - x` in dispatch_group3
                // (lines 173-178).  Flags differ from the bare operations
                // but are outside this fragment's vocabulary.
                match instruction.op {
                    Binop::Inc64 => {
                        let one = bv.constant(64, 1);
                        bv.add(dst, one)
                    }
                    Binop::Dec64 => {
                        let one = bv.constant(64, 1);
                        bv.sub(dst, one)
                    }
                    Binop::Not64 => bv.not(dst),
                    Binop::Neg64 => {
                        let zero = bv.constant(64, 0);
                        bv.sub(zero, dst)
                    }
                    _ => unreachable!(),
                }
            }
        };
        state.insert(instruction.dst, result);
    }
    state
        .get(&machine.output)
        .copied()
        .ok_or_else(|| "output register missing from symbolic state".to_string())
}

fn build_problem_with_state(
    arena: &Arena,
    spec: TermId,
    machine: &MachineContract,
    program: &[Instruction],
) -> Result<(Bvx, Ref, Ref, BTreeMap<u8, Ref>), String> {
    validate_spec(arena, spec, machine)?;
    let mut bv = Bvx::new();
    let initial = initial_symbolic_state(&mut bv, machine);
    let actual = symbolic_execute_with_state(&mut bv, machine, program, &initial)?;
    let expected = spec_to_bv_strict(&mut bv, arena, machine, spec)?;
    if bv.width(actual) != bv.width(expected) {
        return Err(format!(
            "machine output width {} differs from specification width {}",
            bv.width(actual),
            bv.width(expected)
        ));
    }
    Ok((bv, actual, expected, initial))
}

fn build_problem(
    arena: &Arena,
    spec: TermId,
    machine: &MachineContract,
    program: &[Instruction],
) -> Result<(Bvx, Ref, Ref), String> {
    let (bv, actual, expected, _) = build_problem_with_state(arena, spec, machine, program)?;
    Ok((bv, actual, expected))
}

pub fn prove_program_correctness(
    arena: &Arena,
    spec: TermId,
    machine: &MachineContract,
    program: &[Instruction],
) -> Result<Certificate, String> {
    let (mut bv, actual, expected) = build_problem(arena, spec, machine, program)?;
    refine::prove_identical(&mut bv, actual, expected)
}

pub fn validate_program_correctness(
    arena: &Arena,
    spec: TermId,
    machine: &MachineContract,
    program: &[Instruction],
    certificate: &Certificate,
) -> Result<(), String> {
    let (mut bv, actual, expected) = build_problem(arena, spec, machine, program)?;
    refine::validate_identical_certificate(&mut bv, actual, expected, certificate)
}

pub fn concrete_execute(
    machine: &MachineContract,
    program: &[Instruction],
    initial: &[(u8, u64)],
) -> Result<u64, String> {
    validate_state(machine, initial, "concrete execution")?;
    let mut state: BTreeMap<u8, u64> = initial.iter().copied().collect();
    for instruction in program {
        let dst = state[&instruction.dst];
        let result = match instruction.op {
            Binop::Mov64 => state[&instruction.src()],
            Binop::Add64 => dst.wrapping_add(state[&instruction.src()]),
            Binop::Sub64 => dst.wrapping_sub(state[&instruction.src()]),
            Binop::And64 => dst & state[&instruction.src()],
            Binop::Or64 => dst | state[&instruction.src()],
            Binop::Xor64 => dst ^ state[&instruction.src()],
            Binop::MovImm64 => instruction.immediate(),
            Binop::AddImm64 => dst.wrapping_add(instruction.immediate()),
            Binop::SubImm64 => dst.wrapping_sub(instruction.immediate()),
            Binop::AndImm64 => dst & instruction.immediate(),
            Binop::OrImm64 => dst | instruction.immediate(),
            Binop::XorImm64 => dst ^ instruction.immediate(),
            // wrapping_shl masks the shift count modulo 64 exactly as x86
            // hardware does; validation's below-64 discipline makes the
            // masking unobservable in every audited document.
            Binop::ShlImm64 => dst.wrapping_shl(instruction.immediate() as u32),
            Binop::Inc64 => dst.wrapping_add(1),
            Binop::Dec64 => dst.wrapping_sub(1),
            Binop::Not64 => !dst,
            Binop::Neg64 => 0u64.wrapping_sub(dst),
        };
        state.insert(instruction.dst, result);
    }
    Ok(state[&machine.output])
}

/// One translated specification retained for repeated concrete evaluation.
struct ConcreteSpec {
    bv: Bvx,
    root: Ref,
    inputs: Vec<(u8, String)>,
}

impl ConcreteSpec {
    fn new(arena: &Arena, spec: TermId, machine: &MachineContract) -> Result<Self, String> {
        let mut bv = Bvx::new();
        validate_spec(arena, spec, machine)?;
        let root = spec_to_bv_strict(&mut bv, arena, machine, spec)?;
        Ok(ConcreteSpec {
            bv,
            root,
            inputs: machine.inputs.clone(),
        })
    }

    fn eval_strict(&self, env: &HashMap<String, u64>) -> Result<u64, String> {
        let mut memo: HashMap<Ref, u64> = HashMap::new();
        let mut work = vec![(self.root, false)];
        while let Some((node, expanded)) = work.pop() {
            if memo.contains_key(&node) {
                continue;
            }
            let width = self.bv.width(node);
            if width > 64 {
                return Err(format!("concrete specification width {width} exceeds 64"));
            }
            let current = self.bv.node(node).clone();
            let children = match current {
                BvNode::Const { .. } | BvNode::Var { .. } => Vec::new(),
                BvNode::Add(a, b) | BvNode::Sub(a, b) | BvNode::Xor(a, b) | BvNode::And(a, b) => {
                    vec![a, b]
                }
                ref other => {
                    return Err(format!(
                        "concrete specification node is outside the audited fragment: {other:?}"
                    ));
                }
            };
            if !expanded {
                work.push((node, true));
                for child in children {
                    if !memo.contains_key(&child) {
                        work.push((child, false));
                    }
                }
                continue;
            }
            let raw = match current {
                BvNode::Const { limbs, .. } => limbs[0],
                BvNode::Var { ref name, .. } => env
                    .get(name)
                    .copied()
                    .ok_or_else(|| format!("specification input '{name}' has no concrete value"))?,
                BvNode::Add(a, b) => memo[&a].wrapping_add(memo[&b]),
                BvNode::Sub(a, b) => memo[&a].wrapping_sub(memo[&b]),
                BvNode::Xor(a, b) => memo[&a] ^ memo[&b],
                BvNode::And(a, b) => memo[&a] & memo[&b],
                ref other => {
                    return Err(format!(
                        "concrete specification node is outside the audited fragment: {other:?}"
                    ));
                }
            };
            let mask = if width == 64 {
                u64::MAX
            } else {
                (1u64 << width) - 1
            };
            memo.insert(node, raw & mask);
        }
        memo.get(&self.root)
            .copied()
            .ok_or_else(|| "concrete specification evaluation did not reach the root".to_string())
    }

    /// Concrete evaluation used by acceptance.  Unlike the development
    /// helper `Bvx::eval`, missing inputs are errors rather than implicit
    /// zeroes, and nodes outside the closed document fragment reject.
    fn eval(&self, initial: &[(u8, u64)]) -> Result<u64, String> {
        let values: BTreeMap<u8, u64> = initial.iter().copied().collect();
        let mut env = HashMap::new();
        for (reg, name) in self.inputs.iter() {
            env.insert(name.clone(), values[reg]);
        }
        self.eval_strict(&env)
    }
}

fn concrete_refutation_valid(
    concrete_spec: &ConcreteSpec,
    machine: &MachineContract,
    refutation: &Refutation,
) -> Result<bool, String> {
    validate_state(machine, &refutation.initial, "refutation")?;
    let actual = concrete_execute(machine, &refutation.program, &refutation.initial)?;
    let expected = concrete_spec.eval(&refutation.initial)?;
    Ok(actual != expected)
}

// ---------------------------------------------------------------------------
// Counterexample generation - untrusted search tooling only.
// ---------------------------------------------------------------------------

fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn deterministic_initial_state(machine: &MachineContract, seed: u64) -> Vec<(u8, u64)> {
    let mut stream = seed ^ 0x4f70_5054_5230_3046;
    machine
        .registers
        .iter()
        .map(|reg| (*reg, splitmix64(&mut stream)))
        .collect()
}

fn lit_positive_index(lit: Lit) -> Option<usize> {
    lit.positive_variable().map(|raw| raw as usize)
}

fn model_bits_value(model: &[bool], bits: &[Lit], context: &str) -> Result<u64, String> {
    let mut value = 0u64;
    if bits.len() != 64 {
        return Err(format!("{context}: expected 64 input bits"));
    }
    for (index, lit) in bits.iter().enumerate() {
        let variable = lit_positive_index(*lit)
            .ok_or_else(|| format!("{context}: input bit {index} is not a positive variable"))?;
        let assigned = model
            .get(variable)
            .ok_or_else(|| format!("{context}: model missing variable {variable}"))?;
        if *assigned {
            value |= 1u64 << index;
        }
    }
    Ok(value)
}

/// Find one concrete input on which the program differs from the spec.
/// Returns `Ok(None)` when the disequality is unsatisfiable - meaning the
/// program is correct, so it cannot appear in a lower-cost refutation set.
/// This is generation-side search only; emitted counterexamples are checked
/// by concrete evaluation during audit.
fn find_counterexample(
    arena: &Arena,
    spec: TermId,
    machine: &MachineContract,
    program: &[Instruction],
) -> Result<Option<Vec<(u8, u64)>>, String> {
    let concrete_spec = ConcreteSpec::new(arena, spec, machine)?;
    for seed in 0..24u64 {
        let initial = deterministic_initial_state(machine, seed);
        if concrete_execute(machine, program, &initial)? != concrete_spec.eval(&initial)? {
            return Ok(Some(initial));
        }
    }

    let (mut bv, actual, expected, initial) =
        build_problem_with_state(arena, spec, machine, program)?;
    let mut blaster = Blaster::new();
    let mut input_bits = BTreeMap::new();
    for reg in &machine.registers {
        let bits = blaster.encode(&bv, initial[reg]);
        input_bits.insert(*reg, bits);
    }
    refine::encode_disequality(&mut blaster, &mut bv, actual, expected)?;
    let vars = blaster.cnf.vars;
    let cnf = blaster.cnf.clauses.clone();
    let mut solver = Solver::new(vars, &cnf)?;
    match solver.solve() {
        Verdict::Unsat => Ok(None),
        Verdict::Sat => {
            let model = solver.model();
            check_model(vars, &cnf, &model)?;
            let mut state = Vec::new();
            for reg in &machine.registers {
                let value =
                    model_bits_value(&model, &input_bits[reg], "counterexample extraction")?;
                state.push((*reg, value));
            }
            if concrete_execute(machine, program, &state)? == concrete_spec.eval(&state)? {
                return Err(
                    "SAT-extracted assignment does not refute the program concretely".into(),
                );
            }
            Ok(Some(state))
        }
    }
}

// ---------------------------------------------------------------------------
// Finite implementation-space enumeration.
// ---------------------------------------------------------------------------

fn instruction_alphabet(machine: &MachineContract, search: &SearchSpace) -> Vec<Instruction> {
    let mut out = Vec::new();
    for op in &search.ops {
        for dst in &machine.registers {
            if op.is_immediate_form() {
                for imm in &search.immediates {
                    // Shift forms canonically restrict counts below the
                    // width; larger declared values remain valid ALU
                    // immediates but have no shift-count reading, exactly
                    // matching the validation discipline.
                    if op.is_shift_form() && *imm >= 64 {
                        continue;
                    }
                    out.push(Instruction::imm(*op, *dst, *imm));
                }
            } else if op.is_unary() {
                out.push(Instruction::unary(*op, *dst));
            } else {
                for src in &machine.registers {
                    out.push(Instruction::new(*op, *dst, *src));
                }
            }
        }
    }
    out
}

fn enumerate_length(
    alphabet: &[Instruction],
    len: usize,
    candidate_cost: u64,
    limit: usize,
    out: &mut Vec<Program>,
) {
    if out.len() > limit {
        return;
    }
    if len == 0 {
        if program_cost(&[]).is_ok_and(|cost| cost < candidate_cost) {
            out.push(Vec::new());
        }
        return;
    }
    // Mixed-radix odometer over the instruction alphabet.  This is
    // iterative deliberately: audit input size bounds how many programs it
    // may need to enumerate, and recursion depth must not become an
    // uncontrolled function of a hostile cost parameter.
    let mut indices = vec![0usize; len];
    'programs: loop {
        let program: Program = indices.iter().map(|index| alphabet[*index]).collect();
        if let Ok(cost) = program_cost(&program) {
            if cost < candidate_cost {
                out.push(program);
                if out.len() > limit {
                    return;
                }
            }
        }
        let mut at = len;
        'increment: loop {
            if at == 0 {
                break 'programs;
            }
            at -= 1;
            indices[at] += 1;
            if indices[at] < alphabet.len() {
                break 'increment;
            }
            indices[at] = 0;
        }
    }
}

fn canonical_instruction_cmp(a: &Instruction, b: &Instruction) -> Ordering {
    a.op.id()
        .cmp(&b.op.id())
        .then_with(|| a.dst.cmp(&b.dst))
        .then_with(|| a.operand.cmp(&b.operand))
}

fn canonical_program_cmp(a: &[Instruction], b: &[Instruction]) -> Ordering {
    let ac = program_cost(a).unwrap_or(u64::MAX);
    let bc = program_cost(b).unwrap_or(u64::MAX);
    ac.cmp(&bc)
        .then_with(|| a.len().cmp(&b.len()))
        .then_with(|| {
            a.iter()
                .zip(b.iter())
                .map(|(left, right)| canonical_instruction_cmp(left, right))
                .find(|ordering| *ordering != Ordering::Equal)
                .unwrap_or(Ordering::Equal)
        })
}

/// Enumerate cheaper implementations in canonical order, stopping after
/// `limit + 1` results.  The extra element lets audit distinguish a complete
/// enumeration of exactly input length from an incomplete one without ever
/// doing work unbounded relative to the evidence size.
pub fn enumerate_lower_cost(
    machine: &MachineContract,
    search: &SearchSpace,
    candidate_cost: u64,
    limit: usize,
) -> Result<Vec<Program>, String> {
    validate_machine(machine)?;
    validate_search(search)?;
    if candidate_cost <= RET_COST {
        return Ok(Vec::new());
    }
    let alphabet = instruction_alphabet(machine, search);
    let minimum_instruction_cost = alphabet
        .iter()
        .map(|instruction| encode_instruction(*instruction).map(|bytes| bytes.len() as u64))
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .min()
        .ok_or("empty instruction alphabet")?;
    if minimum_instruction_cost == 0 {
        return Err("instruction costs must be positive".into());
    }
    let instruction_budget = candidate_cost - RET_COST - 1;
    // Completeness with non-uniform instruction costs: every instruction
    // costs at least the alphabet minimum, so a program longer than
    // max_len must cost more than the budget no matter which instructions
    // it uses.  Within each bounded length the odometer enumerates every
    // alphabet sequence and keeps exactly those whose exact total cost is
    // strictly cheaper, so the variable per-instruction costs introduced
    // by imm8/imm32 forms cannot make a cheaper program escape the net.
    let max_len = instruction_budget / minimum_instruction_cost;
    let mut out = Vec::new();
    for len in 0..=max_len {
        let len = usize::try_from(len).map_err(|_| "enumeration length overflows usize")?;
        enumerate_length(&alphabet, len, candidate_cost, limit, &mut out);
        if out.len() > limit {
            break;
        }
    }
    out.sort_by(|a, b| canonical_program_cmp(a, b));
    Ok(out)
}

// ---------------------------------------------------------------------------
// Deterministic CBOR document encoding and strict decoding.
// ---------------------------------------------------------------------------

fn uint(value: u64) -> Value {
    Value::Uint(value)
}

fn key(key: u64, value: Value) -> (Value, Value) {
    (uint(key), value)
}

fn u64_array(values: &[u64]) -> Value {
    Value::Array(values.iter().copied().map(Value::Uint).collect())
}

fn instruction_value(instruction: Instruction) -> Value {
    Value::Array(vec![
        uint(instruction.op.id()),
        uint(instruction.dst as u64),
        uint(instruction.operand),
    ])
}

fn program_value(program: &[Instruction]) -> Value {
    Value::Array(program.iter().map(|i| instruction_value(*i)).collect())
}

fn parse_u64(value: &Value, context: &str) -> Result<u64, String> {
    value
        .as_uint()
        .ok_or_else(|| format!("{context}: expected an unsigned integer"))
}

fn parse_array<'a>(value: &'a Value, context: &str) -> Result<&'a [Value], String> {
    value
        .as_array()
        .ok_or_else(|| format!("{context}: expected an array"))
}

fn parse_map<'a>(value: &'a Value, context: &str) -> Result<&'a [(Value, Value)], String> {
    value
        .as_map()
        .ok_or_else(|| format!("{context}: expected a map"))
}

fn exact_keys(value: &Value, expected: &[u64], context: &str) -> Result<(), String> {
    let map = parse_map(value, context)?;
    if map.len() != expected.len() {
        return Err(format!(
            "{context}: has {} fields, expected {}",
            map.len(),
            expected.len()
        ));
    }
    for (key_value, expected_key) in map.iter().zip(expected.iter()) {
        let key = parse_u64(&key_value.0, &format!("{context}: field key"))?;
        if key != *expected_key {
            return Err(format!(
                "{context}: unexpected or misordered field key {key}, expected {expected_key}"
            ));
        }
    }
    Ok(())
}

fn field<'a>(value: &'a Value, key_number: u64, context: &str) -> Result<&'a Value, String> {
    value
        .get(key_number)
        .ok_or_else(|| format!("{context}: missing field {key_number}"))
}

fn parse_u64_array(value: &Value, context: &str) -> Result<Vec<u64>, String> {
    parse_array(value, context)?
        .iter()
        .map(|item| parse_u64(item, context))
        .collect()
}

fn parse_instruction(value: &Value, context: &str) -> Result<Instruction, String> {
    let items = parse_array(value, context)?;
    if items.len() != 3 {
        return Err(format!("{context}: instruction arity is not 3"));
    }
    let op = Binop::from_id(parse_u64(&items[0], context)?)?;
    let dst = parse_u64(&items[1], context)?;
    let operand = parse_u64(&items[2], context)?;
    let dst =
        u8::try_from(dst).map_err(|_| format!("{context}: destination register overflows"))?;
    Ok(Instruction { op, dst, operand })
}

fn parse_program(value: &Value, context: &str) -> Result<Program, String> {
    parse_array(value, context)?
        .iter()
        .enumerate()
        .map(|(index, item)| parse_instruction(item, &format!("{context}: instruction {index}")))
        .collect()
}

fn machine_value(machine: &MachineContract, input_symbols: &[u64]) -> Value {
    Value::map(vec![
        key(1, uint(machine.width as u64)),
        key(
            2,
            u64_array(
                &machine
                    .registers
                    .iter()
                    .map(|reg| *reg as u64)
                    .collect::<Vec<_>>(),
            ),
        ),
        key(
            3,
            Value::Array(
                machine
                    .inputs
                    .iter()
                    .zip(input_symbols.iter())
                    .map(|((reg, _), symbol)| Value::Array(vec![uint(*reg as u64), uint(*symbol)]))
                    .collect(),
            ),
        ),
        key(4, uint(machine.output as u64)),
    ])
}

fn parse_machine(value: &Value) -> Result<(u32, Vec<u8>, Vec<(u8, u64)>, u8), String> {
    exact_keys(value, &[1, 2, 3, 4], "machine")?;
    let width = parse_u64(field(value, 1, "machine")?, "machine width")?;
    let width = u32::try_from(width).map_err(|_| "machine width overflows u32")?;
    let registers = parse_u64_array(field(value, 2, "machine")?, "machine registers")?
        .into_iter()
        .map(|reg| u8::try_from(reg).map_err(|_| "machine register overflows u8".to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    let inputs_raw = parse_array(field(value, 3, "machine")?, "machine inputs")?;
    let mut inputs = Vec::new();
    for (index, item) in inputs_raw.iter().enumerate() {
        let pair = parse_array(item, "machine input")?;
        if pair.len() != 2 {
            return Err(format!("machine input {index}: pair arity is not 2"));
        }
        let reg = parse_u64(&pair[0], "machine input register")?;
        let reg = u8::try_from(reg).map_err(|_| "machine input register overflows u8")?;
        let symbol = parse_u64(&pair[1], "machine input symbol")?;
        inputs.push((reg, symbol));
    }
    let output = parse_u64(field(value, 4, "machine")?, "machine output")?;
    let output = u8::try_from(output).map_err(|_| "machine output register overflows u8")?;
    Ok((width, registers, inputs, output))
}

fn refutation_value(refutation: &Refutation) -> Value {
    Value::map(vec![
        key(1, program_value(&refutation.program)),
        key(
            2,
            Value::Array(
                refutation
                    .initial
                    .iter()
                    .map(|(reg, value)| Value::Array(vec![uint(*reg as u64), uint(*value)]))
                    .collect(),
            ),
        ),
    ])
}

fn parse_refutation(value: &Value, index: usize) -> Result<Refutation, String> {
    let context = format!("refutation {index}");
    exact_keys(value, &[1, 2], &context)?;
    let program = parse_program(field(value, 1, &context)?, &context)?;
    let initial_raw = parse_array(field(value, 2, &context)?, &context)?;
    let mut initial = Vec::new();
    for (at, item) in initial_raw.iter().enumerate() {
        let pair = parse_array(item, "initial register assignment")?;
        if pair.len() != 2 {
            return Err(format!("{context}: initial assignment {at} arity is not 2"));
        }
        let reg = parse_u64(&pair[0], &context)?;
        let reg = u8::try_from(reg).map_err(|_| format!("{context}: register overflows u8"))?;
        let value = parse_u64(&pair[1], &context)?;
        initial.push((reg, value));
    }
    Ok(Refutation { program, initial })
}

/// Encode the logical document as deterministic CBOR.  Input-binding
/// symbols are interned first in their sorted register order, then the
/// specification DAG is interned; this fixed traversal makes the bytes a
/// function of logical content rather than producer-internal arena ids.
pub fn encode_document(arena: &Arena, evidence: &OptimalityEvidence) -> Result<Vec<u8>, String> {
    validate_machine(&evidence.machine)?;
    validate_search(&evidence.search)?;
    validate_program(
        &evidence.machine,
        &evidence.search,
        &evidence.candidate,
        "candidate",
    )?;
    validate_spec(arena, evidence.spec, &evidence.machine)?;
    let candidate_cost = program_cost(&evidence.candidate)?;
    for (index, refutation) in evidence.refutations.iter().enumerate() {
        validate_program(
            &evidence.machine,
            &evidence.search,
            &refutation.program,
            "refutation",
        )?;
        validate_state(&evidence.machine, &refutation.initial, "refutation")?;
        if program_cost(&refutation.program)? >= candidate_cost {
            return Err(format!(
                "refutation {index}: program is not strictly cheaper than the candidate"
            ));
        }
        if index > 0
            && canonical_program_cmp(
                &evidence.refutations[index - 1].program,
                &refutation.program,
            ) != Ordering::Less
        {
            return Err("refutations are not in strictly canonical program order".into());
        }
    }

    let mut assembler = Assembler::new();
    let input_symbols: Vec<u64> = evidence
        .machine
        .inputs
        .iter()
        .map(|(_, name)| assembler.intern_symbol(name))
        .collect();
    let spec_root = assembler.intern(arena, evidence.spec);
    let candidate_bytes = encode_program(&evidence.candidate)?;
    let correctness_text = evidence.correctness.serialize();
    let document = Value::map(vec![
        key(1, uint(OPTIMALITY_FORMAT_VERSION)),
        key(2, uint(OPTIMALITY_MODEL_VERSION)),
        key(3, assembler.symbols_value()),
        key(4, assembler.terms_value()),
        key(5, machine_value(&evidence.machine, &input_symbols)),
        key(6, uint(spec_root)),
        key(7, program_value(&evidence.candidate)),
        key(8, Value::Bytes(candidate_bytes)),
        key(
            9,
            Value::map(vec![
                key(
                    1,
                    u64_array(
                        &evidence
                            .search
                            .ops
                            .iter()
                            .map(|op| op.id())
                            .collect::<Vec<_>>(),
                    ),
                ),
                key(2, u64_array(&evidence.search.immediates)),
            ]),
        ),
        key(10, uint(COST_X86_64_ENCODED_BYTES_V1)),
        key(11, Value::Text(correctness_text)),
        key(
            12,
            Value::Array(evidence.refutations.iter().map(refutation_value).collect()),
        ),
    ]);
    crate::cbor::encode(&document)
}

fn parse_symbols(value: &Value) -> Result<Vec<String>, String> {
    parse_array(value, "symbols")?
        .iter()
        .enumerate()
        .map(|(index, item)| {
            item.as_text()
                .map(str::to_string)
                .ok_or_else(|| format!("symbol {index}: expected text"))
        })
        .collect()
}

fn parse_nodes(value: &Value) -> Result<Vec<Vec<u64>>, String> {
    parse_array(value, "terms")?
        .iter()
        .enumerate()
        .map(|(index, item)| parse_u64_array(item, &format!("term node {index}")))
        .collect()
}

/// Decode and validate the wire schema, reconstructing the term DAG into a
/// fresh audit-session arena.  The returned `TermId` belongs to the arena
/// stored in the same struct and never leaves it independently.
pub fn decode_document(bytes: &[u8]) -> Result<DecodedOptimality, String> {
    let value = crate::cbor::decode(bytes)?;
    exact_keys(
        &value,
        &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
        "optimality document",
    )?;
    let format = parse_u64(field(&value, 1, "optimality document")?, "format version")?;
    if format != OPTIMALITY_FORMAT_VERSION {
        return Err(format!("unsupported optimality format version {format}"));
    }
    let model = parse_u64(field(&value, 2, "optimality document")?, "model version")?;
    if model != OPTIMALITY_MODEL_VERSION {
        return Err(format!("unsupported optimality machine model {model}"));
    }
    let symbols = parse_symbols(field(&value, 3, "optimality document")?)?;
    let nodes = parse_nodes(field(&value, 4, "optimality document")?)?;
    let (width, registers, input_indices, output) =
        parse_machine(field(&value, 5, "optimality document")?)?;
    let spec_root = parse_u64(field(&value, 6, "optimality document")?, "spec root")?;
    let candidate = parse_program(field(&value, 7, "optimality document")?, "candidate")?;
    let candidate_bytes = field(&value, 8, "optimality document")?
        .as_bytes()
        .ok_or("candidate bytes: expected a byte string")?
        .to_vec();
    let search_value = field(&value, 9, "optimality document")?;
    exact_keys(search_value, &[1, 2], "search space")?;
    let ops = parse_u64_array(field(search_value, 1, "search space")?, "search operations")?
        .into_iter()
        .map(Binop::from_id)
        .collect::<Result<Vec<_>, _>>()?;
    let immediates = parse_u64_array(field(search_value, 2, "search space")?, "search immediates")?;
    let cost_model = parse_u64(field(&value, 10, "optimality document")?, "cost model")?;
    if cost_model != COST_X86_64_ENCODED_BYTES_V1 {
        return Err(format!("unsupported optimality cost model {cost_model}"));
    }
    let correctness_text = field(&value, 11, "optimality document")?
        .as_text()
        .ok_or("correctness certificate: expected text")?;
    let correctness = Certificate::parse(correctness_text)
        .map_err(|e| format!("correctness certificate parse: {e}"))?;
    if correctness.serialize() != correctness_text {
        return Err("correctness certificate is not in canonical serialized form".into());
    }
    let refutations_raw = parse_array(field(&value, 12, "optimality document")?, "refutations")?;
    let mut refutations = Vec::new();
    for (index, item) in refutations_raw.iter().enumerate() {
        refutations.push(parse_refutation(item, index)?);
    }

    let input_symbol_indices: Vec<u64> = input_indices.iter().map(|(_, sym)| *sym).collect();
    let tables = Tables::validate(symbols, nodes, &[spec_root], &input_symbol_indices)?;
    let arena = Arena::new();
    let reconstruction = tables.reconstruct_all(&arena)?;
    let spec = reconstruction.at(spec_root)?;
    let mut inputs = Vec::new();
    for (reg, symbol_index) in input_indices {
        let symbol = tables
            .symbols
            .get(symbol_index as usize)
            .ok_or_else(|| format!("machine input symbol {symbol_index} missing"))?
            .clone();
        inputs.push((reg, symbol));
    }
    let machine = MachineContract {
        width,
        registers,
        inputs,
        output,
    };
    let search = SearchSpace { ops, immediates };
    validate_machine(&machine)?;
    validate_search(&search)?;
    validate_program(&machine, &search, &candidate, "candidate")?;
    validate_spec(&arena, spec, &machine)?;
    for (index, refutation) in refutations.iter().enumerate() {
        validate_program(&machine, &search, &refutation.program, "refutation")?;
        validate_state(&machine, &refutation.initial, "refutation")?;
        if index > 0
            && canonical_program_cmp(&refutations[index - 1].program, &refutation.program)
                != Ordering::Less
        {
            return Err("refutations are not in strictly canonical program order".into());
        }
    }
    Ok(DecodedOptimality {
        arena,
        spec,
        machine,
        candidate,
        candidate_bytes,
        search,
        correctness,
        refutations,
    })
}

/// Full audit of one decoded optimality document.  This function is the
/// trusted boundary: it trusts neither embedded cost claims (there are none)
/// nor solver verdicts nor producer enumeration order, only the recomputed
/// formula, independently checked proof, regenerated finite space, and
/// concrete refutation evaluations.
pub fn audit_document(document: &DecodedOptimality) -> Result<AuditSummary, String> {
    validate_machine(&document.machine)?;
    validate_search(&document.search)?;
    validate_program(
        &document.machine,
        &document.search,
        &document.candidate,
        "candidate",
    )?;
    validate_spec(&document.arena, document.spec, &document.machine)?;
    let encoded = encode_program(&document.candidate)?;
    if encoded != document.candidate_bytes {
        return Err(format!(
            "candidate bytes {} differ from the exact encoding {} of the candidate program",
            document
                .candidate_bytes
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<Vec<_>>()
                .join(""),
            encoded
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<Vec<_>>()
                .join("")
        ));
    }
    let candidate_cost = program_cost(&document.candidate)?;
    validate_program_correctness(
        &document.arena,
        document.spec,
        &document.machine,
        &document.candidate,
        &document.correctness,
    )?;

    let lower = enumerate_lower_cost(
        &document.machine,
        &document.search,
        candidate_cost,
        document.refutations.len(),
    )?;
    if lower.len() > document.refutations.len() {
        return Err(format!(
            "refutation set incomplete: at least {} cheaper implementations exist but only {} refutations were supplied",
            lower.len(),
            document.refutations.len()
        ));
    }
    if lower.len() < document.refutations.len() {
        return Err(format!(
            "refutation set has {} entries but only {} cheaper implementations exist",
            document.refutations.len(),
            lower.len()
        ));
    }
    let evidence_programs: Vec<Program> = document
        .refutations
        .iter()
        .map(|refutation| refutation.program.clone())
        .collect();
    if lower != evidence_programs {
        return Err(
            "refutation programs do not match the regenerated lower-cost implementation set".into(),
        );
    }
    let concrete_spec = ConcreteSpec::new(&document.arena, document.spec, &document.machine)?;
    for (index, refutation) in document.refutations.iter().enumerate() {
        if program_cost(&refutation.program)? >= candidate_cost {
            return Err(format!(
                "refutation {index}: program is not strictly cheaper than the candidate"
            ));
        }
        if !concrete_refutation_valid(&concrete_spec, &document.machine, refutation)? {
            return Err(format!(
                "refutation {index}: concrete state does not distinguish the program from the specification"
            ));
        }
    }
    Ok(AuditSummary {
        candidate_cost,
        lower_cost_programs: lower.len(),
        proof_vars: document.correctness.vars,
        proof_input_clauses: document.correctness.input.len(),
        proof_steps: document.correctness.proof.len(),
    })
}

// ---------------------------------------------------------------------------
// Built-in first PoC kernels.
// ---------------------------------------------------------------------------

fn default_machine() -> MachineContract {
    MachineContract {
        width: 64,
        registers: vec![0, 6, 7],
        inputs: vec![(6, "y".into()), (7, "x".into())],
        output: 0,
    }
}

fn default_search() -> SearchSpace {
    SearchSpace {
        ops: vec![
            Binop::Mov64,
            Binop::Add64,
            Binop::Sub64,
            Binop::AddImm64,
            Binop::SubImm64,
            Binop::MovImm64,
            Binop::And64,
            Binop::Or64,
            Binop::Xor64,
            Binop::Inc64,
            Binop::Dec64,
            Binop::Not64,
            Binop::Neg64,
            Binop::AndImm64,
            Binop::OrImm64,
            Binop::XorImm64,
            Binop::ShlImm64,
        ],
        // A small demonstration set: positive small constants, one negative
        // sign-extended value (u64::MAX is the imm8 sign-extension of -1),
        // and 128, which only the imm32 form can encode.  The exact set is
        // part of every document's declared implementation space.
        immediates: vec![1, 2, 128, u64::MAX],
    }
}

fn builtin_kernel(arena: &Arena, kernel: &str) -> Result<(TermId, Program), String> {
    let x = arena.var("x", Sort::Bv64);
    let y = arena.var("y", Sort::Bv64);
    match kernel {
        "add64" => {
            // Write addition as x - (0 - y) rather than reusing the same
            // BvAdd node as the instruction semantics.  The equality is
            // still modular-addition arithmetic, but it is not a trivial
            // x=x certificate, so the LRAT path is exercised honestly.
            let zero = arena.bv_lit(Sort::Bv64, 0);
            let neg_y = arena.bv_sub(zero, y);
            let spec = arena.bv_sub(x, neg_y);
            Ok((
                spec,
                vec![
                    Instruction::new(Binop::Mov64, 0, 7),
                    Instruction::new(Binop::Add64, 0, 6),
                ],
            ))
        }
        "doubleadd64" => {
            let xx = arena.bv_add(x, x);
            let spec = arena.bv_add(xx, y);
            Ok((
                spec,
                vec![
                    Instruction::new(Binop::Mov64, 0, 7),
                    Instruction::new(Binop::Add64, 0, 7),
                    Instruction::new(Binop::Add64, 0, 6),
                ],
            ))
        }
        "inc64" => {
            // Write x+1 as x-(0-1) for the same reason add64 avoids the
            // direct form: the candidate's inc semantics is literally
            // add(x, 1), so a direct x+1 specification would degenerate to a
            // structural-identity certificate instead of real LRAT work.
            // The candidate is the inc form rather than add-immediate
            // because the unary encoding is one byte shorter - in models
            // before version 4 the imm-add candidate was minimal only
            // because inc was outside the declared alphabet, and the
            // widened alphabet is exactly what makes this certificate a
            // genuine byte-cost optimum rather than an artifact of a
            // missing instruction form.
            let zero = arena.bv_lit(Sort::Bv64, 0);
            let one = arena.bv_lit(Sort::Bv64, 1);
            let neg_one = arena.bv_sub(zero, one);
            let spec = arena.bv_sub(x, neg_one);
            Ok((
                spec,
                vec![
                    Instruction::new(Binop::Mov64, 0, 7),
                    Instruction::unary(Binop::Inc64, 0),
                ],
            ))
        }
        "xor64" => {
            // Write x^y as (x + y) - ((x & y) + (x & y)).  Bit-by-bit
            // x_i + y_i = (x_i ^ y_i) + 2*(x_i & y_i), so summing over the
            // positions gives the exact integer identity
            // x + y = (x ^ y) + 2*(x & y), which therefore also holds
            // modulo 2^64.  This is the same discipline as add64's
            // x-(0-y): the candidate's xor semantics is literally
            // xor(x, y), so a direct xor specification would degenerate to
            // a structural-identity certificate.  The arithmetic form
            // forces real bitvector reasoning through the carries.
            let and_xy = arena.bv_and(x, y);
            let twice_and = arena.bv_add(and_xy, and_xy);
            let sum = arena.bv_add(x, y);
            let spec = arena.bv_sub(sum, twice_and);
            Ok((
                spec,
                vec![
                    Instruction::new(Binop::Mov64, 0, 7),
                    Instruction::new(Binop::Xor64, 0, 6),
                ],
            ))
        }
        "not64" => {
            // Write ~x as (2^64 - 1) - x: bitwise complement and all-ones
            // subtraction are the same function because complementary
            // bits never carry.  The candidate's not semantics is the
            // bitwise complement primitive itself, so the arithmetic form
            // is what makes the LRAT certificate genuine work rather than
            // structural identity.
            let ones = arena.bv_lit(Sort::Bv64, u64::MAX);
            let spec = arena.bv_sub(ones, x);
            Ok((
                spec,
                vec![
                    Instruction::new(Binop::Mov64, 0, 7),
                    Instruction::unary(Binop::Not64, 0),
                ],
            ))
        }
        "inc264" => {
            // x + 2, written as x - (0 - 2) for the same non-degeneracy
            // reason as inc64.  The candidate is the immediate form
            // because it is the genuine byte-cost optimum of this function
            // in the model-4 alphabet: mov+inc+inc costs 10, no
            // two-instruction register-only program can produce the
            // constant 2 at all (a single inc after the mov reaches only
            // x+1), and the imm8 encoding makes mov+add-imm cost 8.  The
            // kernel is what exercises the immediate forms positively
            // after inc64 moved to the unary encoding, and its cheaper
            // set contains every register-direct/unary two-instruction
            // program - the minimality content the pre-v4 inc64 used to
            // carry.
            let zero = arena.bv_lit(Sort::Bv64, 0);
            let two = arena.bv_lit(Sort::Bv64, 2);
            let neg_two = arena.bv_sub(zero, two);
            let spec = arena.bv_sub(x, neg_two);
            Ok((
                spec,
                vec![
                    Instruction::new(Binop::Mov64, 0, 7),
                    Instruction::imm(Binop::AddImm64, 0, 2),
                ],
            ))
        }
        "orimm64" => {
            // x | 1, the bit-setting idiom that is the canonical use of a
            // bitwise immediate form.  The specification is written
            // arithmetically as x + 1 - (x & 1): the exact integer identity
            // a|b = a + b - (a&b) — bitwise, a+b = (a^b) + 2(a&b) and
            // a|b = (a^b) + (a&b), so a|b = a + b - (a&b) — lifted to
            // modular arithmetic, keeping the certificate genuine carry
            // reasoning rather than a structural echo of the candidate's
            // primitive or-semantics.  The candidate is minimal because
            // setting a bit fundamentally requires a constant that no
            // register-direct or unary two-instruction program can
            // produce, while or-immediate encodes in the imm8 form: the
            // same cost class as inc264, but through a bitwise operation
            // whose output cannot be simulated by any cheaper arithmetic
            // sequence since parity alternation defeats every affine
            // composition.
            let one = arena.bv_lit(Sort::Bv64, 1);
            let plus_one = arena.bv_add(x, one);
            let and_one = arena.bv_and(x, one);
            let spec = arena.bv_sub(plus_one, and_one);
            Ok((
                spec,
                vec![
                    Instruction::new(Binop::Mov64, 0, 7),
                    Instruction::imm(Binop::OrImm64, 0, 1),
                ],
            ))
        }
        "shl264" => {
            // x << 2, the strength-reduction kernel.  The specification is
            // the addition chain (x + x) + (x + x) — pure arithmetic, so
            // the certificate must reason through the bit-level
            // correspondence between left-shifting and repeated addition
            // rather than echoing the candidate's rewiring semantics.  The
            // cost landscape has genuine texture here: for x*2 the add
            // form wins (mov+add is 7 against mov+shl's 8, since the count
            // byte makes the shift encoding one byte longer than the
            // register-direct add), while for x*4 the shift wins because
            // the double-addition chain costs 10.  The candidate is the
            // genuine byte-cost optimum of x*4 in this alphabet.
            let xx = arena.bv_add(x, x);
            let spec = arena.bv_add(xx, xx);
            Ok((
                spec,
                vec![
                    Instruction::new(Binop::Mov64, 0, 7),
                    Instruction::imm(Binop::ShlImm64, 0, 2),
                ],
            ))
        }
        other => Err(format!(
            "unknown built-in optimality kernel '{other}' (expected add64, doubleadd64, inc64, xor64, not64, inc264, orimm64, or shl264)"
        )),
    }
}

/// Generate one built-in document and validate it through the real decode
/// and audit path before returning any bytes.  The audit is deliberately not
/// a byte-echo check: the encoded document is decoded into a fresh arena and
/// independently validated exactly as a third-party artifact would be.
pub fn generate_builtin(kernel: &str) -> Result<GeneratedDocument, String> {
    let arena = Arena::new();
    let (spec, candidate) = builtin_kernel(&arena, kernel)?;
    let machine = default_machine();
    let search = default_search();
    validate_program(&machine, &search, &candidate, "candidate")?;
    let correctness = prove_program_correctness(&arena, spec, &machine, &candidate)?;
    let candidate_cost = program_cost(&candidate)?;
    const GENERATION_ENUMERATION_LIMIT: usize = 1_000_000;
    let lower = enumerate_lower_cost(
        &machine,
        &search,
        candidate_cost,
        GENERATION_ENUMERATION_LIMIT,
    )?;
    if lower.len() > GENERATION_ENUMERATION_LIMIT {
        return Err("generation enumeration limit exceeded; widen the implementation space explicitly before proving".into());
    }
    let mut refutations = Vec::new();
    for (index, program) in lower.iter().enumerate() {
        let Some(initial) = find_counterexample(&arena, spec, &machine, program)? else {
            return Err(format!(
                "lower-cost program {index} is correct: the candidate is not minimal in this space"
            ));
        };
        refutations.push(Refutation {
            program: program.clone(),
            initial,
        });
    }
    let evidence = OptimalityEvidence {
        machine,
        spec,
        candidate,
        search,
        correctness,
        refutations,
    };
    let bytes = encode_document(&arena, &evidence)?;
    let decoded = decode_document(&bytes)?;
    let summary = audit_document(&decoded)?;
    Ok(GeneratedDocument {
        arena,
        spec,
        evidence,
        bytes,
        summary,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn add64_document() -> GeneratedDocument {
        generate_builtin("add64").expect("add64 document generates and audits")
    }

    #[test]
    fn independent_decoder_confirms_every_register_form() {
        use iced_x86::{Decoder, DecoderOptions, Mnemonic, OpKind, Register};
        const REGISTERS: [Register; 16] = [
            Register::RAX,
            Register::RCX,
            Register::RDX,
            Register::RBX,
            Register::RSP,
            Register::RBP,
            Register::RSI,
            Register::RDI,
            Register::R8,
            Register::R9,
            Register::R10,
            Register::R11,
            Register::R12,
            Register::R13,
            Register::R14,
            Register::R15,
        ];
        for op in [
            Binop::Mov64,
            Binop::Add64,
            Binop::Sub64,
            Binop::And64,
            Binop::Or64,
            Binop::Xor64,
        ] {
            let mnemonic = match op {
                Binop::Mov64 => Mnemonic::Mov,
                Binop::Add64 => Mnemonic::Add,
                Binop::Sub64 => Mnemonic::Sub,
                Binop::And64 => Mnemonic::And,
                Binop::Or64 => Mnemonic::Or,
                Binop::Xor64 => Mnemonic::Xor,
                other => unreachable!("{other:?} is not a register-register operation"),
            };
            for dst in 0..16usize {
                for src in 0..16usize {
                    let bytes = encode_instruction(Instruction::new(op, dst as u8, src as u8))
                        .expect("encoding");
                    assert_eq!(bytes.len(), 3);
                    let mut decoder = Decoder::new(64, &bytes, DecoderOptions::NONE);
                    let decoded = decoder.decode();
                    assert_eq!(decoded.mnemonic(), mnemonic, "{bytes:02x?}");
                    assert_eq!(decoded.len(), 3, "{bytes:02x?}");
                    assert_eq!(decoded.op0_kind(), OpKind::Register, "{bytes:02x?}");
                    assert_eq!(decoded.op1_kind(), OpKind::Register, "{bytes:02x?}");
                    assert_eq!(decoded.op0_register(), REGISTERS[dst], "{bytes:02x?}");
                    assert_eq!(decoded.op1_register(), REGISTERS[src], "{bytes:02x?}");
                }
            }
        }

        // Immediate forms: the imm8 encoding must decode as an 8-bit
        // immediate sign-extended to 64 bits, the imm32 encodings as a
        // 32-bit immediate sign-extended to 64 bits.  Checking the decoded
        // immediate value against the abstract operand is the endianness
        // and sign-extension cross-check, not just a shape check.
        for (op, mnemonic) in [
            (Binop::AddImm64, Mnemonic::Add),
            (Binop::SubImm64, Mnemonic::Sub),
            (Binop::MovImm64, Mnemonic::Mov),
            (Binop::AndImm64, Mnemonic::And),
            (Binop::OrImm64, Mnemonic::Or),
            (Binop::XorImm64, Mnemonic::Xor),
        ] {
            for dst in 0..16usize {
                for imm in [1u64, 2, 128, u64::MAX] {
                    let bytes =
                        encode_instruction(Instruction::imm(op, dst as u8, imm)).expect("encoding");
                    let mut decoder = Decoder::new(64, &bytes, DecoderOptions::NONE);
                    let decoded = decoder.decode();
                    assert_eq!(decoded.mnemonic(), mnemonic, "{bytes:02x?}");
                    assert_eq!(decoded.len(), bytes.len(), "{bytes:02x?}");
                    assert_eq!(decoded.op0_kind(), OpKind::Register, "{bytes:02x?}");
                    assert_eq!(decoded.op0_register(), REGISTERS[dst], "{bytes:02x?}");
                    let sign_extended = (imm as u32 as i32) as i64 as u64;
                    assert_eq!(
                        decoded.immediate(1),
                        sign_extended,
                        "{bytes:02x?} decodes the wrong immediate"
                    );
                    if op == Binop::MovImm64 {
                        assert_eq!(bytes.len(), 7, "mov-immediate has no imm8 form");
                        continue;
                    }
                    if imm8_signext_representable(imm) {
                        assert_eq!(bytes.len(), 4, "{imm:#x} must use the imm8 form");
                        assert_eq!(decoded.op1_kind(), OpKind::Immediate8to64, "{bytes:02x?}");
                    } else {
                        assert_eq!(bytes.len(), 7, "{imm:#x} must use the imm32 form");
                        assert_eq!(decoded.op1_kind(), OpKind::Immediate32to64, "{bytes:02x?}");
                    }
                }
            }
        }

        // Unary forms: the group opcode and modrm digit must decode back
        // to exactly the unary mnemonic over the single operand register,
        // including the REX.B extension into r8-r15.
        for (op, mnemonic) in [
            (Binop::Inc64, Mnemonic::Inc),
            (Binop::Dec64, Mnemonic::Dec),
            (Binop::Not64, Mnemonic::Not),
            (Binop::Neg64, Mnemonic::Neg),
        ] {
            for dst in 0..16usize {
                let bytes =
                    encode_instruction(Instruction::unary(op, dst as u8)).expect("encoding");
                assert_eq!(bytes.len(), 3);
                let mut decoder = Decoder::new(64, &bytes, DecoderOptions::NONE);
                let decoded = decoder.decode();
                assert_eq!(decoded.mnemonic(), mnemonic, "{bytes:02x?}");
                assert_eq!(decoded.len(), 3, "{bytes:02x?}");
                assert_eq!(decoded.op0_kind(), OpKind::Register, "{bytes:02x?}");
                assert_eq!(decoded.op0_register(), REGISTERS[dst], "{bytes:02x?}");
            }
        }

        // Constant-count shift forms: the C1 group encoding must decode as
        // a shift mnemonic over the operand register with a raw 8-bit count
        // immediate (no sign extension — shift counts are not ALU operands),
        // including the REX.B extension into r8-r15.
        for (op, mnemonic) in [(Binop::ShlImm64, Mnemonic::Shl)] {
            for dst in 0..16usize {
                for count in [1u64, 2, 63] {
                    let bytes = encode_instruction(Instruction::imm(op, dst as u8, count))
                        .expect("encoding");
                    assert_eq!(bytes.len(), 4);
                    let mut decoder = Decoder::new(64, &bytes, DecoderOptions::NONE);
                    let decoded = decoder.decode();
                    assert_eq!(decoded.mnemonic(), mnemonic, "{bytes:02x?}");
                    assert_eq!(decoded.len(), 4, "{bytes:02x?}");
                    assert_eq!(decoded.op0_kind(), OpKind::Register, "{bytes:02x?}");
                    assert_eq!(decoded.op0_register(), REGISTERS[dst], "{bytes:02x?}");
                    assert_eq!(decoded.op1_kind(), OpKind::Immediate8, "{bytes:02x?}");
                    assert_eq!(decoded.immediate(1), count, "{bytes:02x?}");
                }
            }
        }
    }

    #[test]
    fn width64_concrete_results_match_sail_derived_alu_model() {
        use std::collections::HashMap;
        let machine = default_machine();
        let cases = [
            (0u64, 0u64),
            (1, u64::MAX),
            (u64::MAX, 1),
            (0x8000_0000_0000_0000, 1),
            (0x0123_4567_89ab_cdef, 0x0fed_cba9_8765_4321),
        ];
        for op in [
            Binop::Add64,
            Binop::Sub64,
            Binop::And64,
            Binop::Or64,
            Binop::Xor64,
        ] {
            for (dst, src) in cases {
                let program = vec![Instruction::new(op, 0, 6)];
                let initial = vec![(0, dst), (6, src), (7, 0)];
                let concrete = concrete_execute(&machine, &program, &initial).unwrap();
                let mut bv = crate::bv::Bvx::new();
                let a = bv.var("a", 64);
                let b = bv.var("b", 64);
                let out = match op {
                    Binop::Add64 => crate::isa_x86::add(&mut bv, 64, a, b).result,
                    Binop::Sub64 => crate::isa_x86::sub(&mut bv, 64, a, b).result,
                    // The bitwise results are the primitive bitvector
                    // operations themselves in the Sail model: `alu_compute`
                    // (model/insn_alu.sail lines 17-21, 32-36, 42-46) is
                    // literally `a | b`, `a & b`, `a ^ b` with
                    // update_flags_logic, and `exec_alu_rm_reg` (lines
                    // 57-62) routes the destination as the first operand
                    // and the source register as the second.  Only the
                    // flags differ from a bare operation, and flags are
                    // outside this fragment's vocabulary.
                    Binop::And64 => bv.and(a, b),
                    Binop::Or64 => bv.or(a, b),
                    Binop::Xor64 => bv.xor(a, b),
                    other => unreachable!("{other:?} is not a register-register operation"),
                };
                let inputs = HashMap::from([("a".to_string(), dst), ("b".to_string(), src)]);
                assert_eq!(
                    concrete,
                    bv.eval(out, &inputs),
                    "{op:?} with dst={dst:#x}, src={src:#x}"
                );
            }
        }

        // The immediate forms share the Sail-derived ALU semantics exactly:
        // the second operand is the sign-extended immediate rather than a
        // register read, so the same `add`/`sub` models must reproduce the
        // concrete result when b is the immediate constant.  The bitwise
        // immediate forms are again the primitive operations themselves in
        // the same `alu_compute` citations as the register-direct forms.
        for op in [
            Binop::AddImm64,
            Binop::SubImm64,
            Binop::AndImm64,
            Binop::OrImm64,
            Binop::XorImm64,
        ] {
            for (dst, imm) in cases {
                let representable = (imm as u32 as i32) as i64 as u64;
                let program = vec![Instruction::imm(op, 0, representable)];
                let initial = vec![(0, dst), (6, 0), (7, 0)];
                let concrete = concrete_execute(&machine, &program, &initial).unwrap();
                let mut bv = crate::bv::Bvx::new();
                let a = bv.var("a", 64);
                let b = bv.constant(64, representable);
                let out = match op {
                    Binop::AddImm64 => crate::isa_x86::add(&mut bv, 64, a, b).result,
                    Binop::SubImm64 => crate::isa_x86::sub(&mut bv, 64, a, b).result,
                    Binop::AndImm64 => bv.and(a, b),
                    Binop::OrImm64 => bv.or(a, b),
                    Binop::XorImm64 => bv.xor(a, b),
                    other => unreachable!("{other:?} is not an immediate operation"),
                };
                let inputs = HashMap::from([("a".to_string(), dst)]);
                assert_eq!(
                    concrete,
                    bv.eval(out, &inputs),
                    "{op:?} with dst={dst:#x}, imm={representable:#x}"
                );
            }
        }

        // The constant-count shift is `a << count` in the Sail model once
        // the count is masked modulo the width (exec_shl,
        // model/insn_groups.sail lines 276-285).  The below-64 validation
        // discipline makes the masking unobservable, so the primitive
        // bitvector shift reproduces the concrete result exactly.
        for (dst, count) in [
            (0u64, 1u64),
            (1, 2),
            (u64::MAX, 63),
            (0x8000_0000_0000_0000, 2),
        ] {
            let program = vec![Instruction::imm(Binop::ShlImm64, 0, count)];
            let initial = vec![(0, dst), (6, 0), (7, 0)];
            let concrete = concrete_execute(&machine, &program, &initial).unwrap();
            let mut bv = crate::bv::Bvx::new();
            let a = bv.var("a", 64);
            let amount = bv.constant(64, count);
            let out = bv.shl(a, amount);
            let inputs = HashMap::from([("a".to_string(), dst)]);
            assert_eq!(
                concrete,
                bv.eval(out, &inputs),
                "shl with dst={dst:#x}, count={count}"
            );
        }

        // The unary forms are the primitive operations in the Sail model:
        // exec_inc/exec_dec are literally `a + 1`/`a - 1`
        // (model/insn_groups.sail lines 5-18) and NOT/NEG are `~(x)` and
        // `zeros() - x` in dispatch_group3 (lines 173-178).  Their flag
        // behavior differs from the bare operations - inc/dec preserve CF
        // where add/sub write it - but flags are outside this fragment's
        // vocabulary, so only the result value cross-checks here.
        for op in [Binop::Inc64, Binop::Dec64, Binop::Not64, Binop::Neg64] {
            for (dst, _src) in cases {
                let program = vec![Instruction::unary(op, 0)];
                let initial = vec![(0, dst), (6, 0), (7, 0)];
                let concrete = concrete_execute(&machine, &program, &initial).unwrap();
                let mut bv = crate::bv::Bvx::new();
                let a = bv.var("a", 64);
                let out = match op {
                    Binop::Inc64 => {
                        let one = bv.constant(64, 1);
                        bv.add(a, one)
                    }
                    Binop::Dec64 => {
                        let one = bv.constant(64, 1);
                        bv.sub(a, one)
                    }
                    Binop::Not64 => bv.not(a),
                    Binop::Neg64 => {
                        let zero = bv.constant(64, 0);
                        bv.sub(zero, a)
                    }
                    other => unreachable!("{other:?} is not a unary operation"),
                };
                let inputs = HashMap::from([("a".to_string(), dst)]);
                assert_eq!(concrete, bv.eval(out, &inputs), "{op:?} with dst={dst:#x}");
            }
        }
    }

    #[test]
    fn exact_x86_encodings_and_costs() {
        assert_eq!(
            encode_instruction(Instruction::new(Binop::Mov64, 0, 7)).unwrap(),
            vec![0x48, 0x89, 0xf8]
        );
        assert_eq!(
            encode_instruction(Instruction::new(Binop::Add64, 0, 6)).unwrap(),
            vec![0x48, 0x01, 0xf0]
        );
        assert_eq!(
            encode_instruction(Instruction::new(Binop::Sub64, 6, 7)).unwrap(),
            vec![0x48, 0x29, 0xfe]
        );
        // Bitwise register-direct forms share the exact same encoding shape:
        // REX.W, the group opcode (and=0x21, or=0x09, xor=0x31), one mod=11
        // modrm byte with the source in the reg field.
        assert_eq!(
            encode_instruction(Instruction::new(Binop::And64, 0, 6)).unwrap(),
            vec![0x48, 0x21, 0xf0]
        );
        assert_eq!(
            encode_instruction(Instruction::new(Binop::Or64, 0, 6)).unwrap(),
            vec![0x48, 0x09, 0xf0]
        );
        assert_eq!(
            encode_instruction(Instruction::new(Binop::Xor64, 0, 6)).unwrap(),
            vec![0x48, 0x31, 0xf0]
        );
        // Unary FF/F7 group forms: the modrm reg field carries the
        // operation digit (/0 inc, /1 dec in FF; /2 not, /3 neg in F7) and
        // the r/m field the operand register.
        assert_eq!(
            encode_instruction(Instruction::unary(Binop::Inc64, 0)).unwrap(),
            vec![0x48, 0xff, 0xc0]
        );
        assert_eq!(
            encode_instruction(Instruction::unary(Binop::Dec64, 6)).unwrap(),
            vec![0x48, 0xff, 0xce]
        );
        assert_eq!(
            encode_instruction(Instruction::unary(Binop::Not64, 0)).unwrap(),
            vec![0x48, 0xf7, 0xd0]
        );
        assert_eq!(
            encode_instruction(Instruction::unary(Binop::Neg64, 7)).unwrap(),
            vec![0x48, 0xf7, 0xdf]
        );
        // The extended-destination REX.B bit applies to unary operands
        // exactly as it does to register-direct r/m fields.
        assert_eq!(
            encode_instruction(Instruction::unary(Binop::Inc64, 8)).unwrap(),
            vec![0x49, 0xff, 0xc0]
        );
        // Immediate forms: the 83-group imm8 encoding when the value is an
        // exact sign-extended byte, the 81-group (and C7 mov) imm32 encoding
        // otherwise.  modrm /0 is add, /5 is sub; the immediate tail is
        // little-endian.
        assert_eq!(
            encode_instruction(Instruction::imm(Binop::AddImm64, 0, 1)).unwrap(),
            vec![0x48, 0x83, 0xc0, 0x01]
        );
        assert_eq!(
            encode_instruction(Instruction::imm(Binop::SubImm64, 6, 2)).unwrap(),
            vec![0x48, 0x83, 0xee, 0x02]
        );
        assert_eq!(
            encode_instruction(Instruction::imm(Binop::AddImm64, 0, 128)).unwrap(),
            vec![0x48, 0x81, 0xc0, 0x80, 0x00, 0x00, 0x00]
        );
        assert_eq!(
            encode_instruction(Instruction::imm(Binop::AddImm64, 0, u64::MAX)).unwrap(),
            vec![0x48, 0x83, 0xc0, 0xff]
        );
        assert_eq!(
            encode_instruction(Instruction::imm(Binop::MovImm64, 7, u64::MAX)).unwrap(),
            vec![0x48, 0xc7, 0xc7, 0xff, 0xff, 0xff, 0xff]
        );
        // The bitwise immediate forms share the 83/81 group encodings with
        // the group1 reg-field digits 1=or, 4=and, 6=xor (`group1_op`,
        // model/insn_alu.sail lines 90-101) and the same imm8/imm32
        // canonical-length discipline as the arithmetic forms.
        assert_eq!(
            encode_instruction(Instruction::imm(Binop::OrImm64, 0, 1)).unwrap(),
            vec![0x48, 0x83, 0xc8, 0x01]
        );
        assert_eq!(
            encode_instruction(Instruction::imm(Binop::AndImm64, 6, 2)).unwrap(),
            vec![0x48, 0x83, 0xe6, 0x02]
        );
        assert_eq!(
            encode_instruction(Instruction::imm(Binop::XorImm64, 7, u64::MAX)).unwrap(),
            vec![0x48, 0x83, 0xf7, 0xff]
        );
        assert_eq!(
            encode_instruction(Instruction::imm(Binop::AndImm64, 0, 128)).unwrap(),
            vec![0x48, 0x81, 0xe0, 0x80, 0x00, 0x00, 0x00]
        );
        // The constant-count shift form is the C1 group: modrm /4 is shl,
        // the count byte follows raw, and the encoding is exactly four
        // bytes always since no imm32 shift-count encoding exists.
        assert_eq!(
            encode_instruction(Instruction::imm(Binop::ShlImm64, 0, 2)).unwrap(),
            vec![0x48, 0xc1, 0xe0, 0x02]
        );
        assert_eq!(
            encode_instruction(Instruction::imm(Binop::ShlImm64, 6, 1)).unwrap(),
            vec![0x48, 0xc1, 0xe6, 0x01]
        );
        // Counts at or above the width have no canonical encoding: hardware
        // would mask them modulo 64, making them either redundant or a
        // second abstract form of one encoding.
        assert!(encode_instruction(Instruction::imm(Binop::ShlImm64, 0, 64)).is_err());
        // Values not exactly sign-extended in 32 bits have no encoding in
        // this fragment at all.
        assert!(encode_instruction(Instruction::imm(Binop::MovImm64, 0, 0x1_0000_0001)).is_err());
        // High destinations need the REX.B bit exactly as register forms do.
        assert_eq!(
            encode_instruction(Instruction::imm(Binop::AddImm64, 8, 1)).unwrap(),
            vec![0x49, 0x83, 0xc0, 0x01]
        );
        let program = vec![
            Instruction::new(Binop::Mov64, 0, 7),
            Instruction::new(Binop::Add64, 0, 6),
        ];
        assert_eq!(
            encode_program(&program).unwrap(),
            vec![0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3]
        );
        assert_eq!(program_cost(&program).unwrap(), 7);
    }

    #[test]
    fn add64_candidate_matches_spec_concretely() {
        let machine = default_machine();
        let program = vec![
            Instruction::new(Binop::Mov64, 0, 7),
            Instruction::new(Binop::Add64, 0, 6),
        ];
        let initial = vec![(0, u64::MAX), (6, u64::MAX), (7, 1)];
        assert_eq!(concrete_execute(&machine, &program, &initial).unwrap(), 0);
    }

    #[test]
    fn add64_enumeration_is_the_declared_finite_space() {
        let machine = default_machine();
        let search = default_search();
        let lower = enumerate_lower_cost(&machine, &search, 7, 1000).unwrap();
        // The empty program plus every one-instruction program costing at
        // most 5 bytes: 54 register-direct forms (6 operations on 3x3
        // register pairs at 3 bytes), 12 unary forms (4 operations on 3
        // destinations at 3 bytes), and 45 imm8
        // immediate forms (4 bytes: add/sub/and/or/xor on 3 destinations
        // with 1, 2, or -1, plus shl on 3 destinations with the below-64
        // counts 1 and 2; 128 needs the 7-byte imm32 form and
        // mov-immediate is always 7 bytes, so neither can appear below
        // cost 7).
        assert_eq!(lower.len(), 1 + 66 + 51);
        assert!(lower.contains(&Vec::new()));
        assert!(
            lower
                .iter()
                .all(|program| program_cost(program).unwrap() < 7)
        );
    }

    #[test]
    fn immediate_enumeration_includes_only_declared_values() {
        let machine = default_machine();
        let search = default_search();
        let lower = enumerate_lower_cost(&machine, &search, 7, 1000).unwrap();
        let imm_programs: Vec<&Program> = lower
            .iter()
            .filter(|program| {
                program
                    .iter()
                    .any(|instruction| instruction.op.is_immediate_form())
            })
            .collect();
        assert_eq!(imm_programs.len(), 51);
        for program in imm_programs {
            for instruction in program {
                if instruction.op.is_immediate_form() {
                    assert!(search.immediates.contains(&instruction.immediate()));
                }
            }
        }
    }

    #[test]
    fn deeply_shared_specification_traversal_is_dag_linear() {
        let arena = Arena::new();
        let machine = default_machine();
        let x = arena.var("x", Sort::Bv64);
        let mut spec = x;
        for _ in 0..512 {
            spec = arena.bv_add(spec, spec);
        }
        validate_spec(&arena, spec, &machine).expect("deep shared specification is in fragment");
        let concrete = ConcreteSpec::new(&arena, spec, &machine).expect("concrete translation");
        let initial = vec![(0, 0), (6, 0), (7, 3)];
        assert_eq!(concrete.eval(&initial).expect("evaluation"), 0);
    }

    #[test]
    fn generated_add64_document_audits_and_roundtrips() {
        let generated = add64_document();
        assert_eq!(generated.summary.candidate_cost, 7);
        assert_eq!(generated.summary.lower_cost_programs, 118);
        let decoded = decode_document(&generated.bytes).expect("decode");
        let summary = audit_document(&decoded).expect("audit");
        assert_eq!(summary.lower_cost_programs, 118);
        let reencoded = crate::cbor::decode(&generated.bytes).expect("valid cbor");
        assert_eq!(crate::cbor::encode(&reencoded).unwrap(), generated.bytes);
        let logical = OptimalityEvidence {
            machine: decoded.machine.clone(),
            spec: decoded.spec,
            candidate: decoded.candidate.clone(),
            search: decoded.search.clone(),
            correctness: decoded.correctness.clone(),
            refutations: decoded.refutations.clone(),
        };
        assert_eq!(
            encode_document(&decoded.arena, &logical).expect("logical re-encode"),
            generated.bytes,
            "decode/re-encode must not depend on producer-internal arena ids"
        );
    }

    #[test]
    fn xor64_document_generates_and_audits() {
        let generated = generate_builtin("xor64").expect("xor64 document generates and audits");
        assert_eq!(generated.summary.candidate_cost, 7);
        // The cheaper space of a cost-7 candidate in model 6 is exactly the
        // one add64 faces: the empty program plus the one-instruction
        // register-direct, unary, and imm8 immediate forms.
        assert_eq!(generated.summary.lower_cost_programs, 118);
    }

    #[test]
    fn orimm64_document_generates_and_audits() {
        let generated = generate_builtin("orimm64").expect("orimm64 document generates and audits");
        assert_eq!(generated.summary.candidate_cost, 8);
        // The bit-setting candidate shares the cost-8 cheaper space of
        // inc264: the empty program, the one-instruction forms costing at
        // most 6 instruction bytes, and every register-direct/unary
        // two-instruction program (66 squared of them) - none of which can
        // produce the constant bit the specification requires.
        assert_eq!(generated.summary.lower_cost_programs, 4474);
    }

    #[test]
    fn shl264_document_generates_and_audits() {
        let generated = generate_builtin("shl264").expect("shl264 document generates and audits");
        assert_eq!(generated.summary.candidate_cost, 8);
        // The shift kernel shares the cost-8 cheaper space: the addition
        // chain for x*4 costs 10 and no cheaper register/immediate/unary
        // composition produces exactly four copies of the input, which is
        // what makes the count-byte-carrying shift encoding the genuine
        // byte-cost optimum despite its one-byte handicap against add.
        assert_eq!(generated.summary.lower_cost_programs, 4474);
    }

    #[test]
    fn refutations_are_real_counterexamples() {
        let generated = add64_document();
        let machine = &generated.evidence.machine;
        let concrete_spec = ConcreteSpec::new(&generated.arena, generated.spec, machine).unwrap();
        for refutation in &generated.evidence.refutations {
            assert!(
                concrete_refutation_valid(&concrete_spec, machine, refutation)
                    .expect("refutation evaluates")
            );
        }
    }

    #[test]
    fn a_correct_lower_cost_shape_is_detected_by_counterexample_search() {
        let arena = Arena::new();
        let x = arena.var("x", Sort::Bv64);
        let y = arena.var("y", Sort::Bv64);
        let spec = arena.bv_add(x, y);
        let machine = default_machine();
        // A one-instruction program cannot be correct.  The exact solver
        // fallback and the concrete double-check must therefore produce a
        // distinguishing state rather than reporting correctness.
        let wrong = vec![Instruction::new(Binop::Add64, 0, 6)];
        assert!(
            find_counterexample(&arena, spec, &machine, &wrong)
                .expect("search")
                .is_some()
        );
    }

    #[test]
    fn missing_refutation_is_rejected_by_audit() {
        let generated = add64_document();
        let mut decoded = decode_document(&generated.bytes).expect("decode");
        decoded.refutations.remove(0);
        assert!(audit_document(&decoded).is_err());
    }

    #[test]
    fn semantic_spec_variable_closure_is_enforced() {
        let machine = MachineContract {
            width: 64,
            registers: vec![0, 6, 7],
            inputs: vec![(6, "y".into()), (7, "x".into())],
            output: 0,
        };
        let arena = Arena::new();
        let x = arena.var("x", Sort::Bv64);
        let z = arena.var("z", Sort::Bv64);
        let bad = arena.bv_add(x, z);
        assert!(validate_spec(&arena, bad, &machine).is_err());
    }

    #[test]
    fn memory_content_is_outside_the_register_input_fragment() {
        let machine = default_machine();
        let arena = Arena::new();
        let byte = arena.load8("mem", arena.nat_lit(0));
        let widened = arena.zext(Sort::Bv64, byte);
        assert!(validate_spec(&arena, widened, &machine).is_err());
    }
}
