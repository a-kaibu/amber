use crate::{
    common::{Answer, CAP, Role, require},
    machine::{Diagnostic, Program, Status},
    native, up, wasm,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Lemma {
    Requirements,
    InitCases,
    ResetEstablishes,
    StepEntry,
    StepExit,
    StepBackedge,
    StepRank,
}

fn loop_exit_mask(mask: u16) -> bool {
    mask & ((1u16 << 0) | (1u16 << 3) | (1u16 << 4)) != 0
}

fn structural_lemma(role: Role, loop_body: bool, mask: u16) -> Lemma {
    match role {
        Role::UpRequirements => Lemma::Requirements,
        Role::UpInit => Lemma::InitCases,
        Role::UpReset => Lemma::ResetEstablishes,
        Role::UpStep if !loop_body => Lemma::StepEntry,
        Role::UpStep if loop_exit_mask(mask) => Lemma::StepExit,
        Role::UpStep => Lemma::StepBackedge,
        _ => unreachable!("stream role"),
    }
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
enum GoalShape {
    Transition { loop_body: bool, vector: bool },
    Rank,
}

/// Structural identity of one stream proof obligation. The role, lemma and
/// case bits are determined by the stream contract and by static artifact
/// shape before any symbolic execution or proof search starts.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub struct StreamGoal {
    role: Role,
    lemma: Lemma,
    case: u16,
    shape: GoalShape,
}

impl StreamGoal {
    fn transition(role: Role, loop_body: bool, vector: bool, case: u16) -> Self {
        Self {
            role,
            lemma: structural_lemma(role, loop_body, case),
            case,
            shape: GoalShape::Transition { loop_body, vector },
        }
    }

    fn rank() -> Self {
        Self {
            role: Role::UpStep,
            lemma: Lemma::StepRank,
            case: 0,
            shape: GoalShape::Rank,
        }
    }

    fn execution_case(self) -> Option<Case> {
        let GoalShape::Transition { loop_body, vector } = self.shape else {
            return None;
        };
        Some(Case {
            mask: self.case,
            role: self.role,
            loop_body,
            vector,
        })
    }

    pub fn role(&self) -> Role {
        self.role
    }

    pub fn lemma(&self) -> Lemma {
        self.lemma
    }

    pub fn case(&self) -> u16 {
        self.case
    }

    pub fn obligation_id(&self) -> String {
        format!("{}.{:?}.{}", self.role.name(), self.lemma, self.case)
    }

    /// Length of the up_commit contract required by a structural backedge.
    /// This length follows from the case bits; only the call-site offset is a
    /// path fact observed while checking the transition.
    pub fn callee_length(&self) -> Option<usize> {
        let case = self.execution_case()?;
        (self.lemma == Lemma::StepBackedge).then(|| case.span() as usize)
    }
}

/// Static control-flow shape needed to interpret the structural goals. For
/// Wasm `header_pc` is an instruction index; for native code it is a byte
/// offset. It is never represented as an evidence offset directly.
#[derive(Debug, Copy, Clone)]
struct StreamEntry {
    header_pc: Option<usize>,
    entry_offset: usize,
}

/// Complete structural stream-goal inventory for one decoded artifact.
/// Construction scans decoded control flow but does not run a machine path,
/// evaluate a recurrence, or search for a proof.
#[derive(Debug, Clone)]
pub struct StreamGoalEnumeration {
    entries: BTreeMap<Role, StreamEntry>,
    goals: Vec<StreamGoal>,
}

impl StreamGoalEnumeration {
    fn empty() -> Self {
        Self {
            entries: BTreeMap::new(),
            goals: Vec::new(),
        }
    }

    pub fn goals(&self) -> &[StreamGoal] {
        &self.goals
    }
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Var {
    Width,
    Rows,
    Phase,
    Col,
    Total,
    Budget,
    InputLen,
    OutputLen,
    Final,
    Processed,
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Address {
    Workspace,
    Input,
    Output,
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Term {
    Unset,
    N(u64),
    V(Var),
    Raw(Var),
    Plus(Var, i8),
    Ptr(Address, i64, Option<Var>),
    Saved(usize),
    BudgetProduct,
    ProductHigh,
    RowLimit,
    Counts,
    Reply(u8),
    Remaining(Var),
    /// Wrapping byte addition `(input[input_index] + previous[previous_index]) mod 256`.
    /// The two indexes are separate stream variables because the native stream
    /// backedge instantiates them as `processed` and `col`, respectively.
    ByteSum {
        input_index: Var,
        previous_index: Var,
    },
    /// Lane-indexed wrapping byte addition
    /// `(input[input_index + lane] + previous[previous_index + lane]) mod 256`.
    /// SSE2 `paddb` is sixteen independent modulo-256 lanes; this term makes
    /// the lane index explicit instead of treating the vector as one wide integer.
    ByteSumLane {
        input_index: Var,
        previous_index: Var,
        lane: u8,
    },
}
use Address::{Input, Output, Workspace};
use Term::{N, Plus, Ptr, V};
use Var::*;

const WS: Term = Ptr(Workspace, 0, None);
const IN: Term = Ptr(Input, 0, None);
const OUT: Term = Ptr(Output, 0, None);
const ARGUMENTS: [Term; 6] = [WS, IN, V(InputLen), OUT, V(OutputLen), V(Final)];
const COUNT_FACTOR: u64 = 0x10100;
const MAX: u64 = CAP as u64;
const LANES: u64 = native::VECTOR_BYTES;

fn add(left: Term, right: Term, bits: u32) -> Answer<Term> {
    match (left, right) {
        (N(a), N(b)) => Ok(N(if bits == 32 {
            (a as u32).wrapping_add(b as u32).into()
        } else {
            a.wrapping_add(b)
        })),
        (value, N(0)) | (N(0), value) => Ok(value),
        (V(v), N(n @ (1 | LANES)))
            if matches!(v, Col | Processed) || (v == Total && bits == 64) =>
        {
            Ok(Plus(v, n as i8))
        }
        (Ptr(region, off, index), N(n)) => {
            let n = i64::try_from(n).map_err(|_| "pointer displacement")?;
            let off = off.checked_add(n).ok_or("pointer displacement overflow")?;
            Ok(Ptr(region, off, index))
        }
        (Ptr(region, off, None), V(i @ (Col | Processed))) => Ok(Ptr(region, off, Some(i))),
        (Term::Counts, N(n)) | (N(n), Term::Counts) if n < 256 => Ok(Term::Reply(n as u8)),
        _ => Err(format!("unsupported arithmetic {left:?} + {right:?}")),
    }
}

/// Span encoded by the closed vector loop-case bits. Bits 6 through 9 are the
/// four remaining-at-least-16 comparisons; a vector backedge is wide exactly
/// when all four are set. Scalar inventories never set those bits, so this
/// pure case-bit function also yields their uniform span-1 rule.
pub fn backedge_span_case_bits(case: u16) -> u8 {
    if case & (0b1111 << 6) == (0b1111 << 6) {
        LANES as u8
    } else {
        1
    }
}

#[derive(Debug, Copy, Clone)]
struct Case {
    mask: u16,
    role: Role,
    loop_body: bool,
    vector: bool,
}

impl Case {
    fn bit(self, index: usize) -> bool {
        self.mask & (1 << index) != 0
    }

    fn lemma(self) -> Lemma {
        structural_lemma(self.role, self.loop_body, self.mask)
    }

    fn span(self) -> i8 {
        if self.vector {
            backedge_span_case_bits(self.mask) as i8
        } else {
            1
        }
    }

    fn next_column(self) -> Term {
        if self.bit(5) {
            N(0)
        } else {
            Plus(Col, self.span())
        }
    }

    fn below(self, left: Term, right: Term) -> Answer<bool> {
        let bit = match (left, right) {
            (Term::Remaining(InputLen), N(LANES)) => 6,
            (Term::Remaining(OutputLen), N(LANES)) => 7,
            (Term::Remaining(Width), N(LANES)) => 8,
            (Term::Remaining(Budget), N(LANES)) => 9,
            _ => return Err("unexpected SSE2 remaining-length comparison".into()),
        };
        require(
            self.vector && self.loop_body,
            "SSE2 span test outside the vector loop",
        )?;
        Ok(!self.bit(bit))
    }

    fn equal(self, left: Term, right: Term) -> Answer<bool> {
        if left == right && left != Term::Unset {
            return Ok(true);
        }
        if let (N(l), N(r)) = (left, right) {
            return Ok(l == r);
        }
        let pairs = [(left, right), (right, left)];
        for pair in pairs {
            let known = match pair {
                (Term::ProductHigh, N(0)) if self.role == Role::UpInit && !self.bit(0) => {
                    !self.bit(1)
                }
                (V(Phase), N(0)) if !self.loop_body => !self.bit(0),
                (V(Processed), V(InputLen)) if self.loop_body => self.bit(0),
                (V(Total), V(Budget)) if self.loop_body => self.bit(3),
                (V(Processed), V(OutputLen)) if self.loop_body => self.bit(4),
                (V(Final), N(0)) if self.loop_body => !self.bit(1),
                (V(Col), N(0)) if self.loop_body => self.bit(2),
                (Plus(Col, n), V(Width)) if self.loop_body && n == self.span() => self.bit(5),
                _ => continue,
            };
            return Ok(known);
        }
        Err(format!(
            "comparison has no proof rule: {left:?} == {right:?}"
        ))
    }

    fn above(self, left: Term, right: Term) -> Answer<bool> {
        match (left, right) {
            (N(a), N(b)) => Ok(a > b),
            // Over u32, subtracting one sends zero to UINT32_MAX.
            (Plus(Width, -1), N(n)) if self.role == Role::UpInit && n == MAX - 1 => Ok(self.bit(0)),
            // For nonzero w, rows > floor(MAX/w) iff rows*w overflows u64.
            (V(Rows), Term::RowLimit) if self.role == Role::UpInit && !self.bit(0) => {
                Ok(self.bit(1))
            }
            (V(InputLen), N(MAX)) if self.role == Role::UpStep && !self.loop_body => {
                Ok(self.bit(1))
            }
            (V(OutputLen), N(MAX)) if self.role == Role::UpStep && !self.loop_body => {
                Ok(self.bit(2))
            }
            _ => Err(format!(
                "comparison has no proof rule: {left:?} > {right:?}"
            )),
        }
    }
}

/// Branch-control fact for one scalar Wasm instruction. `taken` means control
/// transferred to the decoded branch target; for `if` that is the false edge
/// after the void block, while for `br_if` it is the loop edge selected by a
/// nonzero condition. The instruction identity and target are not duplicated
/// in evidence: validation independently decodes both at the current point in
/// the path.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "branch", deny_unknown_fields)]
pub enum WasmBranchWitness {
    If { taken: bool },
    BrIf { taken: bool },
}

/// Workspace memory fact observed at one scalar Wasm instruction. The admitted
/// stream slice requires the dynamic base address to be the workspace base, so
/// the displacement and width completely identify the workspace slot. The
/// value is a stream-term table reference on the wire and a symbolic term in
/// the checker's expanded form.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "memory", deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub enum WasmMemoryWitness<T> {
    Read {
        displacement: usize,
        size: usize,
        value: T,
    },
    Write {
        displacement: usize,
        size: usize,
        value: T,
    },
}

/// Sparse write to one Wasm local. Entries in a step are unique and sorted by
/// local index. Unchanged locals are implicit: validation reconstructs the
/// complete frame from obligation context and prior machine state.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub struct WasmLocalWriteWitness<T> {
    pub index: usize,
    pub value: T,
}

/// Canonical net operand-stack delta for one instruction. Validation applies
/// `pops` first, then pushes the terms in wire order. A no-op delta is encoded
/// by omitting the optional stack field rather than by an empty delta.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub struct WasmStackWitness<T> {
    pub pops: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub pushes: Vec<T>,
}

/// Sparse certificate for one executed non-composite scalar Wasm instruction.
/// Program counters, byte offsets and successor locations are deliberately
/// absent: evidence validation independently decodes the artifact and replays
/// control flow. What remains is the semantic branch/memory effect plus the
/// net local and operand-stack delta attested for this instruction.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub struct WasmStepWitness<T> {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub branch: Option<WasmBranchWitness>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub memory: Option<WasmMemoryWitness<T>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub local_writes: Vec<WasmLocalWriteWitness<T>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stack: Option<WasmStackWitness<T>>,
}

/// Terminal observation for a scalar Wasm stream path. The artifact location
/// is validator output, not wire input; only the symbolic return value is
/// semantic evidence. A loop-header stop has no additional wire payload.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "terminal", deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub enum WasmTerminalWitness<T> {
    Returned { result: T },
    LoopHeader,
}

/// Canonical final workspace effect. Entries are sorted by `(offset, size)`.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub struct WasmWriteWitness<T> {
    pub offset: usize,
    pub size: usize,
    pub value: T,
}

/// Context-free sparse path certificate for one machine-checked scalar
/// core-Wasm stream transition. Obligation context `(role, lemma, case)` is
/// supplied by validation. The body contains no entry/terminal byte offsets or
/// program counters; validation re-decodes the artifact, re-evaluates every
/// admitted instruction transition, and rejects a certificate unless every
/// branch, memory access, sparse state delta, terminal result and final write
/// agrees with the artifact and stream contract.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub struct WasmTransitionWitness<T> {
    pub steps: Vec<WasmStepWitness<T>>,
    pub terminal: WasmTerminalWitness<T>,
    pub writes: Vec<WasmWriteWitness<T>>,
}

/// Artifact-validated facts obtained by replaying a scalar Wasm transition
/// witness. These are checker outputs, not wire fields: evidence validation
/// compares them with the regenerated obligation and callee-composition
/// locations instead of trusting either the prover or the generation oracle.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub struct ValidatedWasmTransition {
    pub terminal_offset: usize,
    pub callee_offset: Option<usize>,
}

/// Untrusted compressed witness reference carried from the verifier to the
/// external proof generator. The generator may copy or drop it, but audit
/// never treats the request-side hint itself as evidence. The index denotes a
/// canonical first-use-order witness-body table entry in the same request.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WasmTransitionHint {
    pub obligation: String,
    pub witness: usize,
}

/// General-purpose registers tracked by the native stream checker.
/// `rsp` is not a value register here: stack shape is represented separately
/// in entry-`rsp`-relative frame facts. The declaration order is the canonical
/// evidence ordering for register-write lists.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NativeRegister {
    Rax,
    Rbx,
    Rdi,
    Rsi,
    Rdx,
    Rcx,
    R8,
    R9,
    R12,
    R13,
    R14,
    R15,
}

/// One architectural register write performed by a native instruction. A
/// 32-bit write means that the upper 32 bits of the architectural register
/// were zeroed; `value` is the resulting full register value in the stream
/// calculus, not merely the low half of a wider stale value.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub struct NativeRegisterWriteWitness<T> {
    pub register: NativeRegister,
    pub width: u8,
    pub value: T,
}

/// A terminal register fact. Unlike an instruction write this is a value in
/// the full architectural register, so it has no write-width field.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub struct NativeRegisterValueWitness<T> {
    pub register: NativeRegister,
    pub value: T,
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NativeBranchCondition {
    Zero,
    Nonzero,
    Above,
    AboveEqual,
    Below,
    Always,
}

/// Native branch outcome. The branch kind is retained as semantic evidence,
/// while the decoded target ordinal and byte offset are deliberately absent:
/// validation recomputes them from the artifact and the outcome.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeBranchWitness {
    pub condition: NativeBranchCondition,
    pub taken: bool,
}

/// Three-valued ZF/CF fact in the narrow symbolic stream calculus. `Unknown`
/// is explicit rather than a stale or guessed flag value. Branches are never
/// evaluated from these witness fields; validation recomputes the artifact
/// transition and merely requires this certificate to agree with the facts
/// that the calculus can establish.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NativeFlagFact {
    True,
    False,
    Unknown,
}

/// Flag provenance after one native instruction. `compare` and `test` retain
/// exact operand, width, ZF and CF facts for the admitted scalar stream
/// instructions. `invalidated` means the instruction writes flags outside the
/// tracked relations, so no older comparison may be reused by a later branch.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "flags", deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub enum NativeFlagsWitness<T> {
    Compare {
        width: u8,
        left: T,
        right: T,
        zf: NativeFlagFact,
        cf: NativeFlagFact,
    },
    Test {
        width: u8,
        value: T,
        zf: NativeFlagFact,
        cf: NativeFlagFact,
    },
    Invalidated,
}

/// Workspace memory effect of one native instruction. Read-modify-write
/// instructions use `read_write`; all other admitted instructions access at
/// most one workspace slot once. Displacements are the decoded static
/// displacements from the workspace base after the dynamic base has been
/// checked to be exactly that base.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "memory", deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub enum NativeMemoryWitness<T> {
    Read {
        displacement: usize,
        size: usize,
        value: T,
    },
    Write {
        displacement: usize,
        size: usize,
        value: T,
    },
    ReadWrite {
        displacement: usize,
        size: usize,
        read: T,
        write: T,
    },
}

/// One stack-frame transition. Positions are byte positions relative to the
/// entry `rsp`, not to the current `rsp`; this makes the witness independent
/// of later frame-pointer arithmetic and exposes the exact canonical frame.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "frame", deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub enum NativeFrameWitness<T> {
    Adjust {
        sp_before: i32,
        sp_after: i32,
    },
    Push {
        sp_before: i32,
        sp_after: i32,
        position: i32,
        width: usize,
        value: T,
    },
    Pop {
        sp_before: i32,
        sp_after: i32,
        position: i32,
        width: usize,
        value: T,
    },
    Read {
        sp_before: i32,
        sp_after: i32,
        position: i32,
        width: usize,
        value: T,
    },
    Write {
        sp_before: i32,
        sp_after: i32,
        position: i32,
        width: usize,
        value: T,
    },
}

/// Sparse exact certificate for one native instruction transition. Program
/// counters, byte offsets and successor locations are not duplicated on the
/// wire. Post-state is represented only by architectural effects: register
/// writes, flag provenance, workspace memory, stack-frame access and control
/// outcome. The checker reconstructs the complete symbolic state itself.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub struct NativeStepWitness<T> {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub branch: Option<NativeBranchWitness>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub registers: Vec<NativeRegisterWriteWitness<T>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub flags: Option<NativeFlagsWitness<T>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub memory: Option<NativeMemoryWitness<T>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub frame: Option<NativeFrameWitness<T>>,
    /// Exact nested composition evidence present only on the native
    /// up_commit call step. It is checked against the decoded callee artifacts;
    /// it is never a prover-supplied substitute for replaying them.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub callee: Option<NativeCommitCompositionWitness<T>>,
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub struct NativeFrameSlotWitness<T> {
    pub position: i32,
    pub width: usize,
    pub value: T,
}

/// Complete frame shape at a terminal observation. Entries are sorted by
/// entry-`rsp`-relative position. At a correct return this is the empty frame
/// at `sp == 0`; at the up_step loop header it is the canonical 56-byte frame.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub struct NativeFrameShapeWitness<T> {
    pub sp: i32,
    pub slots: Vec<NativeFrameSlotWitness<T>>,
}

/// One byte write in the data memory footprint of the exact scalar or vector
/// `up_commit` composition. `role` identifies which nested callee performed
/// the write; `address` and `value` are stream terms rather than witness-only
/// numeric locations, so the output/input/workspace substitution is explicit.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub struct NativeDataWriteWitness<T> {
    pub role: Role,
    pub address: T,
    pub value: T,
}

/// One direct nested call performed by `up_commit`, in execution order. The
/// call, callee-entry and return byte offsets are validator-recomputed artifact
/// facts and are intentionally absent from the compressed wire form.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeNestedCallWitness {
    pub role: Role,
}

/// Stack facts of the exact scalar or vector `up_commit` execution. `caller_sp` is the
/// up_step frame pointer relative to the up_step entry at the outer call.
/// Private bytes are measured below the `up_commit` entry stack pointer and
/// exclude the return address at that entry. A complete composition always
/// has zero final private bytes; the field is explicit so balance is evidence.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeCommitStackWitness {
    pub caller_sp: i32,
    pub max_private_bytes: u8,
    pub final_private_bytes: u8,
}

/// Narrow machine-checked composition certificate for the exact length-1
/// scalar native or length-1/16 SSE2 vector `up_commit`/`up_span`/`copy` chain. Presence of this value
/// means the independent checker replayed the nested chain and found exactly
/// the ordered writes and nested calls enumerated here, with a balanced
/// private stack and no instruction capable of writing a callee-saved register.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub struct NativeCommitCompositionWitness<T> {
    pub writes: Vec<NativeDataWriteWitness<T>>,
    pub nested_calls: Vec<NativeNestedCallWitness>,
    pub stack: NativeCommitStackWitness,
    pub callee_saved: Vec<NativeRegisterValueWitness<T>>,
}

/// Terminal observation for a native stream path. Artifact locations
/// are validator output. A return includes the checked packed result, the
/// exact empty frame, and every callee-saved register value. A loop-header
/// stop includes the canonical induction registers and frame established by
/// the transition.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "terminal", deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub enum NativeTerminalWitness<T> {
    Returned {
        result: T,
        frame: NativeFrameShapeWitness<T>,
        callee_saved: Vec<NativeRegisterValueWitness<T>>,
    },
    LoopHeader {
        frame: NativeFrameShapeWitness<T>,
        registers: Vec<NativeRegisterValueWitness<T>>,
    },
}

/// Canonical final native workspace effect. Entries are sorted by
/// `(offset, size)`, just as in the scalar Wasm witness format.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub struct NativeWriteWitness<T> {
    pub offset: usize,
    pub size: usize,
    pub value: T,
}

/// Context-free sparse path certificate for one machine-checked scalar or SSE2
/// vector x86-64 native stream transition. Obligation context `(role, lemma, case)` is
/// supplied externally by evidence validation. Validation decodes the artifact
/// independently, reexecutes each admitted instruction, reconstructs symbolic
/// machine/frame/memory state, and rejects any disagreement in control flow,
/// width, flags, memory, stack shape, terminal packing, callee-saved
/// restoration or final workspace effects.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[serde(bound(serialize = "T: Serialize", deserialize = "T: Deserialize<'de>"))]
pub struct NativeTransitionWitness<T> {
    pub steps: Vec<NativeStepWitness<T>>,
    pub terminal: NativeTerminalWitness<T>,
    pub writes: Vec<NativeWriteWitness<T>>,
}

/// Artifact-validated facts obtained by replaying a native transition
/// witness. As with Wasm, these are checker outputs rather than wire fields.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub struct ValidatedNativeTransition {
    pub terminal_offset: usize,
    pub callee_offset: Option<usize>,
}

/// Untrusted native compressed witness reference. Like its Wasm counterpart,
/// this is generation input only and never evidence by itself.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeTransitionHint {
    pub obligation: String,
    pub witness: usize,
}

/// Canonical compressed stream witness body. Wasm and native bodies share one
/// table namespace so a checked transition reference is unambiguous regardless
/// of target and future wire users do not need parallel table indexes.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StreamWitnessBody {
    Wasm(WasmTransitionWitness<usize>),
    Native(NativeTransitionWitness<usize>),
}

/// Canonical tables used by compressed stream evidence. `terms` is the shared
/// first-use-order stream-term table; `witnesses` is the shared first-use-order
/// context-free witness-body table.
#[derive(Debug, Default, Clone, Eq, PartialEq)]
pub struct StreamWitnessTables {
    pub terms: Vec<Term>,
    pub witnesses: Vec<StreamWitnessBody>,
}

/// Untrusted stream-transition hints partitioned by target. The hints are only
/// references into `tables`; copying one into a proof never makes it valid.
#[derive(Debug, Default, Clone, Eq, PartialEq)]
pub struct StreamWitnessHints {
    pub tables: StreamWitnessTables,
    pub wasm: Vec<WasmTransitionHint>,
    pub native: Vec<NativeTransitionHint>,
}

/// Symbolic and compact witness-body forms. The symbolic form is what the
/// small-step checker produces and validates. The compact form is the wire
/// representation; every `usize` denotes `StreamWitnessTables::terms[index]`.
pub type SymbolicWasmTransitionWitness = WasmTransitionWitness<Term>;
pub type CompactWasmTransitionWitness = WasmTransitionWitness<usize>;
pub type SymbolicNativeTransitionWitness = NativeTransitionWitness<Term>;
pub type CompactNativeTransitionWitness = NativeTransitionWitness<usize>;

/// Fallible structural transformation of every stream term payload in a
/// witness object. This is the single walker used for witness generation,
/// wire-table resolution and canonical reference collection, so Wasm, native
/// frame/register/memory/terminal data and the nested native composition
/// witness cannot drift into separate incomplete encodings.
pub trait MapStreamTerms<T> {
    type Mapped<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E>;
}

impl<T, W> MapStreamTerms<T> for Option<W>
where
    W: MapStreamTerms<T>,
{
    type Mapped<U> = Option<W::Mapped<U>>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        self.map(|value| value.try_map_terms(map)).transpose()
    }
}

impl<T, W> MapStreamTerms<T> for Vec<W>
where
    W: MapStreamTerms<T>,
{
    type Mapped<U> = Vec<W::Mapped<U>>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        self.into_iter()
            .map(|value| value.try_map_terms(map))
            .collect()
    }
}

fn map_term_vec<T, U, E>(
    values: Vec<T>,
    map: &mut impl FnMut(T) -> Result<U, E>,
) -> Result<Vec<U>, E> {
    values.into_iter().map(map).collect()
}

impl<T> MapStreamTerms<T> for WasmMemoryWitness<T> {
    type Mapped<U> = WasmMemoryWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(match self {
            Self::Read {
                displacement,
                size,
                value,
            } => WasmMemoryWitness::Read {
                displacement,
                size,
                value: map(value)?,
            },
            Self::Write {
                displacement,
                size,
                value,
            } => WasmMemoryWitness::Write {
                displacement,
                size,
                value: map(value)?,
            },
        })
    }
}

impl<T> MapStreamTerms<T> for WasmLocalWriteWitness<T> {
    type Mapped<U> = WasmLocalWriteWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(WasmLocalWriteWitness {
            index: self.index,
            value: map(self.value)?,
        })
    }
}

impl<T> MapStreamTerms<T> for WasmStackWitness<T> {
    type Mapped<U> = WasmStackWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(WasmStackWitness {
            pops: self.pops,
            pushes: map_term_vec(self.pushes, map)?,
        })
    }
}

impl<T> MapStreamTerms<T> for WasmStepWitness<T> {
    type Mapped<U> = WasmStepWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(WasmStepWitness {
            branch: self.branch,
            memory: self.memory.try_map_terms(map)?,
            local_writes: self.local_writes.try_map_terms(map)?,
            stack: self.stack.try_map_terms(map)?,
        })
    }
}

impl<T> MapStreamTerms<T> for WasmTerminalWitness<T> {
    type Mapped<U> = WasmTerminalWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(match self {
            Self::Returned { result } => WasmTerminalWitness::Returned {
                result: map(result)?,
            },
            Self::LoopHeader => WasmTerminalWitness::LoopHeader,
        })
    }
}

impl<T> MapStreamTerms<T> for WasmWriteWitness<T> {
    type Mapped<U> = WasmWriteWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(WasmWriteWitness {
            offset: self.offset,
            size: self.size,
            value: map(self.value)?,
        })
    }
}

impl<T> MapStreamTerms<T> for WasmTransitionWitness<T> {
    type Mapped<U> = WasmTransitionWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(WasmTransitionWitness {
            steps: self.steps.try_map_terms(map)?,
            terminal: self.terminal.try_map_terms(map)?,
            writes: self.writes.try_map_terms(map)?,
        })
    }
}

impl<T> MapStreamTerms<T> for NativeRegisterWriteWitness<T> {
    type Mapped<U> = NativeRegisterWriteWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(NativeRegisterWriteWitness {
            register: self.register,
            width: self.width,
            value: map(self.value)?,
        })
    }
}

impl<T> MapStreamTerms<T> for NativeRegisterValueWitness<T> {
    type Mapped<U> = NativeRegisterValueWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(NativeRegisterValueWitness {
            register: self.register,
            value: map(self.value)?,
        })
    }
}

impl<T> MapStreamTerms<T> for NativeFlagsWitness<T> {
    type Mapped<U> = NativeFlagsWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(match self {
            Self::Compare {
                width,
                left,
                right,
                zf,
                cf,
            } => NativeFlagsWitness::Compare {
                width,
                left: map(left)?,
                right: map(right)?,
                zf,
                cf,
            },
            Self::Test {
                width,
                value,
                zf,
                cf,
            } => NativeFlagsWitness::Test {
                width,
                value: map(value)?,
                zf,
                cf,
            },
            Self::Invalidated => NativeFlagsWitness::Invalidated,
        })
    }
}

impl<T> MapStreamTerms<T> for NativeMemoryWitness<T> {
    type Mapped<U> = NativeMemoryWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(match self {
            Self::Read {
                displacement,
                size,
                value,
            } => NativeMemoryWitness::Read {
                displacement,
                size,
                value: map(value)?,
            },
            Self::Write {
                displacement,
                size,
                value,
            } => NativeMemoryWitness::Write {
                displacement,
                size,
                value: map(value)?,
            },
            Self::ReadWrite {
                displacement,
                size,
                read,
                write,
            } => NativeMemoryWitness::ReadWrite {
                displacement,
                size,
                read: map(read)?,
                write: map(write)?,
            },
        })
    }
}

impl<T> MapStreamTerms<T> for NativeFrameWitness<T> {
    type Mapped<U> = NativeFrameWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(match self {
            Self::Adjust {
                sp_before,
                sp_after,
            } => NativeFrameWitness::Adjust {
                sp_before,
                sp_after,
            },
            Self::Push {
                sp_before,
                sp_after,
                position,
                width,
                value,
            } => NativeFrameWitness::Push {
                sp_before,
                sp_after,
                position,
                width,
                value: map(value)?,
            },
            Self::Pop {
                sp_before,
                sp_after,
                position,
                width,
                value,
            } => NativeFrameWitness::Pop {
                sp_before,
                sp_after,
                position,
                width,
                value: map(value)?,
            },
            Self::Read {
                sp_before,
                sp_after,
                position,
                width,
                value,
            } => NativeFrameWitness::Read {
                sp_before,
                sp_after,
                position,
                width,
                value: map(value)?,
            },
            Self::Write {
                sp_before,
                sp_after,
                position,
                width,
                value,
            } => NativeFrameWitness::Write {
                sp_before,
                sp_after,
                position,
                width,
                value: map(value)?,
            },
        })
    }
}

impl<T> MapStreamTerms<T> for NativeFrameSlotWitness<T> {
    type Mapped<U> = NativeFrameSlotWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(NativeFrameSlotWitness {
            position: self.position,
            width: self.width,
            value: map(self.value)?,
        })
    }
}

impl<T> MapStreamTerms<T> for NativeFrameShapeWitness<T> {
    type Mapped<U> = NativeFrameShapeWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(NativeFrameShapeWitness {
            sp: self.sp,
            slots: self.slots.try_map_terms(map)?,
        })
    }
}

impl<T> MapStreamTerms<T> for NativeDataWriteWitness<T> {
    type Mapped<U> = NativeDataWriteWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(NativeDataWriteWitness {
            role: self.role,
            address: map(self.address)?,
            value: map(self.value)?,
        })
    }
}

impl<T> MapStreamTerms<T> for NativeCommitCompositionWitness<T> {
    type Mapped<U> = NativeCommitCompositionWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(NativeCommitCompositionWitness {
            writes: self.writes.try_map_terms(map)?,
            nested_calls: self.nested_calls,
            stack: self.stack,
            callee_saved: self.callee_saved.try_map_terms(map)?,
        })
    }
}

impl<T> MapStreamTerms<T> for NativeStepWitness<T> {
    type Mapped<U> = NativeStepWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(NativeStepWitness {
            branch: self.branch,
            registers: self.registers.try_map_terms(map)?,
            flags: self.flags.try_map_terms(map)?,
            memory: self.memory.try_map_terms(map)?,
            frame: self.frame.try_map_terms(map)?,
            callee: self.callee.try_map_terms(map)?,
        })
    }
}

impl<T> MapStreamTerms<T> for NativeTerminalWitness<T> {
    type Mapped<U> = NativeTerminalWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(match self {
            Self::Returned {
                result,
                frame,
                callee_saved,
            } => NativeTerminalWitness::Returned {
                result: map(result)?,
                frame: frame.try_map_terms(map)?,
                callee_saved: callee_saved.try_map_terms(map)?,
            },
            Self::LoopHeader { frame, registers } => NativeTerminalWitness::LoopHeader {
                frame: frame.try_map_terms(map)?,
                registers: registers.try_map_terms(map)?,
            },
        })
    }
}

impl<T> MapStreamTerms<T> for NativeWriteWitness<T> {
    type Mapped<U> = NativeWriteWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(NativeWriteWitness {
            offset: self.offset,
            size: self.size,
            value: map(self.value)?,
        })
    }
}

impl<T> MapStreamTerms<T> for NativeTransitionWitness<T> {
    type Mapped<U> = NativeTransitionWitness<U>;

    fn try_map_terms<U, E>(
        self,
        map: &mut impl FnMut(T) -> Result<U, E>,
    ) -> Result<Self::Mapped<U>, E> {
        Ok(NativeTransitionWitness {
            steps: self.steps.try_map_terms(map)?,
            terminal: self.terminal.try_map_terms(map)?,
            writes: self.writes.try_map_terms(map)?,
        })
    }
}

/// Encode a symbolic Wasm body against a term interner. Traversal order is
/// the canonical field order of the witness type; this order is part of the
/// wire canonicalization because it determines first-use term indexes.
pub fn encode_wasm_witness(
    witness: SymbolicWasmTransitionWitness,
    intern: &mut impl FnMut(Term) -> usize,
) -> CompactWasmTransitionWitness {
    witness
        .try_map_terms(&mut |term| Ok::<usize, std::convert::Infallible>(intern(term)))
        .expect("infallible term interning")
}

/// Encode a symbolic native body, including every nested up_commit composition
/// write/callee-saved value and hence the `ByteSum` terms they carry.
pub fn encode_native_witness(
    witness: SymbolicNativeTransitionWitness,
    intern: &mut impl FnMut(Term) -> usize,
) -> CompactNativeTransitionWitness {
    witness
        .try_map_terms(&mut |term| Ok::<usize, std::convert::Infallible>(intern(term)))
        .expect("infallible term interning")
}

fn term_table_entry(terms: &[Term], index: usize) -> Answer<Term> {
    terms
        .get(index)
        .copied()
        .ok_or_else(|| format!("stream term table reference {index} is outside the table"))
}

/// Resolve a compact Wasm body to the symbolic form checked by the small-step
/// validator. Numeric indexes never participate in semantic equality.
pub fn resolve_wasm_witness(
    witness: &CompactWasmTransitionWitness,
    terms: &[Term],
) -> Answer<SymbolicWasmTransitionWitness> {
    witness
        .clone()
        .try_map_terms(&mut |index| term_table_entry(terms, index))
}

/// Resolve a compact native body, again including the complete nested
/// composition witness rather than only top-level transition fields.
pub fn resolve_native_witness(
    witness: &CompactNativeTransitionWitness,
    terms: &[Term],
) -> Answer<SymbolicNativeTransitionWitness> {
    witness
        .clone()
        .try_map_terms(&mut |index| term_table_entry(terms, index))
}

/// Collect compact term references in the same canonical walker order used by
/// `encode_wasm_witness`.
pub fn wasm_witness_term_references(witness: &CompactWasmTransitionWitness) -> Vec<usize> {
    let mut references = Vec::new();
    let _unused: Result<CompactWasmUnit, String> = witness.clone().try_map_terms(&mut |index| {
        references.push(index);
        Ok(())
    });
    references
}

/// Unit-shaped Wasm body type used only by the reference collector.
type CompactWasmUnit = WasmTransitionWitness<()>;

/// Collect compact term references in the same canonical walker order used by
/// `encode_native_witness`, descending through the nested callee composition.
pub fn native_witness_term_references(witness: &CompactNativeTransitionWitness) -> Vec<usize> {
    let mut references = Vec::new();
    let _unused: Result<CompactNativeUnit, String> = witness.clone().try_map_terms(&mut |index| {
        references.push(index);
        Ok(())
    });
    references
}

/// Unit-shaped native body type used only by the reference collector.
type CompactNativeUnit = NativeTransitionWitness<()>;

impl StreamWitnessBody {
    pub fn term_references(&self) -> Vec<usize> {
        match self {
            Self::Wasm(witness) => wasm_witness_term_references(witness),
            Self::Native(witness) => native_witness_term_references(witness),
        }
    }
}

impl StreamWitnessTables {
    fn intern_term_in(terms: &mut Vec<Term>, term: Term) -> usize {
        if let Some(index) = terms.iter().position(|candidate| *candidate == term) {
            return index;
        }
        let index = terms.len();
        terms.push(term);
        index
    }

    fn intern_encoded_body(&mut self, body: StreamWitnessBody) -> usize {
        if let Some(index) = self
            .witnesses
            .iter()
            .position(|candidate| *candidate == body)
        {
            return index;
        }
        let index = self.witnesses.len();
        self.witnesses.push(body);
        index
    }

    /// Intern a symbolic Wasm body and all terms reached by the canonical
    /// witness walker. Bodies are unique and introduced in first-use order.
    pub fn intern_wasm(&mut self, witness: &SymbolicWasmTransitionWitness) -> usize {
        let terms = &mut self.terms;
        let compact = encode_wasm_witness(witness.clone(), &mut |term| {
            Self::intern_term_in(terms, term)
        });
        self.intern_encoded_body(StreamWitnessBody::Wasm(compact))
    }

    /// Intern a symbolic native body. The walker is deliberately the same one
    /// used for resolution and canonical-table validation, including the
    /// nested up_commit composition and `ByteSum` values.
    pub fn intern_native(&mut self, witness: &SymbolicNativeTransitionWitness) -> usize {
        let terms = &mut self.terms;
        let compact = encode_native_witness(witness.clone(), &mut |term| {
            Self::intern_term_in(terms, term)
        });
        self.intern_encoded_body(StreamWitnessBody::Native(compact))
    }

    /// Re-intern a wire body whose indexes belong to `source_terms`. This is
    /// how the untrusted request-hint namespace is copied into the independent
    /// canonical proof/response namespace without trusting either numeric
    /// index as a semantic object.
    pub fn intern_wire_body(
        &mut self,
        body: &StreamWitnessBody,
        source_terms: &[Term],
    ) -> Answer<usize> {
        Ok(match body {
            StreamWitnessBody::Wasm(witness) => {
                let symbolic = resolve_wasm_witness(witness, source_terms)?;
                self.intern_wasm(&symbolic)
            }
            StreamWitnessBody::Native(witness) => {
                let symbolic = resolve_native_witness(witness, source_terms)?;
                self.intern_native(&symbolic)
            }
        })
    }
}

impl StreamWitnessHints {
    pub fn push_wasm(&mut self, obligation: String, witness: &SymbolicWasmTransitionWitness) {
        let index = self.tables.intern_wasm(witness);
        self.wasm.push(WasmTransitionHint {
            obligation,
            witness: index,
        });
    }

    pub fn push_native(&mut self, obligation: String, witness: &SymbolicNativeTransitionWitness) {
        let index = self.tables.intern_native(witness);
        self.native.push(NativeTransitionHint {
            obligation,
            witness: index,
        });
    }
}

/// Structured arithmetic predicate in the scalar stream rank certificate.
/// The first checker admits exactly one canonical certificate rather than a
/// general expression language; the structure makes the induction invariant
/// and guard side conditions explicit in evidence.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "predicate", deny_unknown_fields)]
pub enum RankPredicate {
    Le {
        lesser: Var,
        greater: Var,
    },
    Lt {
        lesser: Var,
        greater: Var,
    },
    Ne {
        left: Var,
        right: Var,
    },
    Range {
        value: Var,
        min: u64,
        max: u64,
    },
    ModEq {
        value: Var,
        modulus: Var,
        residue: Var,
    },
    Multiple {
        value: Var,
        modulus: Var,
    },
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "update", deny_unknown_fields)]
pub enum RankUpdate {
    AddNoWrap {
        value: Var,
        amount: u8,
    },
    AddModulo {
        value: Var,
        modulus: Var,
        amount: u8,
    },
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RankRecurrence {
    pub processed: RankUpdate,
    pub total: RankUpdate,
    pub column: RankUpdate,
}

/// Explicit target-independent rank certificate: measure, invariant,
/// backedge guards, recurrence, frame, finite capacity and uniform span. The
/// certificate deliberately contains no machine state, program counter,
/// opcode or target identity. Validation requires exactly the canonical
/// certificate for its declared span and then independently checks the finite
/// bounded arithmetic cases.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StreamRankWitness {
    pub capacity: u8,
    pub span: u8,
    pub measure_length: Var,
    pub measure_index: Var,
    pub invariant: Vec<RankPredicate>,
    pub backedge_guard: Vec<RankPredicate>,
    pub recurrence: RankRecurrence,
    pub frame: Vec<Var>,
}

/// Canonical uniform-span arithmetic certificate. Spans 1 and 16 are the only
/// span rules in the stream calculus. Scalar inventories use the span-1 rule;
/// SSE2 inventories pair it with the span-16 rule, each certificate applied
/// only to the uniform backedge span inventory independently recovered from
/// the regenerated obligations.
pub fn stream_rank_certificate(span: u8) -> Answer<StreamRankWitness> {
    use RankPredicate::*;
    use RankUpdate::*;
    use Var::*;
    require(
        matches!(span, 1 | 16),
        "stream rank span is outside the admitted span rules",
    )?;
    Ok(StreamRankWitness {
        capacity: CAP as u8,
        span,
        measure_length: InputLen,
        measure_index: Processed,
        invariant: vec![
            Le {
                lesser: Processed,
                greater: InputLen,
            },
            Le {
                lesser: Processed,
                greater: OutputLen,
            },
            Le {
                lesser: Total,
                greater: Budget,
            },
            Range {
                value: Width,
                min: 1,
                max: CAP as u64,
            },
            Lt {
                lesser: Col,
                greater: Width,
            },
            ModEq {
                value: Total,
                modulus: Width,
                residue: Col,
            },
            Multiple {
                value: Budget,
                modulus: Width,
            },
        ],
        backedge_guard: vec![
            Ne {
                left: Processed,
                right: InputLen,
            },
            Ne {
                left: Total,
                right: Budget,
            },
            Ne {
                left: Processed,
                right: OutputLen,
            },
        ],
        recurrence: RankRecurrence {
            processed: AddNoWrap {
                value: Processed,
                amount: span,
            },
            total: AddNoWrap {
                value: Total,
                amount: span,
            },
            column: AddModulo {
                value: Col,
                modulus: Width,
                amount: span,
            },
        },
        frame: vec![InputLen, OutputLen, Width, Budget],
    })
}

pub fn scalar_stream_rank_certificate() -> StreamRankWitness {
    stream_rank_certificate(1).expect("span 1 is an admitted rank span rule")
}

/// Compatibility name for the original scalar-Wasm use of the same
/// target-independent arithmetic certificate.
pub fn scalar_wasm_rank_certificate() -> StreamRankWitness {
    scalar_stream_rank_certificate()
}

/// Reason a stream transition remains outside the machine-checked evidence
/// slice. The rule encoding intentionally uses the word "assumed" rather than
/// presenting these facts as checked computation.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LegacyTransitionReason {
    TargetOutsideMachineCheckedSlice,
    StepBackedgeOutsideMachineCheckedSlice,
    StepRankOutsideMachineCheckedSlice,
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum TransitionEvidenceKind {
    CheckedWasmScalarTerminal,
    CheckedNativeTransition,
    CheckedStreamRank,
    Assumed(LegacyTransitionReason),
}

/// Witness generated by the target-specific proof-search oracle. It is
/// untrusted until the evidence checker independently replays it.
#[derive(Debug, Clone, Eq, PartialEq)]
pub enum GeneratedStreamWitness {
    Wasm(SymbolicWasmTransitionWitness),
    Native(SymbolicNativeTransitionWitness),
}

#[derive(Debug, Clone, Eq, PartialEq)]
struct Effect {
    writes: BTreeMap<(usize, usize), Term>,
    call: Option<usize>,
}
impl Effect {
    fn empty() -> Self {
        Self {
            writes: BTreeMap::new(),
            call: None,
        }
    }

    fn read(&self, case: Case, base: Term, displacement: usize, size: usize) -> Answer<Term> {
        let slot = layout_slot(base, displacement, size)?;
        if let Some(term) = self.writes.get(&slot) {
            return Ok(*term);
        }
        require(
            !self.writes.keys().any(|prior| overlap(*prior, slot)),
            "read overlaps a differently-sized write",
        )?;
        match (case.role, displacement, size) {
            (Role::UpStep, up::PHASE, 1) => Ok(if case.loop_body { N(0) } else { V(Phase) }),
            (Role::UpStep | Role::UpReset, up::WIDTH, 1) => Ok(V(Width)),
            (Role::UpStep, up::COLUMN, 1) => Ok(V(Col)),
            (Role::UpStep, up::BUDGET, 8) => Ok(V(Budget)),
            (Role::UpStep, up::TOTAL, 8) => Ok(V(Total)),
            _ => Err(format!(
                "workspace read at {displacement} of width {size} is not initialized in this contract"
            )),
        }
    }

    fn write(&mut self, base: Term, displacement: usize, size: usize, term: Term) -> Answer<()> {
        let slot = layout_slot(base, displacement, size)?;
        require(
            !self.writes.keys().any(|prior| overlap(*prior, slot)),
            "unexpected overlapping workspace update",
        )?;
        require(term != Term::Unset, "write depends on an unspecified value")?;
        self.writes.insert(slot, term);
        Ok(())
    }

    fn commit(&mut self, case: Case, pc: usize, args: &[Term]) -> Answer<()> {
        require(
            case.loop_body
                && !case.bit(0)
                && !case.bit(3)
                && !case.bit(4)
                && self.call.is_none()
                && args
                    == [
                        Ptr(Output, 0, Some(Processed)),
                        Ptr(Input, 0, Some(Processed)),
                        Ptr(Workspace, up::PREVIOUS as i64, Some(Col)),
                        N(case.span() as u64),
                    ],
            "up_commit call lacks a proven input, output, budget or previous-row span",
        )?;
        // This shared predicate establishes only the exact scalar call-site
        // arguments and uniqueness of the event. Scalar native evidence goes
        // further: its small-step checker inline-expands the decoded length-1
        // up_commit/up_span/copy chain and independently exposes the two data
        // writes, nested ordering, stack balance and callee-saved closure.
        self.call = Some(pc);
        Ok(())
    }
}

fn overlap(a: (usize, usize), b: (usize, usize)) -> bool {
    a.0 < b.0 + b.1 && b.0 < a.0 + a.1
}

fn layout_slot(base: Term, offset: usize, size: usize) -> Answer<(usize, usize)> {
    require(
        base == WS
            && offset
                .checked_add(size)
                .is_some_and(|end| end <= up::WORKSPACE_SIZE),
        "workspace memory access outside its declared representation",
    )?;
    Ok((offset, size))
}

fn reset_writes(budget: Option<Term>) -> BTreeMap<(usize, usize), Term> {
    let mut writes = BTreeMap::from([((up::WIDTH, 8), V(Width)), ((up::TOTAL, 8), N(0))]);
    writes.extend(
        (up::PREVIOUS..up::WORKSPACE_SIZE)
            .step_by(8)
            .map(|at| ((at, 8), N(0))),
    );
    if let Some(budget) = budget {
        writes.insert((up::BUDGET, 8), budget);
    }
    writes
}

fn status(status: up::Status) -> u8 {
    status as u8
}

fn error(err: up::Error) -> u8 {
    (err as u8) << 4 | status(up::Status::Error)
}

// Independent specification of the terminal observations and the recurrence.
// No source declarations or reference execution are read by the verifier.
fn fixed_result(case: Case) -> Option<(Term, BTreeMap<(usize, usize), Term>)> {
    use up::{Error::*, Phase::Failed, Status::*};
    let mut effect = BTreeMap::new();
    let reply = if case.loop_body {
        if !loop_exit_mask(case.mask) {
            return None;
        }
        let (code, phase) = if case.bit(0) {
            if !case.bit(1) {
                (status(NeedInput), None)
            } else if case.bit(2) {
                (status(Done), Some(up::Phase::Done))
            } else {
                (error(TruncatedRow), Some(Failed))
            }
        } else if case.bit(3) {
            (error(LimitReached), Some(Failed))
        } else if case.bit(4) {
            (status(NeedOutput), None)
        } else {
            // The structural guard above has already classified this as a
            // backedge. Keep the fallback fail-closed rather than panicking if
            // the bit coding is ever edited inconsistently.
            return None;
        };
        if let Some(phase) = phase {
            effect.insert((up::PHASE, 1), N(phase as u64));
        }
        Term::Reply(code)
    } else {
        N(u64::from(match case.role {
            Role::UpRequirements => {
                return Some((
                    N((up::WORKSPACE_ALIGNMENT as u64) << 16 | up::WORKSPACE_SIZE as u64),
                    effect,
                ));
            }
            Role::UpInit if case.bit(0) || case.bit(1) => error(InvalidArgument),
            Role::UpInit => {
                effect = reset_writes(Some(Term::BudgetProduct));
                status(Ok)
            }
            Role::UpReset => {
                effect = reset_writes(None);
                status(Ok)
            }
            Role::UpStep if case.bit(0) => error(InvalidState),
            Role::UpStep if case.bit(1) || case.bit(2) => {
                effect.insert((up::PHASE, 1), N(Failed as u64));
                error(InvalidArgument)
            }
            Role::UpStep => return None,
            _ => unreachable!("stream role"),
        }))
    };
    Some((reply, effect))
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
enum Stop {
    Returned(Term),
    Header,
}

struct Path {
    stop: Stop,
    effect: Effect,
    at: usize,
    witness: Option<GeneratedStreamWitness>,
}

struct Fault {
    at: usize,
    reason: String,
    exhausted: bool,
}

/// Conservative byte-width side condition for scalar stream byte-store in the
/// stream calculus. A real store truncates modulo 256. Rather than silently
/// preserving a wide symbolic value, this slice admits only stores whose value
/// is already byte-width under the stream representation or the case-local
/// init precondition. Wider byte stores remain outside the machine-checked
/// fragment and fail closed instead of being modeled incorrectly.
fn byte_store_admitted(case: Case, term: Term) -> bool {
    match term {
        N(value) => value <= u8::MAX as u64,
        // Phase and column are byte fields of the opaque stream representation.
        V(Phase | Col) => true,
        // In step/reset, width is also the byte field established in the
        // workspace. In init it is the u64 width argument, which is byte-width
        // only in cases where the invalid-width guard is not taken.
        V(Width) => match case.role {
            Role::UpInit => !case.bit(0),
            Role::UpStep | Role::UpReset => true,
            _ => false,
        },
        // The loop recurrence increments a valid column within a width of at
        // most 64. The temporary pre-wrap value can be width itself, hence at
        // most 64, so it is byte-width even though the general `Plus` form is
        // not a modular bitvector type.
        Plus(Col, n) if case.role == Role::UpStep && n == case.span() => true,
        _ => false,
    }
}

fn wasm_local_count(role: Role) -> usize {
    match role {
        Role::UpRequirements => 0,
        Role::UpReset => 1,
        Role::UpInit => 3,
        Role::UpStep => 11,
        _ => unreachable!("stream role"),
    }
}

fn canonical_wasm_writes(effect: &Effect) -> Vec<WasmWriteWitness<Term>> {
    effect
        .writes
        .iter()
        .map(|(&(offset, size), &value)| WasmWriteWitness {
            offset,
            size,
            value,
        })
        .collect()
}

fn wasm_local_writes(before: &[Term], after: &[Term]) -> Vec<WasmLocalWriteWitness<Term>> {
    debug_assert_eq!(before.len(), after.len());
    before
        .iter()
        .zip(after)
        .enumerate()
        .filter_map(|(index, (&before, &value))| {
            (before != value).then_some(WasmLocalWriteWitness { index, value })
        })
        .collect()
}

fn wasm_stack_delta(before: &[Term], after: &[Term]) -> Option<WasmStackWitness<Term>> {
    let common = before
        .iter()
        .zip(after)
        .take_while(|(before, after)| before == after)
        .count();
    let pops = before.len() - common;
    let pushes = after[common..].to_vec();
    (pops != 0 || !pushes.is_empty()).then_some(WasmStackWitness { pops, pushes })
}

fn sparse_wasm_step(
    before_locals: &[Term],
    before_stack: &[Term],
    after_locals: &[Term],
    after_stack: &[Term],
    branch: Option<WasmBranchWitness>,
    memory: Option<WasmMemoryWitness<Term>>,
) -> WasmStepWitness<Term> {
    WasmStepWitness {
        branch,
        memory,
        local_writes: wasm_local_writes(before_locals, after_locals),
        stack: wasm_stack_delta(before_stack, after_stack),
    }
}

fn finish_wasm_witness(
    steps: Vec<WasmStepWitness<Term>>,
    terminal: WasmTerminalWitness<Term>,
    effect: &Effect,
) -> SymbolicWasmTransitionWitness {
    WasmTransitionWitness {
        steps,
        terminal,
        writes: canonical_wasm_writes(effect),
    }
}

fn run_wasm(
    body: &wasm::Code,
    header: Option<usize>,
    case: Case,
    fuel: usize,
    collect_witness: bool,
) -> Result<Path, Fault> {
    use wasm::Op::*;
    let mut locals = [Term::Unset; 11];
    match case.role {
        Role::UpInit => locals[..3].copy_from_slice(&[WS, V(Width), V(Rows)]),
        Role::UpReset => locals[0] = WS,
        Role::UpStep => {
            locals[..6].copy_from_slice(&ARGUMENTS);
            locals[6..].fill(N(0));
            if case.loop_body {
                locals[6..].copy_from_slice(&[V(Processed), V(Width), V(Col), V(Budget), V(Total)]);
            }
        }
        _ => {}
    }
    let entry = if case.loop_body { header.unwrap() } else { 0 };
    let mut pc = entry;
    let mut stack = Vec::new();
    let mut effect = Effect::empty();
    let mut at = body[entry].offset;
    let local_count = wasm_local_count(case.role);
    let mut witness_steps = collect_witness.then(Vec::new);
    for tick in 0..fuel {
        let mut branch_witness = None;
        let mut memory_witness = None;
        let mut header_stop = false;
        let before_locals = locals[..local_count].to_vec();
        let before_stack = stack.clone();
        let step = (|| -> Answer<_> {
            let instr = body.get(pc).ok_or("Wasm program counter outside entry")?;
            at = instr.offset;
            if Some(pc) == header && (!case.loop_body || tick > 0) {
                let wanted = if case.loop_body {
                    [
                        Plus(Processed, case.span()),
                        V(Width),
                        case.next_column(),
                        V(Budget),
                        Plus(Total, case.span()),
                    ]
                } else {
                    [N(0), V(Width), V(Col), V(Budget), V(Total)]
                };
                require(
                    locals[..6] == ARGUMENTS && locals[6..] == wanted && stack.is_empty(),
                    "loop header locals do not establish the inductive machine state",
                )?;
                header_stop = true;
                return Ok(Some(Stop::Header));
            }
            let pop =
                |stack: &mut Vec<Term>| stack.pop().ok_or_else(|| "missing operand".to_string());
            let mut next = pc + 1;
            match instr.op {
                Get(i) => stack.push(locals[i]),
                Set(i) => locals[i] = pop(&mut stack)?,
                Tee(i) => locals[i] = *stack.last().ok_or("missing tee operand")?,
                I32Const(n) => stack.push(N(u64::from(n))),
                Const64(n) => stack.push(N(n)),
                I32Add
                | I64Add
                | I32Sub
                | I64Sub
                | StreamNumber(0x46 | 0x4b | 0x6c | 0x72 | 0x51 | 0x56 | 0x7e | 0x80) => {
                    let r = pop(&mut stack)?;
                    let l = pop(&mut stack)?;
                    let value = match instr.op {
                        I32Add => add(l, r, 32)?,
                        I64Add => add(l, r, 64)?,
                        I32Sub if l == V(Width) && r == N(1) => Plus(Width, -1),
                        StreamNumber(0x46 | 0x51) => N(case.equal(l, r)?.into()),
                        StreamNumber(0x4b | 0x56) => N(case.above(l, r)?.into()),
                        StreamNumber(0x72) => match (l, r) {
                            (N(l), N(r)) => N(l | r),
                            _ => return Err("unexpected bitwise OR".into()),
                        },
                        StreamNumber(0x6c) if l == V(Processed) && r == N(COUNT_FACTOR) => {
                            Term::Counts
                        }
                        StreamNumber(0x7e) if l == V(Rows) && r == V(Width) => Term::BudgetProduct,
                        StreamNumber(0x80)
                            if l == N(u64::MAX)
                                && r == V(Width)
                                && case.role == Role::UpInit
                                && !case.bit(0) =>
                        {
                            Term::RowLimit
                        }
                        _ => return Err("arithmetic outside the stream proof rules".into()),
                    };
                    stack.push(value);
                }
                I32Eqz => {
                    let term = pop(&mut stack)?;
                    stack.push(N(case.equal(term, N(0))?.into()));
                }
                StreamNumber(0xad) => {
                    let term = pop(&mut stack)?;
                    require(
                        term == V(Width),
                        "unsigned extension outside the stream proof rules",
                    )?;
                    stack.push(term);
                }
                Load8(off) => {
                    let address = pop(&mut stack)?;
                    let value = effect.read(case, address, off as usize, 1)?;
                    memory_witness = Some(WasmMemoryWitness::Read {
                        displacement: off as usize,
                        size: 1,
                        value,
                    });
                    stack.push(value);
                }
                Store8(off) => {
                    let term = pop(&mut stack)?;
                    require(
                        byte_store_admitted(case, term),
                        "byte store outside the admitted byte-width stream values",
                    )?;
                    effect.write(pop(&mut stack)?, off as usize, 1, term)?;
                    memory_witness = Some(WasmMemoryWitness::Write {
                        displacement: off as usize,
                        size: 1,
                        value: term,
                    });
                }
                WordMemory {
                    offset,
                    store: false,
                } => {
                    let address = pop(&mut stack)?;
                    let value = effect.read(case, address, offset as usize, 8)?;
                    memory_witness = Some(WasmMemoryWitness::Read {
                        displacement: offset as usize,
                        size: 8,
                        value,
                    });
                    stack.push(value);
                }
                WordMemory {
                    offset,
                    store: true,
                } => {
                    let term = pop(&mut stack)?;
                    effect.write(pop(&mut stack)?, offset as usize, 8, term)?;
                    memory_witness = Some(WasmMemoryWitness::Write {
                        displacement: offset as usize,
                        size: 8,
                        value: term,
                    });
                }
                If(to) => {
                    let taken = case.equal(pop(&mut stack)?, N(0))?;
                    branch_witness = Some(WasmBranchWitness::If { taken });
                    if taken {
                        next = to;
                    }
                }
                BrIf(to) if Some(to) == header => {
                    let taken = !case.equal(pop(&mut stack)?, N(0))?;
                    branch_witness = Some(WasmBranchWitness::BrIf { taken });
                    if taken {
                        next = to;
                    }
                }
                Call(Role::UpCommit) => {
                    require(
                        stack.len() == 4,
                        "expected an isolated up_commit operand stack",
                    )?;
                    effect.commit(case, at, &stack)?;
                    stack.clear();
                }
                Return => {
                    require(stack.len() == 1, "unexpected return operands")?;
                    return Ok(Some(Stop::Returned(pop(&mut stack)?)));
                }
                Nop | End | Loop => {}
                _ => {
                    return Err(
                        "unsupported control or instruction in the stream proof model".into(),
                    );
                }
            }
            pc = next;
            Ok(None)
        })()
        .map_err(|reason| Fault {
            at,
            reason,
            exhausted: false,
        })?;
        if let Some(steps) = witness_steps.as_mut()
            && !header_stop
        {
            steps.push(sparse_wasm_step(
                &before_locals,
                &before_stack,
                &locals[..local_count],
                &stack,
                branch_witness,
                memory_witness,
            ));
        }
        if let Some(stop) = step {
            let witness = collect_witness.then(|| {
                let terminal = match stop {
                    Stop::Returned(result) => WasmTerminalWitness::Returned { result },
                    Stop::Header => WasmTerminalWitness::LoopHeader,
                };
                GeneratedStreamWitness::Wasm(finish_wasm_witness(
                    witness_steps.take().unwrap_or_default(),
                    terminal,
                    &effect,
                ))
            });
            return Ok(Path {
                stop,
                effect,
                at,
                witness,
            });
        }
    }
    Err(Fault {
        at,
        reason: "live proof path reached fuel limit".into(),
        exhausted: true,
    })
}

struct WasmValidationState {
    locals: Vec<Term>,
    stack: Vec<Term>,
    effect: Effect,
    pc: usize,
}

fn initial_wasm_validation_state(case: Case, entry: usize) -> WasmValidationState {
    let mut locals = vec![Term::Unset; wasm_local_count(case.role)];
    match case.role {
        Role::UpInit => locals[..3].copy_from_slice(&[WS, V(Width), V(Rows)]),
        Role::UpReset => locals[0] = WS,
        Role::UpStep => {
            locals[..6].copy_from_slice(&ARGUMENTS);
            locals[6..].fill(N(0));
            if case.loop_body {
                locals[6..].copy_from_slice(&[V(Processed), V(Width), V(Col), V(Budget), V(Total)]);
            }
        }
        _ => {}
    }
    WasmValidationState {
        locals,
        stack: Vec::new(),
        effect: Effect::empty(),
        pc: entry,
    }
}

fn validate_wasm_header_state(case: Case, state: &WasmValidationState) -> Answer<()> {
    require(
        case.role == Role::UpStep && state.locals.len() == 11,
        "loop header state is outside the up_step local frame",
    )?;
    let wanted = if case.loop_body {
        [
            Plus(Processed, case.span()),
            V(Width),
            case.next_column(),
            V(Budget),
            Plus(Total, case.span()),
        ]
    } else {
        [N(0), V(Width), V(Col), V(Budget), V(Total)]
    };
    require(
        state.locals[..6] == ARGUMENTS && state.locals[6..] == wanted && state.stack.is_empty(),
        "loop header locals do not establish the inductive machine state",
    )
}

struct WasmInstructionOutcome {
    next_pc: Option<usize>,
    branch: Option<WasmBranchWitness>,
    memory: Option<WasmMemoryWitness<Term>>,
    returned: Option<Term>,
}

/// Execute one admitted scalar Wasm stream instruction for witness checking.
/// This is deliberately separate from `run_wasm`: the generation oracle may
/// propose a trace, but this small-step checker validates the trace against
/// the independently decoded instruction and the symbolic machine state.
fn check_wasm_instruction(
    instruction: &wasm::Instruction,
    state: &mut WasmValidationState,
    case: Case,
    header: Option<usize>,
) -> Answer<WasmInstructionOutcome> {
    use wasm::Op::*;
    let pop = |stack: &mut Vec<Term>| stack.pop().ok_or_else(|| "missing operand".to_string());
    let pc = state.pc;
    let mut next = pc + 1;
    let mut branch = None;
    let mut memory = None;
    let mut returned = None;
    match instruction.op {
        Get(i) => {
            let value = *state
                .locals
                .get(i)
                .ok_or("local index outside the validated frame")?;
            state.stack.push(value);
        }
        Set(i) => {
            let value = pop(&mut state.stack)?;
            *state
                .locals
                .get_mut(i)
                .ok_or("local index outside the validated frame")? = value;
        }
        Tee(i) => {
            let value = *state.stack.last().ok_or("missing tee operand")?;
            *state
                .locals
                .get_mut(i)
                .ok_or("local index outside the validated frame")? = value;
        }
        I32Const(n) => state.stack.push(N(u64::from(n))),
        Const64(n) => state.stack.push(N(n)),
        I32Add
        | I64Add
        | I32Sub
        | I64Sub
        | StreamNumber(0x46 | 0x4b | 0x6c | 0x72 | 0x51 | 0x56 | 0x7e | 0x80) => {
            let r = pop(&mut state.stack)?;
            let l = pop(&mut state.stack)?;
            let value = match instruction.op {
                I32Add => add(l, r, 32)?,
                I64Add => add(l, r, 64)?,
                I32Sub if l == V(Width) && r == N(1) => Plus(Width, -1),
                StreamNumber(0x46 | 0x51) => N(case.equal(l, r)?.into()),
                StreamNumber(0x4b | 0x56) => N(case.above(l, r)?.into()),
                StreamNumber(0x72) => match (l, r) {
                    (N(l), N(r)) => N(l | r),
                    _ => return Err("unexpected bitwise OR".into()),
                },
                StreamNumber(0x6c) if l == V(Processed) && r == N(COUNT_FACTOR) => Term::Counts,
                StreamNumber(0x7e) if l == V(Rows) && r == V(Width) => Term::BudgetProduct,
                StreamNumber(0x80)
                    if l == N(u64::MAX)
                        && r == V(Width)
                        && case.role == Role::UpInit
                        && !case.bit(0) =>
                {
                    Term::RowLimit
                }
                _ => return Err("arithmetic outside the stream witness rules".into()),
            };
            state.stack.push(value);
        }
        I32Eqz => {
            let term = pop(&mut state.stack)?;
            state.stack.push(N(case.equal(term, N(0))?.into()));
        }
        StreamNumber(0xad) => {
            let term = pop(&mut state.stack)?;
            require(
                term == V(Width),
                "unsigned extension outside the stream witness rules",
            )?;
            state.stack.push(term);
        }
        Load8(off) => {
            let address = pop(&mut state.stack)?;
            let value = state.effect.read(case, address, off as usize, 1)?;
            memory = Some(WasmMemoryWitness::Read {
                displacement: off as usize,
                size: 1,
                value,
            });
            state.stack.push(value);
        }
        Store8(off) => {
            let term = pop(&mut state.stack)?;
            require(
                byte_store_admitted(case, term),
                "byte store outside the admitted byte-width stream values",
            )?;
            state
                .effect
                .write(pop(&mut state.stack)?, off as usize, 1, term)?;
            memory = Some(WasmMemoryWitness::Write {
                displacement: off as usize,
                size: 1,
                value: term,
            });
        }
        WordMemory {
            offset,
            store: false,
        } => {
            let address = pop(&mut state.stack)?;
            let value = state.effect.read(case, address, offset as usize, 8)?;
            memory = Some(WasmMemoryWitness::Read {
                displacement: offset as usize,
                size: 8,
                value,
            });
            state.stack.push(value);
        }
        WordMemory {
            offset,
            store: true,
        } => {
            let term = pop(&mut state.stack)?;
            state
                .effect
                .write(pop(&mut state.stack)?, offset as usize, 8, term)?;
            memory = Some(WasmMemoryWitness::Write {
                displacement: offset as usize,
                size: 8,
                value: term,
            });
        }
        If(to) => {
            let taken = case.equal(pop(&mut state.stack)?, N(0))?;
            branch = Some(WasmBranchWitness::If { taken });
            if taken {
                next = to;
            }
        }
        BrIf(to) if Some(to) == header => {
            let taken = !case.equal(pop(&mut state.stack)?, N(0))?;
            branch = Some(WasmBranchWitness::BrIf { taken });
            if taken {
                next = to;
            }
        }
        Call(Role::UpCommit) => {
            require(
                state.stack.len() == 4,
                "expected an isolated up_commit operand stack",
            )?;
            state
                .effect
                .commit(case, instruction.offset, &state.stack)?;
            state.stack.clear();
        }
        Call(_) => {
            return Err("call target outside the scalar Wasm witness slice".into());
        }
        Return => {
            require(state.stack.len() == 1, "unexpected return operands")?;
            returned = Some(pop(&mut state.stack)?);
        }
        Nop | End | Loop => {}
        _ => {
            return Err(
                "unsupported control or instruction in the scalar Wasm witness checker".into(),
            );
        }
    }
    let next_pc = (returned.is_none()).then_some(next);
    Ok(WasmInstructionOutcome {
        next_pc,
        branch,
        memory,
        returned,
    })
}

fn validate_wasm_writes(witness: &SymbolicWasmTransitionWitness, effect: &Effect) -> Answer<()> {
    require(
        witness
            .writes
            .windows(2)
            .all(|pair| (pair[0].offset, pair[0].size) < (pair[1].offset, pair[1].size)),
        "final workspace writes are not in canonical slot order",
    )?;
    require(
        witness.writes == canonical_wasm_writes(effect),
        "final workspace writes differ from the validated memory effects",
    )
}

fn validate_wasm_sparse_step(
    index: usize,
    step: &WasmStepWitness<Term>,
    before_locals: &[Term],
    before_stack: &[Term],
    after_locals: &[Term],
    after_stack: &[Term],
) -> Answer<()> {
    require(
        step.local_writes
            .windows(2)
            .all(|pair| pair[0].index < pair[1].index),
        format!("witness step {index} local writes are not unique in canonical order"),
    )?;
    let mut claimed_locals = before_locals.to_vec();
    for write in &step.local_writes {
        require(
            write.index < claimed_locals.len(),
            format!(
                "witness step {index} local write index {} is outside the frame",
                write.index
            ),
        )?;
        require(
            write.value != Term::Unset,
            format!("witness step {index} local write has an unspecified value"),
        )?;
        require(
            claimed_locals[write.index] != write.value,
            format!("witness step {index} contains a noncanonical unchanged local write"),
        )?;
        claimed_locals[write.index] = write.value;
    }

    let mut claimed_stack = before_stack.to_vec();
    if let Some(delta) = &step.stack {
        require(
            delta.pops != 0 || !delta.pushes.is_empty(),
            format!("witness step {index} contains a noncanonical empty stack delta"),
        )?;
        require(
            delta.pops <= claimed_stack.len(),
            format!("witness step {index} stack pop underflow"),
        )?;
        require(
            delta.pushes.iter().all(|term| *term != Term::Unset),
            format!("witness step {index} pushes an unspecified value"),
        )?;
        let len = claimed_stack.len() - delta.pops;
        claimed_stack.truncate(len);
        claimed_stack.extend(delta.pushes.iter().copied());
    }

    require(
        claimed_locals == after_locals && claimed_stack == after_stack,
        format!("witness step {index} has the wrong sparse operand stack or local delta"),
    )?;
    require(
        step.local_writes == wasm_local_writes(before_locals, after_locals),
        format!("witness step {index} local writes differ from the canonical sparse delta"),
    )?;
    require(
        step.stack == wasm_stack_delta(before_stack, after_stack),
        format!("witness step {index} stack delta is not canonical or has the wrong push order"),
    )
}

fn validate_wasm_path(
    body: &wasm::Code,
    header: Option<usize>,
    case: Case,
    witness: &SymbolicWasmTransitionWitness,
) -> Answer<ValidatedWasmTransition> {
    let entry = if case.loop_body {
        header.ok_or("loop-body witness lacks its decoded loop header")?
    } else {
        0
    };
    if body.get(entry).is_none() {
        return Err("witness entry is outside the decoded instruction vector".into());
    }
    let mut state = initial_wasm_validation_state(case, entry);
    let mut returned = None;
    for (index, step) in witness.steps.iter().enumerate() {
        if Some(state.pc) == header && (!case.loop_body || index > 0) {
            return Err("witness continues after reaching the terminal loop header".into());
        }
        let instruction_pc = state.pc;
        let instruction = body
            .get(instruction_pc)
            .ok_or("witness program counter is outside the decoded instruction vector")?;
        let instruction_offset = instruction.offset;
        let before_locals = state.locals.clone();
        let before_stack = state.stack.clone();
        let outcome =
            check_wasm_instruction(instruction, &mut state, case, header).map_err(|reason| {
                format!("witness step {index} at byte {instruction_offset}: {reason}")
            })?;
        require(
            step.branch == outcome.branch,
            format!("witness step {index} has the wrong branch outcome"),
        )?;
        require(
            step.memory == outcome.memory,
            format!("witness step {index} has the wrong workspace memory access"),
        )?;
        validate_wasm_sparse_step(
            index,
            step,
            &before_locals,
            &before_stack,
            &state.locals,
            &state.stack,
        )?;
        if let Some(result) = outcome.returned {
            require(
                index + 1 == witness.steps.len(),
                "witness has instructions after terminal return",
            )?;
            returned = Some((result, instruction_offset));
        } else {
            state.pc = outcome
                .next_pc
                .ok_or("nonterminal witness step lacks a successor program counter")?;
        }
    }

    let (stop, terminal_offset) = match &witness.terminal {
        WasmTerminalWitness::Returned { result } => {
            let Some((actual, actual_offset)) = returned else {
                return Err(
                    "witness terminal claims a return that the path does not execute".into(),
                );
            };
            require(
                *result == actual,
                "terminal result packing differs from the validated return value",
            )?;
            (Stop::Returned(actual), actual_offset)
        }
        WasmTerminalWitness::LoopHeader => {
            require(
                returned.is_none(),
                "loop-header terminal follows an executed return",
            )?;
            require(
                !case.loop_body || !witness.steps.is_empty(),
                "loop-body witness stops at its entry without executing an iteration",
            )?;
            require(
                Some(state.pc) == header,
                "witness path does not end at the decoded loop header",
            )?;
            let instruction = body
                .get(state.pc)
                .ok_or("terminal loop header is outside the decoded instruction vector")?;
            validate_wasm_header_state(case, &state)?;
            (Stop::Header, instruction.offset)
        }
    };
    validate_wasm_writes(witness, &state.effect)?;
    let path = Path {
        stop,
        effect: state.effect,
        at: terminal_offset,
        witness: None,
    };
    check_path(case.lemma(), case, &path)?;
    Ok(ValidatedWasmTransition {
        terminal_offset,
        callee_offset: path.effect.call,
    })
}

/// Validate one explicit scalar core-Wasm terminal-transition witness against
/// this independently decoded artifact. The obligation supplies role, lemma
/// and case externally; the compressed body is context-free and its term
/// indexes are resolved through the canonical table before replay.
pub fn validate_wasm_transition(
    program: &Program,
    role: Role,
    lemma: Lemma,
    case_bits: u16,
    terms: &[Term],
    compact_witness: &CompactWasmTransitionWitness,
) -> Answer<ValidatedWasmTransition> {
    let Program::Wasm(entries) = program else {
        return Err("checked Wasm transition witness applied to a non-Wasm artifact".into());
    };
    let (goal, entry) = structural_goal_entry(program, role, lemma, case_bits)?;
    require(
        machine_checked_wasm_goal(program, goal),
        format!("{lemma:?} case {case_bits} is outside the machine-checked scalar Wasm slice"),
    )?;
    let GoalShape::Transition {
        loop_body,
        vector: false,
    } = goal.shape
    else {
        return Err("stream witness goal is not a scalar transition".into());
    };
    let case = Case {
        mask: case_bits,
        role,
        loop_body,
        vector: false,
    };
    require(
        entry.header_pc.is_some() == (role == Role::UpStep),
        "decoded stream entry shape is inconsistent with its role",
    )?;
    let witness = resolve_wasm_witness(compact_witness, terms)?;
    let body = entries
        .get(&role)
        .ok_or("decoded artifact lacks the witness stream entry")?;
    validate_wasm_path(body, entry.header_pc, case, &witness)
}

const RAX: usize = 0;
const RBX: usize = 1;
const RDI: usize = 2;
const RSI: usize = 3;
const RDX: usize = 4;
const RCX: usize = 5;
const R8: usize = 6;
const R9: usize = 7;
const R12: usize = 8;
const R13: usize = 9;
const R14: usize = 10;
const R15: usize = 11;
const SAVED: [usize; 5] = [RBX, R12, R13, R14, R15];
const VOLATILE: [usize; 7] = [RAX, RDI, RSI, RDX, RCX, R8, R9];

fn low32(value: Term) -> Term {
    match value {
        Term::Raw(v) => V(v),
        N(n) => N(u64::from(n as u32)),
        V(Rows | Total | Budget)
        | Plus(Total, _)
        | Term::BudgetProduct
        | Term::ProductHigh
        | Term::RowLimit
        | Term::Remaining(Budget)
        | Ptr(..)
        | Term::Saved(_) => Term::Unset,
        other => other,
    }
}

fn saved_register(name: &str) -> Option<usize> {
    Some(match name {
        "rbx" => RBX,
        "r12" => R12,
        "r13" => R13,
        "r14" => R14,
        "r15" => R15,
        _ => return None,
    })
}

#[derive(Debug, Copy, Clone)]
enum Flags {
    Compare { left: Term, right: Term, width: u8 },
    Test { value: Term, width: u8 },
}

struct Frame {
    sp: i32,
    memory: BTreeMap<i32, (usize, Term)>,
}

impl Frame {
    fn new() -> Self {
        Self {
            sp: 0,
            memory: BTreeMap::new(),
        }
    }

    fn move_sp(&mut self, delta: i32) -> Answer<()> {
        let next = self.sp + delta;
        require(
            (-64..=0).contains(&next) && next % 8 == 0,
            "stack pointer outside proved private frame",
        )?;
        self.memory.retain(|pos, _| *pos >= next);
        self.sp = next;
        Ok(())
    }

    fn put(&mut self, offset: i32, width: usize, value: Term) -> Answer<()> {
        let position = self.sp + offset;
        require(
            offset >= 0 && position + width as i32 <= 0,
            "write touches stack return area",
        )?;
        require(
            !self.memory.iter().any(|(&at, (size, _))| {
                at < position + width as i32 && position < at + *size as i32
            }),
            "write overlaps a stack slot",
        )?;
        self.memory.insert(position, (width, value));
        Ok(())
    }

    fn get(&self, offset: i32, width: usize) -> Answer<Term> {
        let slot = self
            .memory
            .get(&(self.sp + offset))
            .ok_or("read of uninitialized stack slot")?;
        require(slot.0 == width, "incorrect stack slot width")?;
        Ok(slot.1)
    }

    fn canonical_loop(&self) -> bool {
        self.sp == -56
            && self.memory.len() == 7
            && SAVED.into_iter().enumerate().all(|(i, reg)| {
                self.memory.get(&(-8 * (i as i32 + 1))) == Some(&(8, Term::Saved(reg)))
            })
            && self.memory.get(&-56) == Some(&(4, V(OutputLen)))
            && self.memory.get(&-52) == Some(&(4, V(Final)))
    }

    fn loop_frame() -> Self {
        let mut memory: BTreeMap<_, _> = SAVED
            .into_iter()
            .enumerate()
            .map(|(i, reg)| (-8 * (i as i32 + 1), (8, Term::Saved(reg))))
            .collect();
        memory.insert(-56, (4, V(OutputLen)));
        memory.insert(-52, (4, V(Final)));
        Self { sp: -56, memory }
    }
}

fn check_flag_width(width: u8) -> Answer<()> {
    require(
        matches!(width, 8 | 32 | 64),
        "branch flags have an unsupported operand width",
    )
}

fn flag_eq(case: Case, flags: Option<Flags>) -> Answer<bool> {
    match flags {
        Some(Flags::Compare {
            left, right, width, ..
        }) => {
            check_flag_width(width)?;
            case.equal(left, right)
        }
        Some(Flags::Test { value, width }) => {
            check_flag_width(width)?;
            case.equal(value, N(0))
        }
        None => Err("branch uses unspecified flags".into()),
    }
}

fn run_native(
    body: &native::Code,
    header: Option<usize>,
    case: Case,
    fuel: usize,
) -> Result<Path, Fault> {
    use native::{Branch, Op::*, Reg};
    let mut regs = [Term::Unset; 12];
    for reg in SAVED {
        regs[reg] = Term::Saved(reg);
    }
    match case.role {
        Role::UpInit => {
            regs[RDI] = WS;
            regs[RSI] = Term::Raw(Width);
            regs[RDX] = V(Rows);
        }
        Role::UpReset => regs[RDI] = WS,
        Role::UpStep => {
            regs[RDI] = WS;
            regs[RSI] = IN;
            regs[RDX] = Term::Raw(InputLen);
            regs[RCX] = OUT;
            regs[R8] = Term::Raw(OutputLen);
            regs[R9] = Term::Raw(Final);
        }
        _ => {}
    }
    let mut frame = Frame::new();
    if case.loop_body {
        for reg in VOLATILE {
            regs[reg] = Term::Unset;
        }
        regs[RBX] = V(Processed);
        regs[R12] = WS;
        regs[R13] = IN;
        regs[R14] = OUT;
        regs[R15] = V(InputLen);
        frame = Frame::loop_frame();
    }
    let entry = if case.loop_body {
        header.unwrap()
    } else {
        *body.first_key_value().unwrap().0
    };
    let mut at = entry;
    let mut flags = None;
    let mut effect = Effect::empty();
    for tick in 0..fuel {
        let here = at;
        let step = (|| -> Answer<_> {
            if Some(at) == header && (!case.loop_body || tick > 0) {
                require(
                    regs[RBX]
                        == if case.loop_body {
                            Plus(Processed, case.span())
                        } else {
                            N(0)
                        }
                        && [regs[R12], regs[R13], regs[R14], regs[R15]]
                            == [WS, IN, OUT, V(InputLen)]
                        && frame.canonical_loop(),
                    "loop header registers or stack frame violate the inductive state",
                )?;
                return Ok(Some(Stop::Header));
            }
            let (op, next) = body
                .get(&at)
                .ok_or("native program counter outside entry")?;
            at = *next;
            match *op {
                Imm(Reg::A, n) => regs[RAX] = N(n.into()),
                Test(Reg::N) => {
                    flags = Some(Flags::Test {
                        value: regs[RDX],
                        width: 64,
                    })
                }
                Jump(equal, to) => {
                    if flag_eq(case, flags)? == equal {
                        at = to;
                    }
                }
                NearJump(branch, to) => {
                    let taken = match branch {
                        Branch::Zero => flag_eq(case, flags)?,
                        Branch::Nonzero => !flag_eq(case, flags)?,
                        Branch::Above => match flags {
                            Some(Flags::Compare { left, right, width }) => {
                                check_flag_width(width)?;
                                case.above(left, right)?
                            }
                            _ => return Err("unsigned jump has no comparison".into()),
                        },
                        Branch::AboveEqual => match flags {
                            Some(Flags::Compare { left, right, width }) => {
                                check_flag_width(width)?;
                                !case.below(left, right)?
                            }
                            _ => return Err("unsigned jump has no comparison".into()),
                        },
                        Branch::Below => match flags {
                            Some(Flags::Compare { left, right, width }) => {
                                check_flag_width(width)?;
                                case.below(left, right)?
                            }
                            _ => return Err("unsigned jump has no comparison".into()),
                        },
                        Branch::Always => true,
                    };
                    if taken {
                        at = to;
                    }
                }
                Call(_) if case.role == Role::UpStep => {
                    // The loader has resolved this rel32 to the exact UpCommit entry.
                    require(
                        (8 + frame.sp) % 16 == 0,
                        "SysV stack alignment at up_commit",
                    )?;
                    effect.commit(case, here, &[regs[RDI], regs[RSI], regs[RDX], regs[RCX]])?;
                    for reg in VOLATILE {
                        regs[reg] = Term::Unset;
                    }
                    flags = None;
                }
                Ret => {
                    require(
                        frame.sp == 0 && SAVED.into_iter().all(|reg| regs[reg] == Term::Saved(reg)),
                        "return changes the stack pointer or a callee-saved register",
                    )?;
                    return Ok(Some(Stop::Returned(low32(regs[RAX]))));
                }
                Nop => {}
                Stream(op) => {
                    execute_native(op, &mut regs, &mut frame, &mut effect, &mut flags, case)?
                }
                _ => return Err("instruction outside the native stream proof model".into()),
            }
            Ok(None)
        })()
        .map_err(|reason| Fault {
            at: here,
            reason,
            exhausted: false,
        })?;
        if let Some(stop) = step {
            return Ok(Path {
                stop,
                effect,
                at: here,
                witness: None,
            });
        }
    }
    Err(Fault {
        at,
        reason: "live proof path reached fuel limit".into(),
        exhausted: true,
    })
}

fn execute_native(
    op: &str,
    r: &mut [Term; 12],
    frame: &mut Frame,
    memory: &mut Effect,
    flags: &mut Option<Flags>,
    case: Case,
) -> Answer<()> {
    let cmp = |l, r, width| {
        Some(Flags::Compare {
            left: l,
            right: r,
            width,
        })
    };
    match op {
        "mov eax, esi" => r[RAX] = low32(r[RSI]),
        "dec eax" if r[RAX] == V(Width) => {
            r[RAX] = Plus(Width, -1);
            *flags = None;
        }
        "cmp eax, 63" => *flags = cmp(low32(r[RAX]), N(63), 32),
        "mov esi, esi" => r[RSI] = low32(r[RSI]),
        "mov rax, rdx" => r[RAX] = r[RDX],
        "mul rsi" if r[RAX] == V(Rows) && r[RSI] == V(Width) => {
            r[RAX] = Term::BudgetProduct;
            r[RDX] = Term::ProductHigh;
            *flags = None;
        }
        "xor eax, eax" => {
            r[RAX] = N(0);
            *flags = Some(Flags::Test {
                value: N(0),
                width: 32,
            });
        }
        "movzx eax, byte [rdi + 16]" => r[RAX] = memory.read(case, r[RDI], up::WIDTH, 1)?,
        "cmp byte [rdi + 18], 0" => *flags = cmp(memory.read(case, r[RDI], up::PHASE, 1)?, N(0), 8),
        "cmp edx, 64" => *flags = cmp(low32(r[RDX]), N(64), 32),
        "cmp r8d, 64" => *flags = cmp(low32(r[R8]), N(64), 32),
        "sub rsp, 16" => {
            frame.move_sp(-16)?;
            *flags = None;
        }
        "add rsp, 16" => {
            frame.move_sp(16)?;
            *flags = None;
        }
        "mov r12, rdi" => r[R12] = r[RDI],
        "mov r13, rsi" => r[R13] = r[RSI],
        "mov r14, rcx" => r[R14] = r[RCX],
        "mov r15d, edx" => r[R15] = low32(r[RDX]),
        "mov dword [rsp], r8d" => frame.put(0, 4, low32(r[R8]))?,
        "mov dword [rsp + 4], r9d" => frame.put(4, 4, low32(r[R9]))?,
        "xor ebx, ebx" => {
            r[RBX] = N(0);
            *flags = Some(Flags::Test {
                value: N(0),
                width: 32,
            });
        }
        "cmp ebx, r15d" => *flags = cmp(low32(r[RBX]), low32(r[R15]), 32),
        "mov rax, qword [r12 + 8]" => r[RAX] = memory.read(case, r[R12], up::TOTAL, 8)?,
        "cmp rax, qword [r12]" => {
            *flags = cmp(r[RAX], memory.read(case, r[R12], up::BUDGET, 8)?, 64)
        }
        "cmp ebx, dword [rsp]" => *flags = cmp(low32(r[RBX]), frame.get(0, 4)?, 32),
        "mov eax, r15d" => r[RAX] = low32(r[R15]),
        "mov eax, dword [rsp]" => r[RAX] = frame.get(0, 4)?,
        "sub eax, ebx" if matches!(r[RAX], V(InputLen | OutputLen)) && r[RBX] == V(Processed) => {
            let V(var) = r[RAX] else { unreachable!() };
            r[RAX] = Term::Remaining(var);
            *flags = None;
        }
        "movzx eax, byte [r12 + 16]" => r[RAX] = memory.read(case, r[R12], up::WIDTH, 1)?,
        "sub eax, edx" if r[RAX] == V(Width) && r[RDX] == V(Col) => {
            r[RAX] = Term::Remaining(Width);
            *flags = None;
        }
        "mov rax, qword [r12]" => r[RAX] = memory.read(case, r[R12], up::BUDGET, 8)?,
        "sub rax, qword [r12 + 8]"
            if r[RAX] == V(Budget) && memory.read(case, r[R12], up::TOTAL, 8)? == V(Total) =>
        {
            r[RAX] = Term::Remaining(Budget);
            *flags = None;
        }
        "cmp eax, 16" => *flags = cmp(low32(r[RAX]), N(LANES), 32),
        "cmp rax, 16" => *flags = cmp(r[RAX], N(LANES), 64),
        "mov ecx, 16" => r[RCX] = N(LANES),
        "add qword [r12 + 8], 16" => {
            let term = add(memory.read(case, r[R12], up::TOTAL, 8)?, N(LANES), 64)?;
            memory.write(r[R12], up::TOTAL, 8, term)?;
            *flags = None;
        }
        "add eax, 16" => {
            r[RAX] = add(low32(r[RAX]), N(LANES), 32)?;
            *flags = None;
        }
        "add ebx, 16" => {
            r[RBX] = add(low32(r[RBX]), N(LANES), 32)?;
            *flags = None;
        }
        "lea rdi, [r14 + rbx]" => r[RDI] = add(r[R14], r[RBX], 64)?,
        "lea rsi, [r13 + rbx]" => r[RSI] = add(r[R13], r[RBX], 64)?,
        "movzx edx, byte [r12 + 17]" => r[RDX] = memory.read(case, r[R12], up::COLUMN, 1)?,
        "lea rdx, [r12 + rdx + 24]" => {
            r[RDX] = add(add(r[R12], r[RDX], 64)?, N(up::PREVIOUS as u64), 64)?
        }
        "mov ecx, 1" => r[RCX] = N(1),
        "inc qword [r12 + 8]" => {
            let term = add(memory.read(case, r[R12], up::TOTAL, 8)?, N(1), 64)?;
            memory.write(r[R12], up::TOTAL, 8, term)?;
            *flags = None;
        }
        "movzx eax, byte [r12 + 17]" => r[RAX] = memory.read(case, r[R12], up::COLUMN, 1)?,
        "inc eax" => {
            r[RAX] = add(low32(r[RAX]), N(1), 32)?;
            *flags = None;
        }
        "cmp al, byte [r12 + 16]" if r[RAX] == Plus(Col, case.span()) => {
            *flags = cmp(r[RAX], memory.read(case, r[R12], up::WIDTH, 1)?, 8)
        }
        "mov byte [r12 + 17], al" if r[RAX] == N(0) || r[RAX] == Plus(Col, case.span()) => {
            memory.write(r[R12], up::COLUMN, 1, r[RAX])?
        }
        "inc ebx" => {
            r[RBX] = add(low32(r[RBX]), N(1), 32)?;
            *flags = None;
        }
        "cmp dword [rsp + 4], 0" => *flags = cmp(frame.get(4, 4)?, N(0), 32),
        "cmp byte [r12 + 17], 0" => {
            *flags = cmp(memory.read(case, r[R12], up::COLUMN, 1)?, N(0), 8)
        }
        "mov byte [r12 + 18], 1" => memory.write(r[R12], up::PHASE, 1, N(1))?,
        "mov byte [r12 + 18], 2" => memory.write(r[R12], up::PHASE, 1, N(2))?,
        "mov byte [rdi + 18], 2" => memory.write(r[RDI], up::PHASE, 1, N(2))?,
        "imul ebx, ebx, 65792" if r[RBX] == V(Processed) => {
            r[RBX] = Term::Counts;
            *flags = None;
        }
        "add eax, ebx" => {
            r[RAX] = add(low32(r[RAX]), low32(r[RBX]), 32)?;
            *flags = None;
        }
        "mov qword [rdi], rax" => memory.write(r[RDI], 0, 8, r[RAX])?,
        "mov qword [rdi + 16], rsi" => memory.write(r[RDI], 16, 8, r[RSI])?,
        _ => {
            if let Some(reg) = op.strip_prefix("push ").and_then(saved_register) {
                frame.move_sp(-8)?;
                frame.put(0, 8, r[reg])?;
            } else if let Some(reg) = op.strip_prefix("pop ").and_then(saved_register) {
                r[reg] = frame.get(0, 8)?;
                frame.move_sp(8)?;
            } else if let Some(off) = op
                .strip_prefix("mov qword [rdi + ")
                .and_then(|rest| rest.strip_suffix("], rax"))
                .and_then(|token| token.parse::<usize>().ok())
            {
                memory.write(r[RDI], off, 8, r[RAX])?;
            } else {
                return Err(format!(
                    "instruction has no justified stream semantics: {op}"
                ));
            }
        }
    }
    Ok(())
}

fn native_register(index: usize) -> NativeRegister {
    match index {
        RAX => NativeRegister::Rax,
        RBX => NativeRegister::Rbx,
        RDI => NativeRegister::Rdi,
        RSI => NativeRegister::Rsi,
        RDX => NativeRegister::Rdx,
        RCX => NativeRegister::Rcx,
        R8 => NativeRegister::R8,
        R9 => NativeRegister::R9,
        R12 => NativeRegister::R12,
        R13 => NativeRegister::R13,
        R14 => NativeRegister::R14,
        R15 => NativeRegister::R15,
        _ => unreachable!("native register index"),
    }
}

fn native_flag_fact(value: bool) -> NativeFlagFact {
    if value {
        NativeFlagFact::True
    } else {
        NativeFlagFact::False
    }
}

fn native_compare_witness(
    case: Case,
    left: Term,
    right: Term,
    width: u8,
) -> NativeFlagsWitness<Term> {
    let equality = case.equal(left, right).ok();
    let above = case.above(left, right).ok();
    // x86 CF after cmp(left, right) is the unsigned relation left < right.
    // The vector remaining-length comparisons have a direct case-bit rule;
    // older scalar comparisons keep the prior derived above/equality facts.
    let below = case
        .below(left, right)
        .ok()
        .or_else(|| case.above(right, left).ok());
    let zf = match equality {
        Some(zero) => native_flag_fact(zero),
        None if above == Some(true) || below == Some(true) => NativeFlagFact::False,
        None => NativeFlagFact::Unknown,
    };
    let cf = match below {
        Some(carry) => native_flag_fact(carry),
        None if equality == Some(true) || above == Some(true) => NativeFlagFact::False,
        None => NativeFlagFact::Unknown,
    };
    NativeFlagsWitness::Compare {
        width,
        left,
        right,
        zf,
        cf,
    }
}

fn native_test_witness(case: Case, value: Term, width: u8) -> NativeFlagsWitness<Term> {
    let zf = case
        .equal(value, N(0))
        .map(native_flag_fact)
        .unwrap_or(NativeFlagFact::Unknown);
    NativeFlagsWitness::Test {
        width,
        value,
        zf,
        cf: NativeFlagFact::False,
    }
}

struct NativeValidationState {
    regs: [Term; 12],
    frame: Frame,
    effect: Effect,
    flags: Option<Flags>,
    pc: usize,
}

fn initial_native_validation_state(case: Case, entry: usize) -> NativeValidationState {
    let mut regs = [Term::Unset; 12];
    for reg in SAVED {
        regs[reg] = Term::Saved(reg);
    }
    match case.role {
        Role::UpInit => {
            regs[RDI] = WS;
            regs[RSI] = Term::Raw(Width);
            regs[RDX] = V(Rows);
        }
        Role::UpReset => regs[RDI] = WS,
        Role::UpStep => {
            regs[RDI] = WS;
            regs[RSI] = IN;
            regs[RDX] = Term::Raw(InputLen);
            regs[RCX] = OUT;
            regs[R8] = Term::Raw(OutputLen);
            regs[R9] = Term::Raw(Final);
        }
        _ => {}
    }
    let mut frame = Frame::new();
    if case.loop_body {
        for reg in VOLATILE {
            regs[reg] = Term::Unset;
        }
        regs[RBX] = V(Processed);
        regs[R12] = WS;
        regs[R13] = IN;
        regs[R14] = OUT;
        regs[R15] = V(InputLen);
        frame = Frame::loop_frame();
    }
    NativeValidationState {
        regs,
        frame,
        effect: Effect::empty(),
        flags: None,
        pc: entry,
    }
}

fn validate_native_header_state(case: Case, state: &NativeValidationState) -> Answer<()> {
    require(
        case.role == Role::UpStep,
        "native loop header state is outside up_step",
    )?;
    require(
        state.regs[RBX]
            == if case.loop_body {
                Plus(Processed, case.span())
            } else {
                N(0)
            }
            && [
                state.regs[R12],
                state.regs[R13],
                state.regs[R14],
                state.regs[R15],
            ] == [WS, IN, OUT, V(InputLen)]
            && state.frame.canonical_loop(),
        "loop header registers or stack frame violate the inductive state",
    )
}

fn native_pc(offsets: &[usize], offset: usize) -> Answer<usize> {
    offsets.binary_search(&offset).map_err(|_| {
        format!("native instruction byte offset {offset} is not a decoded instruction key")
    })
}

fn canonical_native_writes(effect: &Effect) -> Vec<NativeWriteWitness<Term>> {
    effect
        .writes
        .iter()
        .map(|(&(offset, size), &value)| NativeWriteWitness {
            offset,
            size,
            value,
        })
        .collect()
}

fn finish_native_witness(
    steps: Vec<NativeStepWitness<Term>>,
    terminal: NativeTerminalWitness<Term>,
    effect: &Effect,
) -> SymbolicNativeTransitionWitness {
    NativeTransitionWitness {
        steps,
        terminal,
        writes: canonical_native_writes(effect),
    }
}

fn native_frame_shape(frame: &Frame) -> NativeFrameShapeWitness<Term> {
    NativeFrameShapeWitness {
        sp: frame.sp,
        slots: frame
            .memory
            .iter()
            .map(|(&position, &(width, value))| NativeFrameSlotWitness {
                position,
                width,
                value,
            })
            .collect(),
    }
}

fn native_callee_saved(regs: &[Term; 12]) -> Vec<NativeRegisterValueWitness<Term>> {
    SAVED
        .into_iter()
        .map(|reg| NativeRegisterValueWitness {
            register: native_register(reg),
            value: regs[reg],
        })
        .collect()
}

fn native_loop_registers(regs: &[Term; 12]) -> Vec<NativeRegisterValueWitness<Term>> {
    [RBX, R12, R13, R14, R15]
        .into_iter()
        .map(|reg| NativeRegisterValueWitness {
            register: native_register(reg),
            value: regs[reg],
        })
        .collect()
}

fn validate_native_register_writes(writes: &[NativeRegisterWriteWitness<Term>]) -> Answer<()> {
    require(
        writes
            .windows(2)
            .all(|pair| pair[0].register < pair[1].register),
        "native register writes are not unique in canonical order",
    )?;
    require(
        writes
            .iter()
            .all(|write| matches!(write.width, 32 | 64) && write.value != Term::Unset),
        "native register write has an unsupported width or unspecified value",
    )
}

fn validate_native_register_values(values: &[NativeRegisterValueWitness<Term>]) -> Answer<()> {
    require(
        values
            .windows(2)
            .all(|pair| pair[0].register < pair[1].register),
        "native terminal registers are not unique in canonical order",
    )
}

fn validate_native_frame_shape(shape: &NativeFrameShapeWitness<Term>) -> Answer<()> {
    require(
        shape
            .slots
            .windows(2)
            .all(|pair| pair[0].position < pair[1].position),
        "native terminal frame slots are not unique in canonical order",
    )?;
    require(
        (-64..=0).contains(&shape.sp) && shape.sp % 8 == 0,
        "native terminal frame has a noncanonical stack pointer",
    )
}

#[derive(Debug, Copy, Clone)]
struct NativeCommitEntries<'a> {
    up_commit: &'a native::Code,
    up_span: &'a native::Code,
    copy: &'a native::Code,
}

fn native_commit_entries(
    entries: &BTreeMap<Role, native::Code>,
) -> Option<NativeCommitEntries<'_>> {
    Some(NativeCommitEntries {
        up_commit: entries.get(&Role::UpCommit)?,
        up_span: entries.get(&Role::UpSpan)?,
        copy: entries.get(&Role::Copy)?,
    })
}

fn scalar_commit_addresses() -> (Term, Term, Term) {
    (
        Ptr(Output, 0, Some(Processed)),
        Ptr(Input, 0, Some(Processed)),
        Ptr(Workspace, up::PREVIOUS as i64, Some(Col)),
    )
}

fn scalar_commit_sum() -> Term {
    Term::ByteSum {
        input_index: Processed,
        previous_index: Col,
    }
}

fn vector_commit_sum(lane: usize) -> Answer<Term> {
    if lane == 0 {
        return Ok(scalar_commit_sum());
    }
    Ok(Term::ByteSumLane {
        input_index: Processed,
        previous_index: Col,
        lane: u8::try_from(lane).map_err(|_| "SSE2 lane index does not fit in evidence")?,
    })
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
enum CommitValue {
    Unset,
    Term(Term),
    InputByte,
    PreviousByte,
    RestoredByte,
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
enum CommitStackEntry {
    CallerReturn,
    Return { role: Role, pc: usize },
    Value(CommitValue),
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
struct NativeNestedCall {
    role: Role,
    call_offset: usize,
    entry_offset: usize,
    return_offset: usize,
}

/// Exact inline executor for the length-1 scalar `up_commit` chain. This is
/// intentionally not a general x86 interpreter: only the instructions on the
/// admitted chain are modeled, every executed data store must be the one
/// canonical store of its nested callee, and the explicit continuation stack
/// makes return-address balance part of the transition relation.
struct NativeCommitMachine<'a> {
    entries: NativeCommitEntries<'a>,
    role: Role,
    pc: usize,
    regs: [CommitValue; 9],
    zero: Option<bool>,
    sp_mod16: u8,
    stack: Vec<CommitStackEntry>,
    calls: Vec<NativeNestedCall>,
    writes: Vec<(Role, Term, CommitValue)>,
    max_private_bytes: usize,
    finished: bool,
}

impl<'a> NativeCommitMachine<'a> {
    fn new(entries: NativeCommitEntries<'a>, args: &[Term; 4]) -> Answer<Self> {
        let (output, input, previous) = scalar_commit_addresses();
        require(
            args == &[output, input, previous, N(1)],
            "up_commit composition does not start with the exact scalar arguments",
        )?;
        let entry = entries
            .up_commit
            .first_key_value()
            .map(|(&offset, _)| offset)
            .ok_or("decoded up_commit entry is empty")?;
        let mut regs = [CommitValue::Unset; 9];
        regs[native::Reg::D as usize] = CommitValue::Term(output);
        regs[native::Reg::S as usize] = CommitValue::Term(input);
        regs[native::Reg::N as usize] = CommitValue::Term(previous);
        regs[native::Reg::C as usize] = CommitValue::Term(N(1));
        Ok(Self {
            entries,
            role: Role::UpCommit,
            pc: entry,
            regs,
            zero: None,
            sp_mod16: 8,
            stack: vec![CommitStackEntry::CallerReturn],
            calls: Vec::new(),
            writes: Vec::new(),
            max_private_bytes: 0,
            finished: false,
        })
    }

    fn code(&self) -> &'a native::Code {
        match self.role {
            Role::UpCommit => self.entries.up_commit,
            Role::UpSpan => self.entries.up_span,
            Role::Copy => self.entries.copy,
            _ => unreachable!("nested commit role"),
        }
    }

    fn register_index(&self, register: native::Reg) -> Answer<usize> {
        let index = register as usize;
        require(
            index < self.regs.len(),
            "callee-saved register outside the composition register model",
        )?;
        Ok(index)
    }

    fn term(&self, register: native::Reg) -> Answer<Term> {
        match self.regs[self.register_index(register)?] {
            CommitValue::Term(term) => Ok(term),
            _ => Err("commit composition uses a non-address value as a pointer".into()),
        }
    }

    fn note_stack(&mut self) -> Answer<()> {
        let bytes = (self.stack.len().saturating_sub(1)) * 8;
        require(
            bytes <= 72,
            "up_commit composition exceeds its private stack footprint",
        )?;
        self.max_private_bytes = self.max_private_bytes.max(bytes);
        Ok(())
    }

    fn read_data(&self, address: Term) -> Answer<CommitValue> {
        let (_, input, previous) = scalar_commit_addresses();
        if let Some((_, _, value)) = self.writes.iter().rev().find(|(_, at, _)| *at == address) {
            return Ok(*value);
        }
        if address == input {
            return Ok(CommitValue::InputByte);
        }
        if address == previous {
            return Ok(CommitValue::PreviousByte);
        }
        Err("up_commit composition reads outside the exact initialized byte footprint".into())
    }

    fn write_data(&mut self, address: Term, value: CommitValue) -> Answer<()> {
        let (output, _, previous) = scalar_commit_addresses();
        let expected = match self.role {
            Role::UpSpan => output,
            Role::Copy => previous,
            _ => return Err("data byte store outside the nested scalar callees".into()),
        };
        require(
            address == expected,
            "up_commit composition writes outside the exact output/previous-byte footprint",
        )?;
        require(
            value == CommitValue::RestoredByte,
            "up_commit composition byte write is not the exact input-plus-previous sum",
        )?;
        require(
            !self.writes.iter().any(|(role, _, _)| *role == self.role),
            "nested scalar callee writes more than one data byte",
        )?;
        self.writes.push((self.role, address, value));
        Ok(())
    }

    fn step(&mut self, at: usize, op: &native::Op, next: usize) -> Answer<()> {
        use native::Op::*;
        let mut advance = true;
        match op {
            Test(register) => {
                let index = self.register_index(*register)?;
                let value = match self.regs[index] {
                    CommitValue::Term(N(value)) => value,
                    _ => {
                        return Err(
                            "commit length test does not use a concrete scalar length".into()
                        );
                    }
                };
                self.zero = Some(value == 0);
            }
            Jump(on_zero, target) => {
                require(
                    self.code().contains_key(target),
                    "commit composition branch target is outside its decoded entry",
                )?;
                let zero = self
                    .zero
                    .ok_or("commit composition branch uses unspecified flags")?;
                if zero == *on_zero {
                    self.pc = *target;
                    advance = false;
                }
            }
            Load => {
                let address = self.term(native::Reg::S)?;
                self.regs[native::Reg::A as usize] = self.read_data(address)?;
            }
            AddByte => {
                require(
                    self.role == Role::UpSpan,
                    "byte addition occurs outside the scalar up_span callee",
                )?;
                let left = self.regs[native::Reg::A as usize];
                let right = self.read_data(self.term(native::Reg::N)?)?;
                require(
                    left == CommitValue::InputByte && right == CommitValue::PreviousByte,
                    "up_span byte addition does not combine the exact input and previous bytes",
                )?;
                self.regs[native::Reg::A as usize] = CommitValue::RestoredByte;
                self.zero = None;
            }
            Store => {
                let address = self.term(native::Reg::D)?;
                let value = self.regs[native::Reg::A as usize];
                self.write_data(address, value)?;
            }
            Inc32(register) | Inc64(register) => {
                let index = self.register_index(*register)?;
                self.regs[index] = match self.regs[index] {
                    CommitValue::Term(N(value)) => CommitValue::Term(N(value.wrapping_add(1))),
                    _ => CommitValue::Unset,
                };
                self.zero = None;
            }
            Dec32(register) | Dec64(register) => {
                let index = self.register_index(*register)?;
                let value = match self.regs[index] {
                    CommitValue::Term(N(value)) => value.wrapping_sub(1),
                    _ => {
                        return Err(
                            "commit length decrement does not use a concrete scalar length".into(),
                        );
                    }
                };
                self.regs[index] = CommitValue::Term(N(value));
                self.zero = Some(value == 0);
            }
            Push(register) => {
                require(
                    self.role == Role::UpCommit,
                    "stack push outside the exact up_commit frame",
                )?;
                let index = self.register_index(*register)?;
                self.stack.push(CommitStackEntry::Value(self.regs[index]));
                self.sp_mod16 = (self.sp_mod16 + 8) % 16;
                self.note_stack()?;
            }
            Pop(register) => {
                require(
                    self.role == Role::UpCommit,
                    "stack pop outside the exact up_commit frame",
                )?;
                let Some(CommitStackEntry::Value(value)) = self.stack.pop() else {
                    return Err("up_commit pop reaches a return address or an empty frame".into());
                };
                self.regs[self.register_index(*register)?] = value;
                self.sp_mod16 = (self.sp_mod16 + 8) % 16;
            }
            Call(target) => {
                require(
                    self.role == Role::UpCommit,
                    "nested scalar callee itself performs a call",
                )?;
                require(
                    self.sp_mod16 == 0,
                    "nested up_commit call does not have a 16-byte aligned stack",
                )?;
                let callee = match self.calls.len() {
                    0 => Role::UpSpan,
                    1 => Role::Copy,
                    _ => return Err("up_commit composition contains a third nested call".into()),
                };
                let (entry_code, expected_role) = match callee {
                    Role::UpSpan => (self.entries.up_span, Role::UpSpan),
                    Role::Copy => (self.entries.copy, Role::Copy),
                    _ => unreachable!("nested commit callee"),
                };
                let entry = entry_code
                    .first_key_value()
                    .map(|(&offset, _)| offset)
                    .ok_or("nested scalar callee entry is empty")?;
                require(
                    *target == entry,
                    "up_commit nested call does not target the exact ordered callee entry",
                )?;
                self.stack.push(CommitStackEntry::Return {
                    role: self.role,
                    pc: next,
                });
                self.sp_mod16 = (self.sp_mod16 + 8) % 16;
                self.note_stack()?;
                self.calls.push(NativeNestedCall {
                    role: expected_role,
                    call_offset: at,
                    entry_offset: entry,
                    return_offset: next,
                });
                self.role = callee;
                self.pc = entry;
                advance = false;
            }
            Ret => match self.stack.pop() {
                Some(CommitStackEntry::Return { role, pc }) if role == Role::UpCommit => {
                    require(
                        self.role != Role::UpCommit,
                        "up_commit returns through a nested continuation",
                    )?;
                    require(
                        self.sp_mod16 == 8,
                        "nested scalar callee returns with an unbalanced stack pointer",
                    )?;
                    self.sp_mod16 = (self.sp_mod16 + 8) % 16;
                    self.role = role;
                    self.pc = pc;
                    advance = false;
                }
                Some(CommitStackEntry::CallerReturn)
                    if self.role == Role::UpCommit && self.stack.is_empty() =>
                {
                    require(
                        self.sp_mod16 == 8,
                        "up_commit returns with an unbalanced stack pointer",
                    )?;
                    self.sp_mod16 = (self.sp_mod16 + 8) % 16;
                    self.finished = true;
                    advance = false;
                }
                _ => {
                    return Err(
                        "up_commit composition returns through a modified or unbalanced stack"
                            .into(),
                    );
                }
            },
            Nop => {}
            _ => {
                return Err(
                    "instruction outside the exact scalar up_commit composition alphabet".into(),
                );
            }
        }
        if advance {
            self.pc = next;
        }
        Ok(())
    }

    fn run(mut self) -> Answer<Self> {
        for _ in 0..256 {
            if self.finished {
                break;
            }
            let at = self.pc;
            let Some((op, next)) = self.code().get(&at) else {
                return Err(
                    "up_commit composition program counter leaves its decoded entry".into(),
                );
            };
            self.step(at, op, *next)?;
        }
        require(
            self.finished,
            "up_commit composition does not reach its balanced return",
        )?;
        Ok(self)
    }
}

fn check_native_commit_composition(
    entries: NativeCommitEntries<'_>,
    args: &[Term; 4],
    caller_sp: i32,
    callee_saved: Vec<NativeRegisterValueWitness<Term>>,
) -> Answer<NativeCommitCompositionWitness<Term>> {
    require(
        (8 + caller_sp) % 16 == 0,
        "up_commit composition lacks SysV call alignment",
    )?;
    let machine = NativeCommitMachine::new(entries, args)?.run()?;
    let (output, _, previous) = scalar_commit_addresses();
    let sum = scalar_commit_sum();
    let expected = [(Role::UpSpan, output), (Role::Copy, previous)];
    require(
        machine.writes.len() == expected.len(),
        "up_commit composition does not contain exactly two data byte writes",
    )?;
    let mut writes = Vec::new();
    for ((machine_role, address, value), (expected_role, expected_address)) in
        machine.writes.iter().zip(expected)
    {
        require(
            *machine_role == expected_role && *address == expected_address,
            "up_commit composition data writes are out of order or outside the exact footprint",
        )?;
        require(
            *value == CommitValue::RestoredByte,
            "up_commit composition data write does not contain the restored byte",
        )?;
        writes.push(NativeDataWriteWitness {
            role: expected_role,
            address: expected_address,
            value: sum,
        });
    }
    require(
        machine.calls.len() == 2
            && machine.calls[0].role == Role::UpSpan
            && machine.calls[1].role == Role::Copy,
        "up_commit composition is not exactly up_span followed by copy",
    )?;
    require(
        machine.max_private_bytes == 32,
        "up_commit composition does not have the exact 32-byte private nested footprint",
    )?;
    Ok(NativeCommitCompositionWitness {
        writes,
        nested_calls: machine
            .calls
            .iter()
            .map(|call| NativeNestedCallWitness { role: call.role })
            .collect(),
        stack: NativeCommitStackWitness {
            caller_sp,
            max_private_bytes: u8::try_from(machine.max_private_bytes)
                .map_err(|_| "up_commit private footprint does not fit in evidence".to_string())?,
            final_private_bytes: 0,
        },
        callee_saved,
    })
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
enum VectorCommitByte {
    Input(usize),
    Previous(usize),
    Restored(usize),
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
enum VectorCommitValue {
    Unset,
    Term(Term),
    Byte(VectorCommitByte),
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
enum VectorCommitStackEntry {
    CallerReturn,
    Return { role: Role, pc: usize },
    Value(VectorCommitValue),
}

/// Exact inline executor for the span-1/span-16 SSE2 `up_commit` chain. It is
/// deliberately separate from the scalar composition checker: vector spans are
/// never justified by reusing scalar evidence. `movdqu` accesses are byte-wise
/// and carry no alignment side condition, while `paddb` is lane-wise modulo-256
/// addition rather than a 128-bit integer addition.
struct NativeVectorCommitMachine<'a> {
    entries: NativeCommitEntries<'a>,
    role: Role,
    pc: usize,
    regs: [VectorCommitValue; 9],
    zero: Option<bool>,
    below: Option<bool>,
    vectors: [Option<[VectorCommitByte; native::VECTOR_BYTES as usize]>; 2],
    sp_mod16: u8,
    stack: Vec<VectorCommitStackEntry>,
    calls: Vec<NativeNestedCall>,
    writes: Vec<(Role, Term, VectorCommitByte)>,
    max_private_bytes: usize,
    finished: bool,
    span: usize,
}

impl<'a> NativeVectorCommitMachine<'a> {
    fn new(entries: NativeCommitEntries<'a>, args: &[Term; 4]) -> Answer<Self> {
        let span =
            match args[3] {
                N(1) => 1usize,
                N(n) if n == LANES => LANES as usize,
                _ => return Err(
                    "vector up_commit composition length is outside the admitted span inventory"
                        .into(),
                ),
            };
        let (output, input, previous) = scalar_commit_addresses();
        require(
            args == &[output, input, previous, N(span as u64)],
            "vector up_commit composition does not start with the exact stream span arguments",
        )?;
        require(
            entries
                .up_span
                .values()
                .any(|(op, _)| *op == native::Op::VectorStore),
            "vector up_commit composition lacks an executable SSE2 vector store",
        )?;
        let entry = entries
            .up_commit
            .first_key_value()
            .map(|(&offset, _)| offset)
            .ok_or("decoded up_commit entry is empty")?;
        let mut regs = [VectorCommitValue::Unset; 9];
        regs[native::Reg::D as usize] = VectorCommitValue::Term(output);
        regs[native::Reg::S as usize] = VectorCommitValue::Term(input);
        regs[native::Reg::N as usize] = VectorCommitValue::Term(previous);
        regs[native::Reg::C as usize] = VectorCommitValue::Term(N(span as u64));
        Ok(Self {
            entries,
            role: Role::UpCommit,
            pc: entry,
            regs,
            zero: None,
            below: None,
            vectors: [None, None],
            sp_mod16: 8,
            stack: vec![VectorCommitStackEntry::CallerReturn],
            calls: Vec::new(),
            writes: Vec::new(),
            max_private_bytes: 0,
            finished: false,
            span,
        })
    }

    fn code(&self) -> &'a native::Code {
        match self.role {
            Role::UpCommit => self.entries.up_commit,
            Role::UpSpan => self.entries.up_span,
            Role::Copy => self.entries.copy,
            _ => unreachable!("nested vector commit role"),
        }
    }

    fn register_index(&self, register: native::Reg) -> Answer<usize> {
        let index = register as usize;
        require(
            index < self.regs.len(),
            "callee-saved register outside the composition register model",
        )?;
        Ok(index)
    }

    fn term(&self, register: native::Reg) -> Answer<Term> {
        match self.regs[self.register_index(register)?] {
            VectorCommitValue::Term(term) => Ok(term),
            _ => Err("vector commit composition uses a non-address value as a pointer".into()),
        }
    }

    fn concrete(&self, register: native::Reg) -> Answer<u64> {
        match self.regs[self.register_index(register)?] {
            VectorCommitValue::Term(N(value)) => Ok(value),
            _ => Err("vector commit length register is not concrete".into()),
        }
    }

    fn note_stack(&mut self) -> Answer<()> {
        let bytes = (self.stack.len().saturating_sub(1)) * 8;
        require(
            bytes <= 72,
            "vector up_commit composition exceeds its private stack footprint",
        )?;
        self.max_private_bytes = self.max_private_bytes.max(bytes);
        Ok(())
    }

    fn lane_address(base: Term, lane: usize) -> Answer<Term> {
        add(base, N(lane as u64), 64)
    }

    fn read_data(&self, address: Term) -> Answer<VectorCommitByte> {
        let (_, input, previous) = scalar_commit_addresses();
        if let Some((_, _, value)) = self.writes.iter().rev().find(|(_, at, _)| *at == address) {
            return Ok(*value);
        }
        for lane in 0..self.span {
            if address == Self::lane_address(input, lane)? {
                return Ok(VectorCommitByte::Input(lane));
            }
            if address == Self::lane_address(previous, lane)? {
                return Ok(VectorCommitByte::Previous(lane));
            }
        }
        Err(
            "vector up_commit composition reads outside the exact initialized byte footprint"
                .into(),
        )
    }

    fn write_data(&mut self, address: Term, value: VectorCommitByte) -> Answer<()> {
        let (output, _, previous) = scalar_commit_addresses();
        let base = match self.role {
            Role::UpSpan => output,
            Role::Copy => previous,
            _ => return Err("data byte store outside the nested vector callees".into()),
        };
        let mut lane = None;
        for candidate in 0..self.span {
            if address == Self::lane_address(base, candidate)? {
                lane = Some(candidate);
                break;
            }
        }
        let lane = lane.ok_or(
            "vector up_commit composition writes outside the exact output/previous-byte footprint",
        )?;
        require(
            value == VectorCommitByte::Restored(lane),
            "vector up_commit composition byte write is not the exact lane-wise input-plus-previous sum",
        )?;
        require(
            !self
                .writes
                .iter()
                .any(|(role, at, _)| *role == self.role && *at == address),
            "nested vector callee writes the same data byte twice",
        )?;
        self.writes.push((self.role, address, value));
        Ok(())
    }

    fn advance_pointer(&mut self, register: native::Reg, amount: u64) -> Answer<()> {
        let index = self.register_index(register)?;
        match self.regs[index] {
            VectorCommitValue::Term(term) => {
                self.regs[index] = VectorCommitValue::Term(add(term, N(amount), 64)?);
                Ok(())
            }
            _ => Err("vector commit pointer increment does not use an address".into()),
        }
    }

    fn step(&mut self, at: usize, op: &native::Op, next: usize) -> Answer<()> {
        use native::Op::*;
        let mut advance = true;
        match op {
            Test(register) => {
                self.register_index(*register)?;
                self.zero = Some(self.concrete(*register)? == 0);
                self.below = None;
            }
            Jump(on_zero, target) => {
                require(
                    self.code().contains_key(target),
                    "vector commit composition branch target is outside its decoded entry",
                )?;
                let zero = self
                    .zero
                    .ok_or("vector commit composition branch uses unspecified flags")?;
                if zero == *on_zero {
                    self.pc = *target;
                    advance = false;
                }
            }
            VectorCompare => {
                let value = self.concrete(native::Reg::C)?;
                self.below = Some(value < LANES);
                self.zero = Some(value == LANES);
            }
            VectorJump { below, to } => {
                require(
                    self.code().contains_key(to),
                    "vector commit composition vector branch target is outside its decoded entry",
                )?;
                let taken = if *below {
                    self.below
                        .ok_or("vector commit composition vector branch uses unspecified CF")?
                } else {
                    true
                };
                if taken {
                    self.pc = *to;
                    advance = false;
                }
            }
            VectorLoad { bank, base } => {
                let base = self.term(*base)?;
                let mut lanes = [VectorCommitByte::Input(usize::MAX); LANES as usize];
                for (lane, slot) in lanes.iter_mut().enumerate() {
                    // movdqu is unaligned: the only address fact is the exact
                    // byte displacement, with no divisibility or alignment check.
                    *slot = self.read_data(Self::lane_address(base, lane)?)?;
                }
                self.vectors[*bank] = Some(lanes);
            }
            VectorAdd { subtract } => {
                require(
                    !*subtract,
                    "vector subtraction is outside the additive stream composition",
                )?;
                let mut lanes = self.vectors[0].ok_or("vector commit uses uninitialized XMM0")?;
                let rhs = self.vectors[1].ok_or("vector commit uses uninitialized XMM1")?;
                for (lane, (left, right)) in lanes.iter_mut().zip(rhs).enumerate() {
                    let (
                        VectorCommitByte::Input(input_lane),
                        VectorCommitByte::Previous(previous_lane),
                    ) = (*left, right)
                    else {
                        return Err(
                            "paddb lanes do not contain the exact independent input and previous bytes"
                                .into(),
                        );
                    };
                    require(
                        input_lane == previous_lane,
                        "paddb crosses independent byte lanes",
                    )?;
                    *left = VectorCommitByte::Restored(input_lane);
                    let _ = lane;
                }
                self.vectors[0] = Some(lanes);
            }
            VectorStore => {
                let lanes = self.vectors[0].ok_or("vector commit stores uninitialized XMM0")?;
                let base = self.term(native::Reg::D)?;
                for (lane, value) in lanes.into_iter().enumerate() {
                    self.write_data(Self::lane_address(base, lane)?, value)?;
                }
            }
            VectorAdvance(register) => {
                if *register == native::Reg::C {
                    let index = self.register_index(native::Reg::C)?;
                    let value = self
                        .concrete(native::Reg::C)?
                        .checked_sub(LANES)
                        .ok_or("vector length underflows its 16-byte block")?;
                    self.regs[index] = VectorCommitValue::Term(N(value));
                    self.zero = Some(value == 0);
                } else {
                    self.advance_pointer(*register, LANES)?;
                    self.zero = None;
                }
                self.below = None;
            }
            Load => {
                let address = self.term(native::Reg::S)?;
                self.regs[native::Reg::A as usize] =
                    VectorCommitValue::Byte(self.read_data(address)?);
            }
            AddByte => {
                require(
                    self.role == Role::UpSpan,
                    "byte addition occurs outside the vector up_span callee",
                )?;
                let left = self.regs[native::Reg::A as usize];
                let right = self.read_data(self.term(native::Reg::N)?)?;
                let (
                    VectorCommitValue::Byte(VectorCommitByte::Input(input_lane)),
                    VectorCommitByte::Previous(previous_lane),
                ) = (left, right)
                else {
                    return Err(
                        "up_span byte addition does not combine exact input and previous bytes"
                            .into(),
                    );
                };
                require(
                    input_lane == previous_lane,
                    "scalar byte addition crosses independent stream lanes",
                )?;
                self.regs[native::Reg::A as usize] =
                    VectorCommitValue::Byte(VectorCommitByte::Restored(input_lane));
                self.zero = None;
                self.below = None;
            }
            Store => {
                let address = self.term(native::Reg::D)?;
                let VectorCommitValue::Byte(value) = self.regs[native::Reg::A as usize] else {
                    return Err("vector commit byte store does not contain a byte value".into());
                };
                self.write_data(address, value)?;
            }
            Inc32(register) | Inc64(register) => {
                self.advance_pointer(*register, 1)?;
                self.zero = None;
                self.below = None;
            }
            Dec32(register) | Dec64(register) => {
                let index = self.register_index(*register)?;
                let value = self
                    .concrete(*register)?
                    .checked_sub(1)
                    .ok_or("vector commit length decrement underflows")?;
                self.regs[index] = VectorCommitValue::Term(N(value));
                self.zero = Some(value == 0);
                self.below = None;
            }
            Push(register) => {
                require(
                    self.role == Role::UpCommit,
                    "stack push outside the exact up_commit frame",
                )?;
                let index = self.register_index(*register)?;
                self.stack
                    .push(VectorCommitStackEntry::Value(self.regs[index]));
                self.sp_mod16 = (self.sp_mod16 + 8) % 16;
                self.note_stack()?;
            }
            Pop(register) => {
                require(
                    self.role == Role::UpCommit,
                    "stack pop outside the exact up_commit frame",
                )?;
                let Some(VectorCommitStackEntry::Value(value)) = self.stack.pop() else {
                    return Err("up_commit pop reaches a return address or an empty frame".into());
                };
                self.regs[self.register_index(*register)?] = value;
                self.sp_mod16 = (self.sp_mod16 + 8) % 16;
            }
            Call(target) => {
                require(
                    self.role == Role::UpCommit,
                    "nested vector callee itself performs a call",
                )?;
                require(
                    self.sp_mod16 == 0,
                    "nested up_commit call does not have a 16-byte aligned stack",
                )?;
                let callee = match self.calls.len() {
                    0 => Role::UpSpan,
                    1 => Role::Copy,
                    _ => return Err("up_commit composition contains a third nested call".into()),
                };
                let entry_code = match callee {
                    Role::UpSpan => self.entries.up_span,
                    Role::Copy => self.entries.copy,
                    _ => unreachable!("nested vector commit callee"),
                };
                let entry = entry_code
                    .first_key_value()
                    .map(|(&offset, _)| offset)
                    .ok_or("nested vector callee entry is empty")?;
                require(
                    *target == entry,
                    "up_commit nested call does not target the exact ordered callee entry",
                )?;
                self.stack.push(VectorCommitStackEntry::Return {
                    role: self.role,
                    pc: next,
                });
                self.sp_mod16 = (self.sp_mod16 + 8) % 16;
                self.note_stack()?;
                self.calls.push(NativeNestedCall {
                    role: callee,
                    call_offset: at,
                    entry_offset: entry,
                    return_offset: next,
                });
                self.role = callee;
                self.pc = entry;
                advance = false;
            }
            Ret => match self.stack.pop() {
                Some(VectorCommitStackEntry::Return { role, pc }) if role == Role::UpCommit => {
                    require(
                        self.role != Role::UpCommit,
                        "up_commit returns through a nested continuation",
                    )?;
                    require(
                        self.sp_mod16 == 8,
                        "nested vector callee returns with an unbalanced stack pointer",
                    )?;
                    self.sp_mod16 = (self.sp_mod16 + 8) % 16;
                    self.role = role;
                    self.pc = pc;
                    advance = false;
                }
                Some(VectorCommitStackEntry::CallerReturn)
                    if self.role == Role::UpCommit && self.stack.is_empty() =>
                {
                    require(
                        self.sp_mod16 == 8,
                        "up_commit returns with an unbalanced stack pointer",
                    )?;
                    self.sp_mod16 = (self.sp_mod16 + 8) % 16;
                    self.finished = true;
                    advance = false;
                }
                _ => {
                    return Err(
                        "up_commit composition returns through a modified or unbalanced stack"
                            .into(),
                    );
                }
            },
            Nop => {}
            _ => {
                return Err(
                    "instruction outside the exact vector up_commit composition alphabet".into(),
                );
            }
        }
        if advance {
            self.pc = next;
        }
        Ok(())
    }

    fn run(mut self) -> Answer<Self> {
        for _ in 0..256 {
            if self.finished {
                break;
            }
            let at = self.pc;
            let Some((op, next)) = self.code().get(&at) else {
                return Err(
                    "vector up_commit composition program counter leaves its decoded entry".into(),
                );
            };
            self.step(at, op, *next)?;
        }
        require(
            self.finished,
            "vector up_commit composition does not reach its balanced return",
        )?;
        Ok(self)
    }
}

fn check_vector_native_commit_composition(
    entries: NativeCommitEntries<'_>,
    args: &[Term; 4],
    caller_sp: i32,
    callee_saved: Vec<NativeRegisterValueWitness<Term>>,
) -> Answer<NativeCommitCompositionWitness<Term>> {
    require(
        (8 + caller_sp) % 16 == 0,
        "vector up_commit composition lacks SysV call alignment",
    )?;
    let machine = NativeVectorCommitMachine::new(entries, args)?.run()?;
    let span = machine.span;
    let (output, _, previous) = scalar_commit_addresses();
    require(
        machine.writes.len() == 2 * span,
        "vector up_commit composition does not contain exactly two data byte writes per lane",
    )?;
    let mut writes = Vec::new();
    for (index, (machine_role, address, value)) in machine.writes.iter().enumerate() {
        let lane = index % span;
        let (expected_role, base) = if index < span {
            (Role::UpSpan, output)
        } else {
            (Role::Copy, previous)
        };
        let expected_address = NativeVectorCommitMachine::lane_address(base, lane)?;
        require(
            *machine_role == expected_role && *address == expected_address,
            "vector up_commit composition data writes are out of order or outside the exact lane footprint",
        )?;
        require(
            *value == VectorCommitByte::Restored(lane),
            "vector up_commit composition data write does not contain the restored lane byte",
        )?;
        writes.push(NativeDataWriteWitness {
            role: expected_role,
            address: expected_address,
            value: vector_commit_sum(lane)?,
        });
    }
    require(
        machine.calls.len() == 2
            && machine.calls[0].role == Role::UpSpan
            && machine.calls[1].role == Role::Copy,
        "vector up_commit composition is not exactly up_span followed by copy",
    )?;
    require(
        machine.max_private_bytes == 32,
        "vector up_commit composition does not have the exact 32-byte private nested footprint",
    )?;
    Ok(NativeCommitCompositionWitness {
        writes,
        nested_calls: machine
            .calls
            .iter()
            .map(|call| NativeNestedCallWitness { role: call.role })
            .collect(),
        stack: NativeCommitStackWitness {
            caller_sp,
            max_private_bytes: u8::try_from(machine.max_private_bytes)
                .map_err(|_| "up_commit private footprint does not fit in evidence".to_string())?,
            final_private_bytes: 0,
        },
        callee_saved,
    })
}

#[derive(Debug, Clone)]
struct NativeInstructionOutcome {
    next_offset: Option<usize>,
    branch: Option<NativeBranchWitness>,
    registers: Vec<NativeRegisterWriteWitness<Term>>,
    flags: Option<NativeFlagsWitness<Term>>,
    memory: Option<NativeMemoryWitness<Term>>,
    frame: Option<NativeFrameWitness<Term>>,
    callee: Option<NativeCommitCompositionWitness<Term>>,
    returned: Option<Term>,
}

impl NativeInstructionOutcome {
    fn sequential(next: usize) -> Self {
        Self {
            next_offset: Some(next),
            branch: None,
            registers: Vec::new(),
            flags: None,
            memory: None,
            frame: None,
            callee: None,
            returned: None,
        }
    }
}

fn record_native_register(
    outcome: &mut NativeInstructionOutcome,
    register: usize,
    width: u8,
    value: Term,
) {
    outcome.registers.push(NativeRegisterWriteWitness {
        register: native_register(register),
        width,
        value,
    });
}

fn invalidate_native_flags(
    state: &mut NativeValidationState,
    outcome: &mut NativeInstructionOutcome,
) {
    state.flags = None;
    outcome.flags = Some(NativeFlagsWitness::Invalidated);
}

fn set_native_compare(
    state: &mut NativeValidationState,
    outcome: &mut NativeInstructionOutcome,
    case: Case,
    left: Term,
    right: Term,
    width: u8,
) {
    state.flags = Some(Flags::Compare { left, right, width });
    outcome.flags = Some(native_compare_witness(case, left, right, width));
}

fn set_native_test(
    state: &mut NativeValidationState,
    outcome: &mut NativeInstructionOutcome,
    case: Case,
    value: Term,
    width: u8,
) {
    state.flags = Some(Flags::Test { value, width });
    outcome.flags = Some(native_test_witness(case, value, width));
}

/// Small-step checker for the exact scalar x86-64 instruction spellings that
/// occur on terminal and scalar-backedge transition paths in the stream
/// artifact. This is separate from the legacy `execute_native` oracle.
/// Instructions used only by the vector slice, and every spelling not used by
/// the admitted scalar stream paths, fail closed here.
fn check_native_stream_instruction(
    op: &str,
    state: &mut NativeValidationState,
    outcome: &mut NativeInstructionOutcome,
    case: Case,
) -> Answer<()> {
    let r = &mut state.regs;
    let frame = &mut state.frame;
    let memory = &mut state.effect;
    let read_memory = |memory: &Effect, base: Term, displacement: usize, size: usize| {
        memory.read(case, base, displacement, size).map(|value| {
            (
                value,
                NativeMemoryWitness::Read {
                    displacement,
                    size,
                    value,
                },
            )
        })
    };
    match op {
        "mov eax, esi" => {
            r[RAX] = low32(r[RSI]);
            record_native_register(outcome, RAX, 32, r[RAX]);
        }
        "dec eax" if r[RAX] == V(Width) => {
            r[RAX] = Plus(Width, -1);
            record_native_register(outcome, RAX, 32, r[RAX]);
            invalidate_native_flags(state, outcome);
        }
        "cmp eax, 63" => {
            let left = low32(r[RAX]);
            set_native_compare(state, outcome, case, left, N(63), 32);
        }
        "mov esi, esi" => {
            r[RSI] = low32(r[RSI]);
            record_native_register(outcome, RSI, 32, r[RSI]);
        }
        "mov rax, rdx" => {
            r[RAX] = r[RDX];
            record_native_register(outcome, RAX, 64, r[RAX]);
        }
        "mul rsi" if r[RAX] == V(Rows) && r[RSI] == V(Width) => {
            r[RAX] = Term::BudgetProduct;
            r[RDX] = Term::ProductHigh;
            record_native_register(outcome, RAX, 64, r[RAX]);
            record_native_register(outcome, RDX, 64, r[RDX]);
            invalidate_native_flags(state, outcome);
        }
        "xor eax, eax" => {
            r[RAX] = N(0);
            record_native_register(outcome, RAX, 32, r[RAX]);
            set_native_test(state, outcome, case, N(0), 32);
        }
        "movzx eax, byte [rdi + 16]" => {
            let (value, access) = read_memory(memory, r[RDI], up::WIDTH, 1)?;
            r[RAX] = value;
            record_native_register(outcome, RAX, 32, value);
            outcome.memory = Some(access);
        }
        "cmp byte [rdi + 18], 0" => {
            let (value, access) = read_memory(memory, r[RDI], up::PHASE, 1)?;
            outcome.memory = Some(access);
            set_native_compare(state, outcome, case, value, N(0), 8);
        }
        "cmp edx, 64" => {
            let left = low32(r[RDX]);
            set_native_compare(state, outcome, case, left, N(64), 32);
        }
        "cmp r8d, 64" => {
            let left = low32(r[R8]);
            set_native_compare(state, outcome, case, left, N(64), 32);
        }
        "sub rsp, 16" | "add rsp, 16" => {
            let sp_before = frame.sp;
            frame.move_sp(if op == "sub rsp, 16" { -16 } else { 16 })?;
            let sp_after = frame.sp;
            invalidate_native_flags(state, outcome);
            outcome.frame = Some(NativeFrameWitness::Adjust {
                sp_before,
                sp_after,
            });
        }
        "mov r12, rdi" => {
            r[R12] = r[RDI];
            record_native_register(outcome, R12, 64, r[R12]);
        }
        "mov r13, rsi" => {
            r[R13] = r[RSI];
            record_native_register(outcome, R13, 64, r[R13]);
        }
        "mov r14, rcx" => {
            r[R14] = r[RCX];
            record_native_register(outcome, R14, 64, r[R14]);
        }
        "mov r15d, edx" => {
            r[R15] = low32(r[RDX]);
            record_native_register(outcome, R15, 32, r[R15]);
        }
        "mov dword [rsp], r8d" | "mov dword [rsp + 4], r9d" => {
            let (offset, source) = if op == "mov dword [rsp], r8d" {
                (0, R8)
            } else {
                (4, R9)
            };
            let value = low32(r[source]);
            let sp_before = frame.sp;
            frame.put(offset, 4, value)?;
            outcome.frame = Some(NativeFrameWitness::Write {
                sp_before,
                sp_after: frame.sp,
                position: frame.sp + offset,
                width: 4,
                value,
            });
        }
        "xor ebx, ebx" => {
            r[RBX] = N(0);
            record_native_register(outcome, RBX, 32, r[RBX]);
            set_native_test(state, outcome, case, N(0), 32);
        }
        "cmp ebx, r15d" => {
            let left = low32(r[RBX]);
            let right = low32(r[R15]);
            set_native_compare(state, outcome, case, left, right, 32);
        }
        "mov rax, qword [r12 + 8]" => {
            let (value, access) = read_memory(memory, r[R12], up::TOTAL, 8)?;
            r[RAX] = value;
            record_native_register(outcome, RAX, 64, value);
            outcome.memory = Some(access);
        }
        "cmp rax, qword [r12]" => {
            let (value, access) = read_memory(memory, r[R12], up::BUDGET, 8)?;
            outcome.memory = Some(access);
            let left = r[RAX];
            set_native_compare(state, outcome, case, left, value, 64);
        }
        "cmp ebx, dword [rsp]" => {
            let value = frame.get(0, 4)?;
            outcome.frame = Some(NativeFrameWitness::Read {
                sp_before: frame.sp,
                sp_after: frame.sp,
                position: frame.sp,
                width: 4,
                value,
            });
            let left = low32(r[RBX]);
            set_native_compare(state, outcome, case, left, value, 32);
        }
        // SSE2 span selection in vector up_step. These are scalar x86
        // instructions around the vector callee call; the SSE2 data operations
        // themselves are replayed inside the nested composition checker.
        "mov eax, r15d" => {
            r[RAX] = low32(r[R15]);
            record_native_register(outcome, RAX, 32, r[RAX]);
        }
        "sub eax, ebx" if matches!(r[RAX], V(InputLen | OutputLen)) && r[RBX] == V(Processed) => {
            let V(var) = r[RAX] else { unreachable!() };
            r[RAX] = Term::Remaining(var);
            record_native_register(outcome, RAX, 32, r[RAX]);
            invalidate_native_flags(state, outcome);
        }
        "cmp eax, 16" => {
            let left = low32(r[RAX]);
            set_native_compare(state, outcome, case, left, N(LANES), 32);
        }
        "mov eax, dword [rsp]" => {
            let value = frame.get(0, 4)?;
            outcome.frame = Some(NativeFrameWitness::Read {
                sp_before: frame.sp,
                sp_after: frame.sp,
                position: frame.sp,
                width: 4,
                value,
            });
            r[RAX] = value;
            record_native_register(outcome, RAX, 32, value);
        }
        "movzx eax, byte [r12 + 16]" => {
            let (value, access) = read_memory(memory, r[R12], up::WIDTH, 1)?;
            r[RAX] = value;
            record_native_register(outcome, RAX, 32, value);
            outcome.memory = Some(access);
        }
        "sub eax, edx" if r[RAX] == V(Width) && r[RDX] == V(Col) => {
            r[RAX] = Term::Remaining(Width);
            record_native_register(outcome, RAX, 32, r[RAX]);
            invalidate_native_flags(state, outcome);
        }
        "mov rax, qword [r12]" => {
            let (value, access) = read_memory(memory, r[R12], up::BUDGET, 8)?;
            r[RAX] = value;
            record_native_register(outcome, RAX, 64, value);
            outcome.memory = Some(access);
        }
        "sub rax, qword [r12 + 8]"
            if r[RAX] == V(Budget) && memory.read(case, r[R12], up::TOTAL, 8)? == V(Total) =>
        {
            let (_value, access) = read_memory(memory, r[R12], up::TOTAL, 8)?;
            outcome.memory = Some(access);
            r[RAX] = Term::Remaining(Budget);
            record_native_register(outcome, RAX, 64, r[RAX]);
            invalidate_native_flags(state, outcome);
        }
        "cmp rax, 16" => {
            let left = r[RAX];
            set_native_compare(state, outcome, case, left, N(LANES), 64);
        }
        "mov ecx, 16" => {
            r[RCX] = N(LANES);
            record_native_register(outcome, RCX, 32, r[RCX]);
        }
        "add qword [r12 + 8], 16" => {
            let read = memory.read(case, r[R12], up::TOTAL, 8)?;
            let write = add(read, N(LANES), 64)?;
            memory.write(r[R12], up::TOTAL, 8, write)?;
            invalidate_native_flags(state, outcome);
            outcome.memory = Some(NativeMemoryWitness::ReadWrite {
                displacement: up::TOTAL,
                size: 8,
                read,
                write,
            });
        }
        "add eax, 16" => {
            r[RAX] = add(low32(r[RAX]), N(LANES), 32)?;
            record_native_register(outcome, RAX, 32, r[RAX]);
            invalidate_native_flags(state, outcome);
        }
        "add ebx, 16" => {
            r[RBX] = add(low32(r[RBX]), N(LANES), 32)?;
            record_native_register(outcome, RBX, 32, r[RBX]);
            invalidate_native_flags(state, outcome);
        }
        "lea rdi, [r14 + rbx]" => {
            r[RDI] = add(r[R14], r[RBX], 64)?;
            record_native_register(outcome, RDI, 64, r[RDI]);
        }
        "lea rsi, [r13 + rbx]" => {
            r[RSI] = add(r[R13], r[RBX], 64)?;
            record_native_register(outcome, RSI, 64, r[RSI]);
        }
        "movzx edx, byte [r12 + 17]" => {
            let (value, access) = read_memory(memory, r[R12], up::COLUMN, 1)?;
            r[RDX] = value;
            record_native_register(outcome, RDX, 32, value);
            outcome.memory = Some(access);
        }
        "lea rdx, [r12 + rdx + 24]" => {
            let value = add(add(r[R12], r[RDX], 64)?, N(up::PREVIOUS as u64), 64)?;
            r[RDX] = value;
            record_native_register(outcome, RDX, 64, value);
        }
        "mov ecx, 1" => {
            r[RCX] = N(1);
            record_native_register(outcome, RCX, 32, r[RCX]);
        }
        "inc qword [r12 + 8]" => {
            let read = memory.read(case, r[R12], up::TOTAL, 8)?;
            let write = add(read, N(1), 64)?;
            memory.write(r[R12], up::TOTAL, 8, write)?;
            invalidate_native_flags(state, outcome);
            outcome.memory = Some(NativeMemoryWitness::ReadWrite {
                displacement: up::TOTAL,
                size: 8,
                read,
                write,
            });
        }
        "movzx eax, byte [r12 + 17]" => {
            let (value, access) = read_memory(memory, r[R12], up::COLUMN, 1)?;
            r[RAX] = value;
            record_native_register(outcome, RAX, 32, value);
            outcome.memory = Some(access);
        }
        "inc eax" => {
            r[RAX] = add(low32(r[RAX]), N(1), 32)?;
            record_native_register(outcome, RAX, 32, r[RAX]);
            invalidate_native_flags(state, outcome);
        }
        "cmp al, byte [r12 + 16]" if r[RAX] == Plus(Col, case.span()) => {
            let (value, access) = read_memory(memory, r[R12], up::WIDTH, 1)?;
            outcome.memory = Some(access);
            let left = r[RAX];
            set_native_compare(state, outcome, case, left, value, 8);
        }
        "mov byte [r12 + 17], al" if r[RAX] == N(0) || r[RAX] == Plus(Col, case.span()) => {
            let value = r[RAX];
            require(
                byte_store_admitted(case, value),
                "column byte store outside the admitted byte-width stream values",
            )?;
            memory.write(r[R12], up::COLUMN, 1, value)?;
            outcome.memory = Some(NativeMemoryWitness::Write {
                displacement: up::COLUMN,
                size: 1,
                value,
            });
        }
        "inc ebx" => {
            r[RBX] = add(low32(r[RBX]), N(1), 32)?;
            record_native_register(outcome, RBX, 32, r[RBX]);
            invalidate_native_flags(state, outcome);
        }
        "cmp dword [rsp + 4], 0" => {
            let value = frame.get(4, 4)?;
            outcome.frame = Some(NativeFrameWitness::Read {
                sp_before: frame.sp,
                sp_after: frame.sp,
                position: frame.sp + 4,
                width: 4,
                value,
            });
            set_native_compare(state, outcome, case, value, N(0), 32);
        }
        "cmp byte [r12 + 17], 0" => {
            let (value, access) = read_memory(memory, r[R12], up::COLUMN, 1)?;
            outcome.memory = Some(access);
            set_native_compare(state, outcome, case, value, N(0), 8);
        }
        "mov byte [r12 + 18], 1" | "mov byte [r12 + 18], 2" | "mov byte [rdi + 18], 2" => {
            let (base, value) = match op {
                "mov byte [r12 + 18], 1" => (r[R12], N(1)),
                "mov byte [r12 + 18], 2" => (r[R12], N(2)),
                _ => (r[RDI], N(2)),
            };
            memory.write(base, up::PHASE, 1, value)?;
            outcome.memory = Some(NativeMemoryWitness::Write {
                displacement: up::PHASE,
                size: 1,
                value,
            });
        }
        "imul ebx, ebx, 65792" if r[RBX] == V(Processed) => {
            r[RBX] = Term::Counts;
            record_native_register(outcome, RBX, 32, r[RBX]);
            invalidate_native_flags(state, outcome);
        }
        "add eax, ebx" => {
            r[RAX] = add(low32(r[RAX]), low32(r[RBX]), 32)?;
            record_native_register(outcome, RAX, 32, r[RAX]);
            invalidate_native_flags(state, outcome);
        }
        "mov qword [rdi], rax" => {
            memory.write(r[RDI], 0, 8, r[RAX])?;
            outcome.memory = Some(NativeMemoryWitness::Write {
                displacement: 0,
                size: 8,
                value: r[RAX],
            });
        }
        "mov qword [rdi + 16], rsi" => {
            memory.write(r[RDI], 16, 8, r[RSI])?;
            outcome.memory = Some(NativeMemoryWitness::Write {
                displacement: 16,
                size: 8,
                value: r[RSI],
            });
        }
        _ => {
            if let Some(reg) = op.strip_prefix("push ").and_then(saved_register) {
                let sp_before = frame.sp;
                let value = r[reg];
                frame.move_sp(-8)?;
                frame.put(0, 8, value)?;
                outcome.frame = Some(NativeFrameWitness::Push {
                    sp_before,
                    sp_after: frame.sp,
                    position: frame.sp,
                    width: 8,
                    value,
                });
            } else if let Some(reg) = op.strip_prefix("pop ").and_then(saved_register) {
                let sp_before = frame.sp;
                let position = frame.sp;
                let value = frame.get(0, 8)?;
                r[reg] = value;
                record_native_register(outcome, reg, 64, value);
                frame.move_sp(8)?;
                outcome.frame = Some(NativeFrameWitness::Pop {
                    sp_before,
                    sp_after: frame.sp,
                    position,
                    width: 8,
                    value,
                });
            } else if let Some(off) = op
                .strip_prefix("mov qword [rdi + ")
                .and_then(|rest| rest.strip_suffix("], rax"))
                .and_then(|token| token.parse::<usize>().ok())
            {
                memory.write(r[RDI], off, 8, r[RAX])?;
                outcome.memory = Some(NativeMemoryWitness::Write {
                    displacement: off,
                    size: 8,
                    value: r[RAX],
                });
            } else {
                return Err(format!(
                    "instruction is outside the native stream witness slice: {op}"
                ));
            }
        }
    }
    Ok(())
}

fn native_branch_condition(branch: native::Branch) -> NativeBranchCondition {
    match branch {
        native::Branch::Zero => NativeBranchCondition::Zero,
        native::Branch::Nonzero => NativeBranchCondition::Nonzero,
        native::Branch::Above => NativeBranchCondition::Above,
        native::Branch::AboveEqual => NativeBranchCondition::AboveEqual,
        native::Branch::Below => NativeBranchCondition::Below,
        native::Branch::Always => NativeBranchCondition::Always,
    }
}

fn check_native_branch(
    state: &NativeValidationState,
    outcome: &mut NativeInstructionOutcome,
    case: Case,
    condition: NativeBranchCondition,
    target: usize,
    offsets: &[usize],
) -> Answer<()> {
    let flags = state.flags;
    let taken = match condition {
        NativeBranchCondition::Zero => flag_eq(case, flags)?,
        NativeBranchCondition::Nonzero => !flag_eq(case, flags)?,
        NativeBranchCondition::Above => match flags {
            Some(Flags::Compare { left, right, width }) => {
                check_flag_width(width)?;
                case.above(left, right)?
            }
            _ => return Err("unsigned jump has no comparison".into()),
        },
        NativeBranchCondition::AboveEqual => match flags {
            Some(Flags::Compare { left, right, width }) => {
                check_flag_width(width)?;
                !case.below(left, right)?
            }
            _ => return Err("unsigned jump has no comparison".into()),
        },
        NativeBranchCondition::Below => match flags {
            Some(Flags::Compare { left, right, width }) => {
                check_flag_width(width)?;
                case.below(left, right)?
            }
            _ => return Err("unsigned jump has no comparison".into()),
        },
        NativeBranchCondition::Always => true,
    };
    native_pc(offsets, target)?;
    outcome.branch = Some(NativeBranchWitness { condition, taken });
    if taken {
        outcome.next_offset = Some(target);
    }
    Ok(())
}

/// Execute one decoded native instruction for witness checking. Evidence `pc`
/// values are ordinals in the sorted decoded key vector; execution itself uses
/// the independent byte keys of `native::Code`.
fn check_native_instruction(
    at: usize,
    op: &native::Op,
    sequential: usize,
    state: &mut NativeValidationState,
    case: Case,
    offsets: &[usize],
    commit_entries: Option<NativeCommitEntries<'_>>,
) -> Answer<NativeInstructionOutcome> {
    use native::Op::*;
    let mut outcome = NativeInstructionOutcome::sequential(sequential);
    match *op {
        Imm(native::Reg::A, value) => {
            state.regs[RAX] = N(u64::from(value));
            record_native_register(&mut outcome, RAX, 32, state.regs[RAX]);
        }
        Test(native::Reg::N) => {
            let value = state.regs[RDX];
            set_native_test(state, &mut outcome, case, value, 64);
        }
        Jump(equal, target) => {
            let condition = if equal {
                NativeBranchCondition::Zero
            } else {
                NativeBranchCondition::Nonzero
            };
            check_native_branch(state, &mut outcome, case, condition, target, offsets)?;
        }
        NearJump(branch, target) => {
            let condition = native_branch_condition(branch);
            check_native_branch(state, &mut outcome, case, condition, target, offsets)?;
        }
        Ret => {
            require(
                state.frame.sp == 0
                    && SAVED
                        .into_iter()
                        .all(|reg| state.regs[reg] == Term::Saved(reg)),
                "return changes the stack pointer or a callee-saved register",
            )?;
            outcome.returned = Some(low32(state.regs[RAX]));
            outcome.next_offset = None;
        }
        Nop => {}
        Stream(op) => check_native_stream_instruction(op, state, &mut outcome, case)?,
        Call(target) => {
            require(
                case.role == Role::UpStep && case.loop_body,
                "up_commit call outside the native stream loop backedge",
            )?;
            let entries = commit_entries
                .ok_or("up_commit call lacks its independently decoded callee chain")?;
            let expected_target = entries
                .up_commit
                .first_key_value()
                .map(|(&offset, _)| offset)
                .ok_or("up_commit call lacks its independently decoded callee entry")?;
            require(
                target == expected_target,
                format!("call at byte {at} does not target the exact up_commit entry"),
            )?;
            require(
                sequential == at + 5,
                format!("up_commit call at byte {at} does not return to the next byte"),
            )?;
            require(
                (8 + state.frame.sp) % 16 == 0,
                "SysV stack alignment at up_commit",
            )?;
            require(
                state.frame.canonical_loop(),
                "up_commit call lacks the canonical private stream frame",
            )?;
            let args = [
                state.regs[RDI],
                state.regs[RSI],
                state.regs[RDX],
                state.regs[RCX],
            ];
            state.effect.commit(case, at, &args)?;
            let callee_saved = SAVED
                .into_iter()
                .map(|register| NativeRegisterValueWitness {
                    register: native_register(register),
                    value: state.regs[register],
                })
                .collect();
            // Inline-expand the exact up_commit/up_span/copy chain from the
            // independently decoded artifact. Scalar spans use the scalar
            // checker; vector spans use the separate SSE2 lane-wise checker and
            // never reuse scalar composition evidence. Volatile registers and
            // flags remain unavailable after the call because the nested chain
            // may use them arbitrarily within that proof.
            outcome.callee = Some(if case.vector {
                check_vector_native_commit_composition(
                    entries,
                    &args,
                    state.frame.sp,
                    callee_saved,
                )?
            } else {
                check_native_commit_composition(entries, &args, state.frame.sp, callee_saved)?
            });
            for register in VOLATILE {
                state.regs[register] = Term::Unset;
            }
            invalidate_native_flags(state, &mut outcome);
        }
        _ => {
            return Err("instruction outside the native stream witness checker".into());
        }
    }
    outcome.registers.sort_by_key(|write| write.register);
    require(
        outcome
            .registers
            .windows(2)
            .all(|pair| pair[0].register != pair[1].register),
        "instruction writes the same native register twice",
    )?;
    Ok(outcome)
}

fn validate_native_writes(
    witness: &SymbolicNativeTransitionWitness,
    effect: &Effect,
) -> Answer<()> {
    require(
        witness
            .writes
            .windows(2)
            .all(|pair| (pair[0].offset, pair[0].size) < (pair[1].offset, pair[1].size)),
        "final workspace writes are not in canonical slot order",
    )?;
    require(
        witness.writes == canonical_native_writes(effect),
        "final workspace writes differ from the validated memory effects",
    )
}

/// Generate an untrusted native witness with the small-step checker. The
/// legacy `run_native`/`execute_native` oracle remains the concrete model;
/// evidence validation independently replays this small-step transition
/// relation rather than trusting this generated trace.
fn run_native_witnessed(
    body: &native::Code,
    header: Option<usize>,
    case: Case,
    fuel: usize,
    commit_entries: Option<NativeCommitEntries<'_>>,
) -> Result<Path, Fault> {
    let entry = if case.loop_body {
        header.unwrap()
    } else {
        *body.first_key_value().unwrap().0
    };
    let offsets: Vec<usize> = body.keys().copied().collect();
    native_pc(&offsets, entry).map_err(|reason| Fault {
        at: entry,
        reason,
        exhausted: false,
    })?;
    let mut state = initial_native_validation_state(case, entry);
    let mut witness_steps = Vec::new();
    for tick in 0..fuel {
        let here = state.pc;
        let generated = (|| -> Answer<(Option<NativeStepWitness<Term>>, Option<Stop>)> {
            if Some(state.pc) == header && (!case.loop_body || tick > 0) {
                validate_native_header_state(case, &state)?;
                return Ok((None, Some(Stop::Header)));
            }
            let Some((op, sequential)) = body.get(&state.pc) else {
                return Err("native program counter outside entry".into());
            };
            let outcome = check_native_instruction(
                state.pc,
                op,
                *sequential,
                &mut state,
                case,
                &offsets,
                commit_entries,
            )?;
            let step = NativeStepWitness {
                branch: outcome.branch,
                registers: outcome.registers,
                flags: outcome.flags,
                memory: outcome.memory,
                frame: outcome.frame,
                callee: outcome.callee.clone(),
            };
            if let Some(result) = outcome.returned {
                return Ok((Some(step), Some(Stop::Returned(result))));
            }
            state.pc = outcome
                .next_offset
                .ok_or("nonterminal native step lacks a successor")?;
            Ok((Some(step), None))
        })()
        .map_err(|reason| Fault {
            at: here,
            reason,
            exhausted: false,
        })?;
        if let Some(step) = generated.0 {
            witness_steps.push(step);
        }
        if let Some(stop) = generated.1 {
            let terminal = match stop {
                Stop::Returned(result) => NativeTerminalWitness::Returned {
                    result,
                    frame: native_frame_shape(&state.frame),
                    callee_saved: native_callee_saved(&state.regs),
                },
                Stop::Header => NativeTerminalWitness::LoopHeader {
                    frame: native_frame_shape(&state.frame),
                    registers: native_loop_registers(&state.regs),
                },
            };
            let witness = finish_native_witness(witness_steps, terminal, &state.effect);
            return Ok(Path {
                stop,
                effect: state.effect,
                at: here,
                witness: Some(GeneratedStreamWitness::Native(witness)),
            });
        }
    }
    Err(Fault {
        at: state.pc,
        reason: "live proof path reached fuel limit".into(),
        exhausted: true,
    })
}

/// Validate one explicit native stream transition witness against
/// this independently decoded artifact. Witness fields are never
/// authoritative: every transition and terminal fact must agree with the
/// small-step checker output and with the fixed stream contract.
fn validate_native_path(
    body: &native::Code,
    header: Option<usize>,
    case: Case,
    witness: &SymbolicNativeTransitionWitness,
    commit_entries: Option<NativeCommitEntries<'_>>,
) -> Answer<ValidatedNativeTransition> {
    let entry = if case.loop_body {
        header.ok_or("loop-body witness lacks its decoded loop header")?
    } else {
        *body
            .first_key_value()
            .ok_or("decoded native entry is empty")?
            .0
    };
    let offsets: Vec<usize> = body.keys().copied().collect();
    native_pc(&offsets, entry)?;
    let mut state = initial_native_validation_state(case, entry);
    let mut returned = None;
    for (index, step) in witness.steps.iter().enumerate() {
        if Some(state.pc) == header && (!case.loop_body || index > 0) {
            return Err("witness continues after reaching the terminal loop header".into());
        }
        native_pc(&offsets, state.pc)?;
        validate_native_register_writes(&step.registers)
            .map_err(|reason| format!("witness step {index}: {reason}"))?;
        let Some((op, sequential)) = body.get(&state.pc) else {
            return Err("witness program counter is outside the decoded instruction vector".into());
        };
        let instruction_offset = state.pc;
        let outcome = check_native_instruction(
            state.pc,
            op,
            *sequential,
            &mut state,
            case,
            &offsets,
            commit_entries,
        )
        .map_err(|reason| format!("witness step {index} at byte {instruction_offset}: {reason}"))?;
        require(
            step.branch == outcome.branch,
            format!("witness step {index} has the wrong branch outcome"),
        )?;
        require(
            step.registers == outcome.registers,
            format!("witness step {index} has the wrong register writes"),
        )?;
        require(
            step.flags == outcome.flags,
            format!("witness step {index} has the wrong flags provenance"),
        )?;
        require(
            step.memory == outcome.memory,
            format!("witness step {index} has the wrong workspace memory access"),
        )?;
        require(
            step.frame == outcome.frame,
            format!("witness step {index} has the wrong stack frame transition"),
        )?;
        require(
            step.callee == outcome.callee,
            format!("witness step {index} has the wrong up_commit composition evidence"),
        )?;
        if let Some(result) = outcome.returned {
            require(
                index + 1 == witness.steps.len(),
                "witness has instructions after terminal return",
            )?;
            returned = Some((result, instruction_offset));
        } else {
            state.pc = outcome
                .next_offset
                .ok_or("nonterminal witness step lacks a successor program counter")?;
        }
    }

    let (stop, terminal_offset) = match &witness.terminal {
        NativeTerminalWitness::Returned {
            result,
            frame,
            callee_saved,
        } => {
            let Some((actual, actual_offset)) = returned else {
                return Err(
                    "witness terminal claims a return that the path does not execute".into(),
                );
            };
            require(
                *result == actual,
                "terminal result packing differs from the validated return value",
            )?;
            validate_native_frame_shape(frame)?;
            validate_native_register_values(callee_saved)?;
            require(
                frame == &native_frame_shape(&state.frame),
                "return terminal frame differs from the validated empty frame",
            )?;
            require(
                callee_saved == &native_callee_saved(&state.regs),
                "return terminal callee-saved registers differ from the validated restoration",
            )?;
            (Stop::Returned(actual), actual_offset)
        }
        NativeTerminalWitness::LoopHeader { frame, registers } => {
            require(
                returned.is_none(),
                "loop-header terminal follows an executed return",
            )?;
            require(
                !case.loop_body || !witness.steps.is_empty(),
                "loop-body witness stops at its entry without executing an iteration",
            )?;
            require(
                Some(state.pc) == header,
                "witness path does not end at the decoded loop header",
            )?;
            validate_native_header_state(case, &state)?;
            validate_native_frame_shape(frame)?;
            validate_native_register_values(registers)?;
            require(
                frame == &native_frame_shape(&state.frame),
                "loop-header terminal frame differs from the canonical frame",
            )?;
            require(
                registers == &native_loop_registers(&state.regs),
                "loop-header terminal registers differ from the inductive machine state",
            )?;
            (Stop::Header, state.pc)
        }
    };
    validate_native_writes(witness, &state.effect)?;
    let path = Path {
        stop,
        effect: state.effect,
        at: terminal_offset,
        witness: None,
    };
    check_path(case.lemma(), case, &path)?;
    Ok(ValidatedNativeTransition {
        terminal_offset,
        callee_offset: path.effect.call,
    })
}

/// Public entry point used only by evidence validation. The structural goal
/// and decoded entry shape are regenerated independently before replay.
pub fn validate_native_transition(
    program: &Program,
    role: Role,
    lemma: Lemma,
    case_bits: u16,
    terms: &[Term],
    compact_witness: &CompactNativeTransitionWitness,
) -> Answer<ValidatedNativeTransition> {
    let Program::Native(entries) = program else {
        return Err("checked native transition witness applied to a non-native artifact".into());
    };
    let (goal, entry) = structural_goal_entry(program, role, lemma, case_bits)?;
    require(
        machine_checked_native_goal(program, goal),
        format!("{lemma:?} case {case_bits} is outside the machine-checked native slice"),
    )?;
    let GoalShape::Transition { loop_body, vector } = goal.shape else {
        return Err("native witness goal is not a transition".into());
    };
    let case = Case {
        mask: case_bits,
        role,
        loop_body,
        vector,
    };
    require(
        entry.header_pc.is_some() == (role == Role::UpStep),
        "decoded stream entry shape is inconsistent with its role",
    )?;
    let witness = resolve_native_witness(compact_witness, terms)?;
    let body = entries
        .get(&role)
        .ok_or("decoded artifact lacks the witness stream entry")?;
    validate_native_path(
        body,
        entry.header_pc,
        case,
        &witness,
        native_commit_entries(entries),
    )
}

/// Facts obtained while validating one structural goal. For transitions these
/// are execution-derived path facts; the rank check has no machine path and
/// uses the statically scanned entry offset. These witness details fill the
/// legacy obligation location fields and remain separate from `StreamGoal`.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub struct PathFact {
    pub terminal_offset: usize,
    pub callee_offset: Option<usize>,
}

/// Result of the legacy proof-search oracle for one structural goal. The
/// optional witness is an untrusted generation hint only; evidence checking
/// independently replays it against the decoded artifact.
#[derive(Debug, Clone)]
pub struct ProvenStreamPath {
    pub fact: PathFact,
    pub witness: Option<GeneratedStreamWitness>,
}

fn check_path(expected: Lemma, case: Case, path: &Path) -> Answer<()> {
    require(
        expected == case.lemma(),
        "structural stream goal does not match its case bits",
    )?;
    if let Some((result, writes)) = fixed_result(case) {
        require(
            path.stop == Stop::Returned(result)
                && path.effect.writes == writes
                && path.effect.call.is_none(),
            format!(
                "return, workspace bytes or buffer effects differ from the contract in case {}",
                case.mask
            ),
        )
    } else if case.loop_body {
        let column = case.next_column();
        require(
            path.stop == Stop::Header
                && path.effect.call.is_some()
                && path.effect.writes
                    == BTreeMap::from([
                        ((up::TOTAL, 8), Plus(Total, case.span())),
                        ((up::COLUMN, 1), column),
                    ]),
            format!(
                "span backedge does not preserve the stream recurrence in case {}",
                case.mask
            ),
        )
    } else {
        require(
            path.stop == Stop::Header && path.effect == Effect::empty(),
            "entry did not establish the initial loop state",
        )
    }
}

/// Validate the explicit target-independent stream rank certificate. The
/// obligation is not a machine path: it is the arithmetic lemma that a uniform
/// span backedge consumes the certificate span, decreases
/// `input_len - processed`, and restores the column modulo width. Validation
/// first requires the canonical measure, invariant, guards, recurrence and
/// frame to be stated explicitly in the evidence, then independently
/// enumerates the finite bounded cases. The artifact-specific span inventory
/// is supplied separately from regenerated obligations; it must be exactly the
/// one uniform span to which this certificate applies.
///
/// The two non-finite arithmetic facts are primitive rules of this narrow
/// calculus: strict no-wrap u64 increment (when the applicable backedge guard
/// leaves at least `span` remaining, `t <= b` implies `t + span <= b` without
/// a carry) and successor modulo congruence (`c = t mod w` implies
/// `(t + span) mod w = (c + span) mod w`). They are named by the certificate
/// recurrence rather than being hidden in an unlabelled oracle. Termination
/// arithmetic is kept out of the machine-transition witnesses.
pub fn validate_stream_rank(witness: &StreamRankWitness, expected_spans: &[u8]) -> Answer<()> {
    require(
        matches!(witness.span, 1 | 16),
        "stream rank span is outside the admitted span rules",
    )?;
    require(
        expected_spans == [witness.span],
        "stream rank requires exactly the uniform backedge span inventory named by its certificate",
    )?;
    require(
        witness == &stream_rank_certificate(witness.span)?,
        "stream rank certificate differs from the canonical measure, invariant, guards or recurrence for its span",
    )?;

    let span = usize::from(witness.span);
    let mut strict_cases = 0usize;
    for input_len in 0..=CAP {
        for output_len in 0..=CAP {
            for processed in 0..=input_len.min(output_len) {
                if processed + span <= input_len.min(output_len) {
                    strict_cases += 1;
                    require(
                        input_len - (processed + span) < input_len - processed
                            && output_len - (processed + span) < output_len - processed,
                        "stream backedge does not decrease the bounded rank",
                    )?;
                }
            }
        }
    }
    let expected_strict_cases = match witness.span {
        1 => 89_440,
        16 => 40_425,
        _ => unreachable!("admitted span rules are exhaustive"),
    };
    require(
        strict_cases == expected_strict_cases,
        "wrong stream rank finite case count",
    )?;

    let mut column_cases = 0usize;
    for width in 1..=CAP {
        for col in 0..width {
            column_cases += 1;
            // Iterate the primitive successor congruence rather than using
            // one target-specific wrap rule. This also covers a 16-byte span
            // when the row width is smaller than that span.
            let mut next = col;
            for _ in 0..span {
                next = if next + 1 == width { 0 } else { next + 1 };
            }
            require(
                next < width && next == (col + span) % width,
                "stream backedge does not preserve the column recurrence",
            )?;
        }
    }
    require(
        column_cases == 2_080,
        "wrong stream column finite case count",
    )
}

/// Validate the complete canonical rank-certificate inventory. Every
/// structural backedge span must be covered by exactly one explicit uniform
/// certificate in the inventory's own sorted order; in particular a mixed
/// SSE2 stream cannot reuse only the scalar certificate or only the wide one.
pub fn validate_stream_rank_inventory(
    witnesses: &[StreamRankWitness],
    expected_spans: &[u8],
) -> Answer<()> {
    require(
        witnesses.len() == expected_spans.len(),
        "stream rank certificate count differs from the structural span inventory",
    )?;
    for (witness, span) in witnesses.iter().zip(expected_spans.iter().copied()) {
        require(
            witness.span == span,
            "stream rank certificates are not in canonical structural span order",
        )?;
        validate_stream_rank(witness, &[span])?;
    }
    Ok(())
}

fn diagnostic(role: Role, fault: Fault) -> Diagnostic {
    Diagnostic {
        status: if fault.exhausted {
            Status::Unknown
        } else {
            Status::Unsupported
        },
        obligation: if fault.exhausted {
            "up-stream-termination"
        } else {
            "up-stream-transition"
        }
        .into(),
        entry: Some(role),
        offset: Some(fault.at),
        length: None,
        message: fault.reason,
    }
}

fn loop_entry(program: &Program, role: Role) -> Result<(Option<usize>, usize), Diagnostic> {
    let missing = || Diagnostic::error(Status::Unsupported, "stream-entry", "missing stream entry");
    let (header, at) = match program {
        Program::Native(entries) => {
            let code = entries.get(&role).ok_or_else(missing)?;
            let targets: Vec<_> = code
                .iter()
                .filter_map(|(&at, (op, _))| match op {
                    native::Op::NearJump(_, to) | native::Op::Jump(_, to) if *to <= at => Some(*to),
                    _ => None,
                })
                .collect();
            (
                (*targets.first().unwrap_or(&0), targets.len()),
                *code.first_key_value().ok_or_else(missing)?.0,
            )
        }
        Program::Wasm(entries) => {
            let code = entries.get(&role).ok_or_else(missing)?;
            let targets: Vec<_> = code
                .iter()
                .filter_map(|instruction| match instruction.op {
                    wasm::Op::BrIf(to) => Some(to),
                    _ => None,
                })
                .collect();
            (
                (*targets.first().unwrap_or(&0), targets.len()),
                code.first().ok_or_else(missing)?.offset,
            )
        }
    };
    if header.1 != usize::from(role == Role::UpStep) {
        return Err(diagnostic(
            role,
            Fault {
                at,
                reason: "expected exactly one inductive loop in up_step".into(),
                exhausted: false,
            },
        ));
    }
    let header = (role == Role::UpStep).then_some(header.0);

    Ok((header, at))
}

fn run_case(
    program: &Program,
    header: Option<usize>,
    case: Case,
    fuel: usize,
    collect_witness: bool,
) -> Result<Path, Diagnostic> {
    let role = case.role;
    match program {
        Program::Native(entries) if collect_witness => run_native_witnessed(
            &entries[&role],
            header,
            case,
            fuel,
            native_commit_entries(entries),
        ),
        Program::Native(entries) => run_native(&entries[&role], header, case, fuel),
        Program::Wasm(entries) => run_wasm(&entries[&role], header, case, fuel, collect_witness),
    }
    .map_err(|fault| diagnostic(role, fault))
}

fn vector_stream(program: &Program) -> bool {
    matches!(program, Program::Native(entries) if entries.get(&Role::UpSpan)
        .is_some_and(|code| code.values().any(|(op, _)| *op == native::Op::VectorStore)))
}

fn machine_checked_wasm_goal(program: &Program, goal: StreamGoal) -> bool {
    matches!(program, Program::Wasm(_))
        && matches!(goal.shape, GoalShape::Transition { vector: false, .. })
        && matches!(
            goal.lemma,
            Lemma::Requirements
                | Lemma::InitCases
                | Lemma::ResetEstablishes
                | Lemma::StepEntry
                | Lemma::StepExit
                | Lemma::StepBackedge
        )
}

fn machine_checked_native_goal(program: &Program, goal: StreamGoal) -> bool {
    matches!(program, Program::Native(_))
        && matches!(goal.shape, GoalShape::Transition { .. })
        && matches!(
            goal.lemma,
            Lemma::Requirements
                | Lemma::InitCases
                | Lemma::ResetEstablishes
                | Lemma::StepEntry
                | Lemma::StepExit
                | Lemma::StepBackedge
        )
}

fn structural_goal_entry(
    program: &Program,
    role: Role,
    lemma: Lemma,
    case: u16,
) -> Answer<(StreamGoal, StreamEntry)> {
    let enumeration = enumerate_goals(program).map_err(|diagnostic| diagnostic.message)?;
    let goal = *enumeration
        .goals()
        .iter()
        .find(|goal| goal.role == role && goal.lemma == lemma && goal.case == case)
        .ok_or_else(|| format!("no structural {role:?} stream goal for {lemma:?} case {case}"))?;
    let entry =
        enumeration.entries.get(&role).copied().ok_or_else(|| {
            format!("structural {role:?} stream goal lacks its decoded entry shape")
        })?;
    Ok((goal, entry))
}

/// Classify a structurally existing stream fact for evidence v19. The
/// machine-checked slices are scalar core-Wasm transitions, scalar and SSE2
/// x86-64 native transitions, and target-independent arithmetic rank
/// certificates for the exact scalar `[1]` or mixed `[1,16]` span inventories.
pub fn transition_evidence_kind(
    program: &Program,
    role: Role,
    lemma: Lemma,
    case: u16,
) -> Answer<TransitionEvidenceKind> {
    let (goal, _) = structural_goal_entry(program, role, lemma, case)?;
    Ok(match goal.shape {
        GoalShape::Rank => TransitionEvidenceKind::CheckedStreamRank,
        GoalShape::Transition { .. } if machine_checked_native_goal(program, goal) => {
            TransitionEvidenceKind::CheckedNativeTransition
        }
        GoalShape::Transition { .. } if machine_checked_wasm_goal(program, goal) => {
            TransitionEvidenceKind::CheckedWasmScalarTerminal
        }
        GoalShape::Transition { .. } if goal.lemma == Lemma::StepBackedge => {
            TransitionEvidenceKind::Assumed(
                LegacyTransitionReason::StepBackedgeOutsideMachineCheckedSlice,
            )
        }
        GoalShape::Transition { .. } => TransitionEvidenceKind::Assumed(
            LegacyTransitionReason::TargetOutsideMachineCheckedSlice,
        ),
    })
}

/// Enumerate every structural stream goal before any proof search. Apart from
/// the static loop/vector scan in `loop_entry` and `vector_stream`, this uses
/// only the closed case coding above; in particular it never calls `run_case`,
/// `run_wasm`, `run_native`, `check_path`, or `rank`.
pub fn enumerate_goals(program: &Program) -> Result<StreamGoalEnumeration, Diagnostic> {
    let has_stream = match program {
        Program::Native(entries) => entries.contains_key(&Role::UpRequirements),
        Program::Wasm(entries) => entries.contains_key(&Role::UpRequirements),
    };
    if !has_stream {
        return Ok(StreamGoalEnumeration::empty());
    }
    let vector = vector_stream(program);
    let mut entries = BTreeMap::new();
    let mut goals = Vec::new();
    for role in [
        Role::UpRequirements,
        Role::UpInit,
        Role::UpReset,
        Role::UpStep,
    ] {
        let (header_pc, entry_offset) = loop_entry(program, role)?;
        entries.insert(
            role,
            StreamEntry {
                header_pc,
                entry_offset,
            },
        );
        let masks = match role {
            Role::UpInit => 4,
            Role::UpStep => 8,
            _ => 1,
        };
        for mask in 0..masks {
            goals.push(StreamGoal::transition(role, false, vector, mask));
        }
        if role == Role::UpStep {
            let loop_masks = if vector { 1024 } else { 64 };
            for mask in 0..loop_masks {
                goals.push(StreamGoal::transition(role, true, vector, mask));
            }
            goals.push(StreamGoal::rank());
        }
    }
    Ok(StreamGoalEnumeration { entries, goals })
}

/// Check the structurally enumerated goals. Machine execution can confirm or
/// refute a goal and can produce path facts, but it cannot create, reorder, or
/// delete the goal identities supplied by `enumerate_goals`.
pub fn prove_goals(
    program: &Program,
    enumeration: &StreamGoalEnumeration,
    fuel: usize,
) -> Result<Vec<ProvenStreamPath>, Diagnostic> {
    let mut paths = Vec::with_capacity(enumeration.goals().len());
    for &goal in enumeration.goals() {
        match goal.shape {
            GoalShape::Transition { loop_body, vector } => {
                let case = Case {
                    mask: goal.case,
                    role: goal.role,
                    loop_body,
                    vector,
                };
                let entry = enumeration.entries.get(&goal.role).ok_or_else(|| {
                    Diagnostic::error(
                        Status::Error,
                        "stream-proof",
                        "structural stream goal lacks its entry shape",
                    )
                })?;
                let collect_witness = machine_checked_wasm_goal(program, goal)
                    || machine_checked_native_goal(program, goal);
                let path = run_case(program, entry.header_pc, case, fuel, collect_witness)?;
                check_path(goal.lemma, case, &path).map_err(|reason| {
                    diagnostic(
                        goal.role,
                        Fault {
                            at: path.at,
                            reason,
                            exhausted: false,
                        },
                    )
                })?;
                if goal.callee_length().is_some() != path.effect.call.is_some() {
                    return Err(diagnostic(
                        goal.role,
                        Fault {
                            at: path.at,
                            reason: "structural callee obligation disagrees with the checked path"
                                .into(),
                            exhausted: false,
                        },
                    ));
                }
                paths.push(ProvenStreamPath {
                    fact: PathFact {
                        terminal_offset: path.at,
                        callee_offset: path.effect.call,
                    },
                    witness: path.witness.clone(),
                });
            }
            GoalShape::Rank => {
                let entry = enumeration.entries.get(&Role::UpStep).ok_or_else(|| {
                    Diagnostic::error(
                        Status::Error,
                        "stream-proof",
                        "rank goal lacks the up_step entry shape",
                    )
                })?;
                paths.push(ProvenStreamPath {
                    fact: PathFact {
                        terminal_offset: entry.entry_offset,
                        callee_offset: None,
                    },
                    witness: None,
                });
            }
        }
    }
    Ok(paths)
}

struct View<'a> {
    width: u64,
    rows: u64,
    workspace: &'a [u8; up::WORKSPACE_SIZE],
    processed: usize,
}

impl View<'_> {
    fn value(&self, term: Term) -> Answer<u64> {
        Ok(match term {
            N(value) => value,
            V(Width) => self.width,
            V(Rows) => self.rows,
            Term::BudgetProduct => self.width.checked_mul(self.rows).ok_or("budget overflow")?,
            Plus(Total, n @ (1 | 16)) => workspace_word(self.workspace, up::TOTAL)
                .checked_add(n as u64)
                .ok_or("total overflow")?,
            Plus(Col, n @ (1 | 16)) => u64::from(self.workspace[up::COLUMN]) + n as u64,
            Term::Reply(code) => self.processed as u64 * COUNT_FACTOR + u64::from(code),
            _ => return Err(format!("unresolved model value {term:?}")),
        })
    }

    fn evaluate(&self, effect: &Effect) -> Answer<[u8; up::WORKSPACE_SIZE]> {
        let mut result = *self.workspace;
        for (&(offset, size), &term) in &effect.writes {
            let bytes = self.value(term)?.to_le_bytes();
            result[offset..offset + size].copy_from_slice(&bytes[..size]);
        }
        Ok(result)
    }
}

fn workspace_word(bytes: &[u8; up::WORKSPACE_SIZE], offset: usize) -> u64 {
    u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap())
}

fn model_path(program: &Program, header: Option<usize>, case: Case) -> Answer<Path> {
    let path = run_case(program, header, case, crate::common::FUEL, false)
        .map_err(|fault| format!("{}: {}", case.role.name(), fault.message))?;
    check_path(case.lemma(), case, &path)?;
    Ok(path)
}

fn mark(bit: usize, value: bool) -> u16 {
    u16::from(value) << bit
}

pub fn model(program: &Program, operations: Vec<up::Operation>) -> Answer<serde_json::Value> {
    use serde_json::json;
    let header = loop_entry(program, Role::UpStep).map_err(|d| d.message)?.0;
    let requirements = model_path(
        program,
        None,
        Case {
            role: Role::UpRequirements,
            mask: 0,
            loop_body: false,
            vector: false,
        },
    )?;
    let Stop::Returned(N(layout)) = requirements.stop else {
        return Err("missing requirements result".into());
    };
    let mut workspace = [0xa5; up::WORKSPACE_SIZE];
    let mut initialized = false;
    let mut observations = Vec::with_capacity(operations.len());
    for operation in operations {
        let mut output = None;
        let code = match operation {
            up::Operation::Init { width, max_rows } => {
                require(
                    u32::try_from(width).is_ok(),
                    "width does not fit the target ABI",
                )?;
                let case = Case {
                    role: Role::UpInit,
                    loop_body: false,
                    vector: false,
                    mask: mark(0, !(1..=MAX).contains(&width))
                        | mark(1, width.checked_mul(max_rows).is_none()),
                };
                let path = model_path(program, None, case)?;
                let Stop::Returned(result) = path.stop else {
                    return Err("init did not return".into());
                };
                let view = View {
                    width,
                    rows: max_rows,
                    workspace: &workspace,
                    processed: 0,
                };
                let code = view.value(result)?;
                workspace = view.evaluate(&path.effect)?;
                initialized |= code == 0;
                code
            }
            up::Operation::Reset => {
                require(
                    initialized,
                    "reset requires a successfully initialized workspace",
                )?;
                let path = model_path(
                    program,
                    None,
                    Case {
                        role: Role::UpReset,
                        mask: 0,
                        loop_body: false,
                        vector: false,
                    },
                )?;
                let Stop::Returned(result) = path.stop else {
                    return Err("reset did not return".into());
                };
                let view = View {
                    width: u64::from(workspace[up::WIDTH]),
                    rows: 0,
                    workspace: &workspace,
                    processed: 0,
                };
                let code = view.value(result)?;
                workspace = view.evaluate(&path.effect)?;
                code
            }
            up::Operation::Step {
                input,
                output: mut bytes,
                final_input,
            } => {
                require(
                    initialized,
                    "step requires a successfully initialized workspace",
                )?;
                let code = model_step(
                    program,
                    header,
                    &mut workspace,
                    &input,
                    &mut bytes,
                    final_input,
                )?;
                output = Some(bytes);
                code
            }
        };
        let statuses = ["ok", "need_input", "need_output", "done", "error"];
        let errors = [
            None,
            Some("invalid_state"),
            Some("invalid_argument"),
            Some("truncated_row"),
            Some("limit_reached"),
        ];
        let mut observation = json!({
            "status": statuses[(code & 15) as usize],
            "error": errors[((code >> 4) & 15) as usize],
            "consumed": (code >> 8) & 255,
            "written": (code >> 16) & 255,
            "state": if initialized { Some(workspace.to_vec()) } else { None },
        });
        if let Some(output) = output {
            observation["output"] = json!(output);
        }
        observations.push(observation);
    }
    Ok(
        json!({"workspace_size": layout & 65535, "workspace_alignment": layout >> 16, "observations": observations}),
    )
}

fn model_step(
    program: &Program,
    header: Option<usize>,
    workspace: &mut [u8; up::WORKSPACE_SIZE],
    input: &[u8],
    output: &mut [u8],
    final_input: bool,
) -> Answer<u64> {
    let role = Role::UpStep;
    let width = u64::from(workspace[up::WIDTH]);
    let vector = vector_stream(program);
    let entry = Case {
        role,
        loop_body: false,
        vector,
        mask: mark(0, workspace[up::PHASE] != 0)
            | mark(1, input.len() > CAP)
            | mark(2, output.len() > CAP),
    };
    let path = model_path(program, header, entry)?;
    if let Stop::Returned(result) = path.stop {
        let view = View {
            width,
            rows: 0,
            workspace,
            processed: 0,
        };
        let result = view.value(result)?;
        *workspace = view.evaluate(&path.effect)?;
        return Ok(result);
    }
    let mut processed = 0;
    for _ in 0..=CAP {
        let col = usize::from(workspace[up::COLUMN]);
        let budget = workspace_word(workspace, up::BUDGET);
        let total = workspace_word(workspace, up::TOTAL);
        let lane = LANES as usize;
        let mut case = Case {
            role,
            loop_body: true,
            vector,
            mask: mark(0, processed == input.len())
                | mark(1, final_input)
                | mark(2, col == 0)
                | mark(3, total == budget)
                | mark(4, processed == output.len())
                | mark(6, input.len() - processed >= lane)
                | mark(7, output.len() - processed >= lane)
                | mark(8, width as usize - col >= lane)
                | mark(9, budget - total >= LANES),
        };
        let len = case.span() as usize;
        case.mask |= mark(5, col + len == width as usize);
        let path = model_path(program, header, case)?;
        let view = View {
            width,
            rows: 0,
            workspace,
            processed,
        };
        let mut next = view.evaluate(&path.effect)?;
        if let Stop::Returned(result) = path.stop {
            let result = view.value(result)?;
            *workspace = next;
            return Ok(result);
        }

        let mut filtered = [0; CAP];
        let mut previous = [0; CAP];
        let mut prior_output = [0; CAP];
        let prefix = processed..processed + len;
        let row_span = up::PREVIOUS + col..up::PREVIOUS + col + len;
        filtered[..len].copy_from_slice(&input[prefix.clone()]);
        previous[..len].copy_from_slice(&workspace[row_span.clone()]);
        prior_output[..len].copy_from_slice(&output[prefix.clone()]);
        let (restored, row) = program
            .model_up(Role::UpCommit, len, &filtered, &previous, &prior_output)
            .map_err(|fault| fault.message)?;
        output[prefix].copy_from_slice(&restored[..len]);
        next[row_span].copy_from_slice(&row[..len]);
        processed += len;
        *workspace = next;
    }
    Err("proved stream model exceeded its decreasing rank".into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    /// The SSE2 composition executor has the same adversarial-register
    /// boundary: out-of-model callee-saved registers are validation errors,
    /// never index panics.
    #[test]
    fn vector_commit_composition_rejects_callee_saved_registers_without_panicking() {
        let mut up_commit = native::Code::new();
        up_commit.insert(0, (native::Op::Push(native::Reg::R12), 1));
        let mut up_span = native::Code::new();
        up_span.insert(0, (native::Op::VectorStore, 1));
        let copy = native::Code::new();
        let entries = NativeCommitEntries {
            up_commit: &up_commit,
            up_span: &up_span,
            copy: &copy,
        };
        let (output, input, previous) = scalar_commit_addresses();
        let args = [output, input, previous, N(LANES)];
        let result =
            NativeVectorCommitMachine::new(entries, &args).and_then(NativeVectorCommitMachine::run);
        let err = match result {
            Ok(_) => panic!("callee-saved vector composition register must not validate"),
            Err(err) => err,
        };
        assert!(
            err.contains("callee-saved") || err.contains("outside the composition register model"),
            "unexpected error: {err}"
        );
    }

    /// A nested-composition artifact may mention callee-saved registers in
    /// adversarial code.  Those registers are outside the composition
    /// executor's volatile-register model, but they must fail closed as a
    /// validation error - never panic the audit.
    #[test]
    fn commit_composition_rejects_callee_saved_registers_without_panicking() {
        let mut up_commit = native::Code::new();
        up_commit.insert(0, (native::Op::Push(native::Reg::R12), 1));
        let up_span = native::Code::new();
        let copy = native::Code::new();
        let entries = NativeCommitEntries {
            up_commit: &up_commit,
            up_span: &up_span,
            copy: &copy,
        };
        let (output, input, previous) = scalar_commit_addresses();
        let args = [output, input, previous, N(1)];
        let result = NativeCommitMachine::new(entries, &args).and_then(NativeCommitMachine::run);
        let err = match result {
            Ok(_) => panic!("callee-saved composition register must not validate"),
            Err(err) => err,
        };
        assert!(
            err.contains("callee-saved") || err.contains("outside the composition register model"),
            "unexpected error: {err}"
        );
    }

    fn wasm_scalar_program() -> Program {
        let entry = |offset| {
            vec![wasm::Instruction {
                offset,
                op: wasm::Op::Return,
            }]
        };
        Program::Wasm(BTreeMap::from([
            (Role::UpRequirements, entry(100)),
            (Role::UpInit, entry(200)),
            (Role::UpReset, entry(300)),
            (
                Role::UpStep,
                vec![
                    wasm::Instruction {
                        offset: 400,
                        op: wasm::Op::Loop,
                    },
                    wasm::Instruction {
                        offset: 401,
                        op: wasm::Op::BrIf(0),
                    },
                ],
            ),
        ]))
    }

    fn native_stream_program(vector: bool) -> Program {
        let entry = |offset: usize| native::Code::from([(offset, (native::Op::Ret, offset + 1))]);
        let mut entries = BTreeMap::from([
            (Role::UpRequirements, entry(100)),
            (Role::UpInit, entry(200)),
            (Role::UpReset, entry(300)),
            (
                Role::UpStep,
                native::Code::from([
                    (400, (native::Op::Nop, 410)),
                    (410, (native::Op::Jump(true, 400), 420)),
                ]),
            ),
        ]);
        if vector {
            entries.insert(
                Role::UpSpan,
                native::Code::from([(500, (native::Op::VectorStore, 501))]),
            );
        }
        Program::Native(entries)
    }

    fn lemma_cases(enumeration: &StreamGoalEnumeration, lemma: Lemma) -> Vec<u16> {
        enumeration
            .goals()
            .iter()
            .filter(|goal| goal.lemma() == lemma)
            .map(|goal| goal.case())
            .collect()
    }

    fn loop_cases(enumeration: &StreamGoalEnumeration) -> Vec<u16> {
        enumeration
            .goals()
            .iter()
            .filter(|goal| {
                matches!(
                    goal.shape,
                    GoalShape::Transition {
                        loop_body: true,
                        ..
                    }
                )
            })
            .map(|goal| goal.case())
            .collect()
    }

    fn expected_vector_backedges() -> BTreeSet<u16> {
        // A vector backedge has the three exit bits 0, 3 and 4 clear. Bits
        // 1, 2 and 5 retain their scalar meaning and bits 6 through 9 are the
        // four independent wide-span comparisons. This enumeration writes each
        // free bit position explicitly rather than reusing the implementation's
        // predicate.
        let free_bits = [1usize, 2, 5, 6, 7, 8, 9];
        (0u16..128)
            .map(|bits| {
                free_bits
                    .iter()
                    .enumerate()
                    .fold(0u16, |mask, (free, case)| {
                        mask | (((bits >> free) & 1) << case)
                    })
            })
            .collect()
    }

    fn assert_structural_cases(
        enumeration: &StreamGoalEnumeration,
        loop_case_count: u16,
        backedges: BTreeSet<u16>,
    ) {
        let non_loop_and_rank = 1 + 4 + 1 + 8 + 1;
        assert_eq!(
            enumeration.goals().len(),
            non_loop_and_rank + loop_case_count as usize
        );
        assert_eq!(lemma_cases(enumeration, Lemma::Requirements), [0]);
        assert_eq!(lemma_cases(enumeration, Lemma::InitCases), [0, 1, 2, 3]);
        assert_eq!(lemma_cases(enumeration, Lemma::ResetEstablishes), [0]);
        assert_eq!(
            lemma_cases(enumeration, Lemma::StepEntry),
            (0..8).collect::<Vec<_>>()
        );
        assert_eq!(
            loop_cases(enumeration),
            (0..loop_case_count).collect::<Vec<_>>()
        );
        assert_eq!(lemma_cases(enumeration, Lemma::StepRank), [0]);

        let actual_backedges: BTreeSet<_> = lemma_cases(enumeration, Lemma::StepBackedge)
            .into_iter()
            .collect();
        assert_eq!(actual_backedges, backedges);
        let all_loop_cases: BTreeSet<_> = (0..loop_case_count).collect();
        let exits: Vec<_> = all_loop_cases
            .difference(&actual_backedges)
            .copied()
            .collect();
        assert_eq!(lemma_cases(enumeration, Lemma::StepExit), exits);

        let callee_backedges = enumeration
            .goals()
            .iter()
            .filter(|goal| goal.callee_length().is_some())
            .count();
        assert_eq!(callee_backedges, actual_backedges.len());
        for goal in enumeration.goals() {
            assert_eq!(
                goal.callee_length().is_some(),
                goal.lemma() == Lemma::StepBackedge
            );
        }
    }

    #[test]
    fn rank_arithmetic_is_target_independent_and_span_parameterized() {
        for span in [1, 16] {
            let witness = stream_rank_certificate(span).unwrap();
            validate_stream_rank(&witness, &[span]).unwrap();
            assert_eq!(witness.span, span);
            assert_eq!(witness.capacity, CAP as u8);
            assert_eq!(
                witness.recurrence.processed,
                RankUpdate::AddNoWrap {
                    value: Var::Processed,
                    amount: span,
                }
            );
            let mut wrong_inventory = vec![span];
            if span == 1 {
                wrong_inventory.push(16);
            } else {
                wrong_inventory.insert(0, 1);
            }
            assert!(validate_stream_rank(&witness, &wrong_inventory).is_err());
        }

        assert!(stream_rank_certificate(2).is_err());
        let scalar = scalar_stream_rank_certificate();
        assert!(validate_stream_rank(&scalar, &[16]).is_err());
        assert!(validate_stream_rank(&scalar, &[1, 16]).is_err());
        let mut wrong = scalar.clone();
        wrong.recurrence.total = RankUpdate::AddNoWrap {
            value: Var::Total,
            amount: 2,
        };
        assert!(validate_stream_rank(&wrong, &[1]).is_err());
    }

    #[test]
    fn structural_goal_enumeration_survives_failed_proof_search() {
        let program = wasm_scalar_program();
        let enumeration = enumerate_goals(&program).unwrap();
        assert_eq!(enumeration.goals().len(), 79);
        assert!(prove_goals(&program, &enumeration, 16).is_err());
        assert_eq!(enumeration.goals().len(), 79);
    }

    #[test]
    fn scalar_stream_goals_are_structural_and_pin_exact_case_bits() {
        // This fixture is deliberately not a proved step body. Enumeration
        // succeeding for it demonstrates that goal construction is a static
        // control-flow/case enumeration rather than a successful proof search.
        for program in [wasm_scalar_program(), native_stream_program(false)] {
            let enumeration = enumerate_goals(&program).unwrap();
            assert_eq!(enumeration.goals().len(), 79);
            assert_structural_cases(
                &enumeration,
                64,
                BTreeSet::from([0, 2, 4, 6, 32, 34, 36, 38]),
            );
            assert_eq!(
                enumeration
                    .goals()
                    .iter()
                    .filter_map(|goal| goal.callee_length())
                    .collect::<Vec<_>>(),
                vec![1; 8]
            );
            assert!(enumeration.goals().iter().all(|goal| matches!(
                goal.shape,
                GoalShape::Rank | GoalShape::Transition { vector: false, .. }
            )));
        }
    }

    #[test]
    fn vector_native_stream_derivation_collects_machine_checked_witnesses() {
        let package =
            crate::source::parse(include_str!("../examples/up-stream-sse2.amber")).unwrap();
        let (bytes, spans, _) = crate::native::link(&package).unwrap();
        let program = Program::Native(
            crate::native::inspect(&bytes, &spans, crate::common::Stage::P2Stream).unwrap(),
        );
        let derived = program.derive(crate::common::FUEL).unwrap();
        assert_eq!(derived.stream_witnesses.native.len(), 1038);
        assert!(derived.stream_witnesses.wasm.is_empty());
    }

    #[test]
    fn vector_stream_goals_are_structural_and_pin_exact_case_bits() {
        // As above, the one backward branch is enough for static shape but is
        // not a valid stream proof path. The vector marker in up_span selects
        // the 10-bit loop-case domain without executing either entry.
        let enumeration = enumerate_goals(&native_stream_program(true)).unwrap();
        assert_eq!(enumeration.goals().len(), 1039);
        assert_structural_cases(&enumeration, 1024, expected_vector_backedges());
        let lengths: Vec<_> = enumeration
            .goals()
            .iter()
            .filter_map(|goal| goal.callee_length())
            .collect();
        assert_eq!(lengths.len(), 128);
        assert_eq!(lengths.iter().filter(|&&length| length == 1).count(), 120);
        assert_eq!(lengths.iter().filter(|&&length| length == 16).count(), 8);
        assert!(enumeration.goals().iter().all(|goal| matches!(
            goal.shape,
            GoalShape::Rank | GoalShape::Transition { vector: true, .. }
        )));
        for goal in enumeration.goals() {
            let kind = transition_evidence_kind(
                &native_stream_program(true),
                goal.role(),
                goal.lemma(),
                goal.case(),
            );
            if goal.lemma() == Lemma::StepRank {
                assert_eq!(kind, Ok(TransitionEvidenceKind::CheckedStreamRank));
            } else {
                assert_eq!(kind, Ok(TransitionEvidenceKind::CheckedNativeTransition));
            }
        }
    }
}
