//! Core IR proof of concept: the vertical slice of `docs/core-ir-design.md`.
//!
//! This module implements the smallest honest end of the Core IR design:
//! signless fixed-width machine types, SSA with block parameters, total
//! wrapping arithmetic, memory operations naming their memory object, and
//! a type checker that enforces the discipline statically.  The x86-64
//! backend lowers to the exact encoding vocabulary the independent audit
//! verifies, so a compiled function can flow through the unmodified
//! artifact-first pipeline - the architectural point of Section 0 of the
//! design document: the compiler is generation-side tooling, acceptance is
//! decided by the audit.
//!
//! Scope of the proof of concept (the design document's initial scope):
//! integer arithmetic only, direct control flow, natural loops, caller
//! memory read through named objects.  Everything here is generation-side
//! by construction; nothing in the audit trusts this code.

/// Machine integer widths - signless bitvectors, exactly the design's
/// Section 2 discipline: signedness is an operation interpretation, never
/// a property of the bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Ty {
    I1,
    I8,
    I32,
    I64,
}

impl Ty {
    pub fn width(self) -> u32 {
        match self {
            Ty::I1 => 1,
            Ty::I8 => 8,
            Ty::I32 => 32,
            Ty::I64 => 64,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Ty::I1 => "i1",
            Ty::I8 => "i8",
            Ty::I32 => "i32",
            Ty::I64 => "i64",
        }
    }
}

pub type ValueId = u32;
pub type BlockId = u32;

/// Memory object identity - a compile-time symbolic name, exactly the
/// design's Section 4 discipline.  The initial scope has a single
/// caller-provided input object; the type is an explicit name so the
/// discipline scales without representation change.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MemObj(pub &'static str);

/// Operations of the initial vocabulary - total wrapping arithmetic, no
/// poison anywhere (design Section 3).  Widths are carried explicitly on
/// the operations whose meaning depends on them; the type checker pins
/// every operand to the operation width.
#[derive(Debug, Clone)]
pub enum Op {
    /// Constant materialization, width-checked range.
    Const(Ty, u64),
    /// Wrapping arithmetic, both operands exactly the operation width.
    Add(Ty, ValueId, ValueId),
    Sub(Ty, ValueId, ValueId),
    Xor(Ty, ValueId, ValueId),
    And(Ty, ValueId, ValueId),
    /// Logical right shift by a constant amount.  Shift semantics are the
    /// target's; the backend masks exactly as the machine does.
    Shr(Ty, ValueId, u32),
    /// Unsigned less-than comparison, yielding i1 - signedness is real
    /// exactly here, at comparisons.
    Ult(Ty, ValueId, ValueId),
    /// Signed less-than comparison, yielding i1.  The backend's initial
    /// scope lowers exactly one shape - the sign test `slt(x, 0)` at
    /// width 32, through `test` plus `cmovs`, whose semantics the audit
    /// already validates in the hand-written Paeth absolute-difference
    /// migrations.  A general signed comparison is the SF/OF xor
    /// discipline of `cmovl`/`cmovge`, which the decode vocabulary does
    /// not carry - the backend rejects it rather than guessing.
    Slt(Ty, ValueId, ValueId),
    /// Equality comparison, yielding i1.
    Eq(Ty, ValueId, ValueId),
    /// Selection on an i1 condition: `Select(width, cond, then, else)`.
    /// Total - both arms are evaluated in the semantics, exactly as the
    /// design's Section 6 fixes; the machine lowering is the cmov chain,
    /// never a data-dependent branch, because the bounded control-flow
    /// discipline admits no input-dependent edge.
    Select(Ty, ValueId, ValueId, ValueId),
    /// Zero-extension to a wider width - explicit, never implicit.
    Zext(Ty, ValueId),
    /// Truncation to a narrower width - explicit, never implicit.
    Trunc(Ty, ValueId),
    /// Byte load from a named memory object at an i64 address.
    Load8(MemObj, ValueId),
    /// Byte store to a named memory object at an i64 address: the value
    /// is the i8 second operand.  Stores are effects, not computations -
    /// the instruction's result identifier exists only because the SSA
    /// uniform requires one, and the type checker rejects every use of
    /// it.  This is the proof-of-concept's contained representation of
    /// a no-result instruction, documented rather than elegant; the
    /// write-side memory discipline of `coreir_region` is what gives
    /// the operation its legality content.
    Store8(MemObj, ValueId, ValueId),
    /// Direct static call to a named function of the same program.  The
    /// call is the contract boundary of the composition discipline: its
    /// arguments instantiate the callee's contract, the memory
    /// precondition discharges at the call site, and compilation inlines
    /// the callee - implementation freedom exactly as the design fixes,
    /// since the contract, not the call mechanism, is what checking
    /// relies on.  The call graph is acyclic in the initial scope.
    Call(&'static str, Vec<ValueId>),
}

impl Op {
    /// The result type of the operation given the types of its operands,
    /// purely structurally - width errors are the type checker's business,
    /// not represented here.
    pub(crate) fn result_ty(&self) -> Ty {
        match *self {
            Op::Call(..) => panic!(
                "a call's result type is the callee's - resolved with the                  program in scope, never structurally"
            ),
            Op::Const(ty, _) => ty,
            Op::Add(ty, _, _)
            | Op::Sub(ty, _, _)
            | Op::Xor(ty, _, _)
            | Op::And(ty, _, _)
            | Op::Shr(ty, _, _) => ty,
            Op::Ult(..) | Op::Slt(..) | Op::Eq(..) => Ty::I1,
            Op::Select(ty, ..) => ty,
            Op::Zext(ty, _) | Op::Trunc(ty, _) => ty,
            Op::Load8(..) => Ty::I8,
            Op::Store8(..) => Ty::I1,
        }
    }

    pub(crate) fn operands(&self) -> Vec<ValueId> {
        match self {
            Op::Const(..) => Vec::new(),
            Op::Add(_, a, b)
            | Op::Sub(_, a, b)
            | Op::Xor(_, a, b)
            | Op::And(_, a, b)
            | Op::Ult(_, a, b)
            | Op::Slt(_, a, b)
            | Op::Eq(_, a, b) => vec![*a, *b],
            Op::Select(_, c, t, e) => vec![*c, *t, *e],
            Op::Shr(_, a, _) | Op::Zext(_, a) | Op::Trunc(_, a) | Op::Load8(_, a) => vec![*a],
            Op::Store8(_, a, v) => vec![*a, *v],
            Op::Call(_, args) => args.clone(),
        }
    }
}

/// Block terminators: branches carry the target block's arguments in
/// order - the block-parameter dataflow discipline of design Section 1.
#[derive(Debug, Clone)]
pub enum Terminator {
    /// Unconditional branch with block arguments.
    Br(BlockId, Vec<ValueId>),
    /// Conditional branch on an i1 value - both edges carry arguments.
    Cbr(ValueId, BlockId, Vec<ValueId>, BlockId, Vec<ValueId>),
    /// Return one value (the function result) - the initial scope has
    /// exactly one return value of machine width.
    Ret(ValueId),
}

#[derive(Debug, Clone)]
pub struct Inst {
    pub result: ValueId,
    pub op: Op,
}

#[derive(Debug, Clone)]
pub struct Block {
    pub params: Vec<(ValueId, Ty)>,
    pub insts: Vec<Inst>,
    pub term: Terminator,
}

/// A memory object declaration: the compile-time region facts of one
/// memory object the function may access - base and length as affine
/// region terms over entry parameters, permissions and initialization.
/// Everything here is verification metadata: it erases completely, and
/// the region checker of `coreir_region` validates every memory access
/// against it statically.
#[derive(Debug, Clone)]
pub struct MemDecl {
    pub obj: MemObj,
    pub base: RegionTerm,
    pub length: RegionTerm,
    pub readable: bool,
    pub writable: bool,
    pub initialized: bool,
}

/// Affine arithmetic over entry parameters, in mathematical naturals -
/// compile-time region arithmetic never wraps, exactly the design's
/// separation of mathematical and machine integers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegionTerm {
    /// An entry parameter (a block-0 parameter) lifted into naturals.
    Param(ValueId),
    Const(u64),
    Add(Box<RegionTerm>, Box<RegionTerm>),
}

/// A loop invariant fact over a block's parameters and the entry
/// parameters, in the linear fragment: generation-supplied ghost
/// arithmetic the region checker uses as hypotheses.  Their validity is
/// never trusted - the artifact-first audit re-derives the loop's
/// semantics independently; the hypotheses exist so the compile-time
/// discipline can reject broken programs early and structure the
/// evidence the audit consumes.
#[derive(Debug, Clone)]
pub enum InvFact {
    /// Two affine expressions over machine values are equal as naturals.
    Eq(AffineExpr, AffineExpr),
    /// The left affine expression is at most the right, as naturals.
    Le(AffineExpr, AffineExpr),
}

/// Affine expressions over machine SSA values, for invariant statements.
#[derive(Debug, Clone)]
pub enum AffineExpr {
    Value(ValueId),
    Const(u64),
    Add(Box<AffineExpr>, Box<AffineExpr>),
}

/// How a loop head exposes iteration progress to the evidence
/// derivation.  Both forms are ghost metadata, never trusted: the audit
/// checks the derived correspondences against the machine bytes alone.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoopClock {
    /// A countdown SSA value decreasing toward zero.  If its initial
    /// value is T, its value after i completed iterations is T - i.
    Countdown(ValueId),
    /// A forward-counter SSA value increasing toward its limit.  If its
    /// initial value is C <= limit, its value after i completed
    /// iterations is C + i, and the trip count is limit - C.  The current
    /// evidence slice uses that exact partial subtraction; an initially
    /// exhausted or inverted range is outside the derivation slice rather
    /// than saturating silently.
    Forward(ValueId),
}

/// Loop-head annotations beyond the affine invariant facts - ghost,
/// erased, never trusted.  These are the Core IR form of the surface
/// language's `decreases`/progress clause and accumulator invariant:
/// what the compile-time discipline checks for consistency, and what the
/// evidence derivation translates into the machine-level correspondences
/// the inductive audit validates independently.
#[derive(Debug, Clone)]
pub struct LoopAnnotation {
    /// The iteration clock SSA value at the loop head.  The completed-
    /// iteration count is defined through it, and every other
    /// correspondence is solved in terms of that count.
    pub clock: LoopClock,
    /// The accumulator correspondence: this loop-head SSA value is the
    /// partial fold of the named specification definition over the
    /// completed iterations - the surface `invariant acc == spec(xs, 0,
    /// i)` clause.  The definition must be a fold in the contract the
    /// function carries; the evidence derivation instantiates it at the
    /// partial range mechanically.
    pub accumulator: Option<(ValueId, String)>,
    /// Memory copy correspondences at the loop head, each a (write,
    /// read) pair of memory objects: the write object's prefix of length
    /// i - the completed-iteration count - already holds the read
    /// object's prefix.  This is the surface `invariant dst[0..i] ==
    /// src[0..i]` clause of a byte-copy loop.  The derivation resolves
    /// the region bases through the ABI substitution and emits the
    /// audit's memory fact mechanically; nothing here is trusted, a
    /// wrong correspondence simply refutes the certificate.
    pub copies: Vec<(MemObj, MemObj)>,
    /// Pointwise map correspondences at the loop head: the write
    /// object's prefix of length i already holds the contract's map
    /// expression positionally - the surface `invariant dst[k] ==
    /// expr(k) for k in [0, i)` clause of a byte-wise map loop.  The
    /// expression itself is the contract's own, never restated here:
    /// the derivation takes the spec-derived map postcondition and
    /// rebuilds exactly its length at i, so the correspondence is the
    /// contract's map truncated at the completed-iteration count by
    /// construction, never a paraphrase.
    pub maps: Vec<MemObj>,
}

/// A function: entry is block 0, and block 0's parameters are the
/// function's parameters in ABI order.
#[derive(Debug, Clone)]
pub struct Function {
    pub name: String,
    pub blocks: Vec<Block>,
    pub result_ty: Ty,
    /// Memory object declarations - the region facts of the contract's
    /// memory footprint.  Empty means no memory access is legal at all.
    pub mem: Vec<MemDecl>,
    /// Loop invariant hypotheses per block - ghost arithmetic, erased
    /// entirely.  Keyed by block index.
    pub invariants: std::collections::HashMap<BlockId, Vec<InvFact>>,
    /// The function's contract in the audit's own specification
    /// vocabulary - ghost text, erased entirely: it shapes the emitted
    /// contract-set but never the machine code.  The compile-time
    /// discipline checks its consistency with the signature and the
    /// memory declarations (`check_contract`), so the specification the
    /// artifact faces is the one the checked function actually carries -
    /// the register postcondition vocabulary connected to the
    /// compile-time discipline, with the audit's parser as the single
    /// source of truth for the vocabulary itself.
    pub contract: Option<String>,
    /// Loop-head annotations keyed by block - the decreases measure and
    /// accumulator correspondence, ghost-erased exactly like the
    /// invariant facts.  Empty means no loop evidence can be derived:
    /// the artifact then faces bounded verification only.
    pub loop_annotations: std::collections::HashMap<BlockId, LoopAnnotation>,
}

/// Type-check a function under the Core IR discipline.  Everything here is
/// a static rejection - the design's "no ill-formed program reaches the
/// backend" contract:
///
/// - every operation's operands fit the operation width exactly;
/// - extension widens, truncation narrows, both explicit;
/// - comparisons yield i1 and `cbr` consumes exactly i1;
/// - SSA values are defined exactly once and dominate every use - where
///   block parameters count as definitions at their block head, and branch
///   arguments count as uses at the terminator;
/// - branch argument lists match the target block's parameters in count
///   and width;
/// - the returned value matches the function result width;
/// - memory loads address through i64 values.
pub fn type_check(f: &Function) -> Result<(), String> {
    type_check_with(f, None)
}

/// Type-check every function of a program, with each function's calls
/// resolved against the program - the composition-aware entry point.
/// Duplicate function names are rejected before any checking: resolution
/// must be unambiguous.
pub fn type_check_program(program: &[Function]) -> Result<(), String> {
    for (i, f) in program.iter().enumerate() {
        if program[..i].iter().any(|g| g.name == f.name) {
            return Err(format!("duplicate function name {}", f.name));
        }
    }
    for f in program {
        type_check_with(f, Some(program))?;
    }
    Ok(())
}

fn type_check_with(f: &Function, program: Option<&[Function]>) -> Result<(), String> {
    if f.blocks.is_empty() {
        return Err("function has no blocks".into());
    }
    // SSA definitions: value -> (block, index-in-block-or-param)
    let mut def: std::collections::HashMap<ValueId, (Ty, BlockId)> =
        std::collections::HashMap::new();
    for (b, block) in f.blocks.iter().enumerate() {
        for (v, ty) in &block.params {
            if def.insert(*v, (*ty, b as BlockId)).is_some() {
                return Err(format!("value %{v} defined more than once"));
            }
        }
        for inst in &block.insts {
            let result_ty = match &inst.op {
                Op::Call(name, _) => {
                    program
                        .and_then(|p| p.iter().find(|g| g.name == *name))
                        .ok_or_else(|| format!("call to unknown function {name}"))?
                        .result_ty
                }
                op => op.result_ty(),
            };
            if def.insert(inst.result, (result_ty, b as BlockId)).is_some() {
                return Err(format!("value %{} defined more than once", inst.result));
            }
        }
    }
    // Terminator targets are part of the static CFG shape.  Validate them
    // before predecessor construction indexes the block vector, so a
    // malformed graph is a precise type error rather than a panic.
    for block in &f.blocks {
        let targets: Vec<BlockId> = match &block.term {
            Terminator::Br(target, _) => vec![*target],
            Terminator::Cbr(_, then_target, _, else_target, _) => {
                vec![*then_target, *else_target]
            }
            Terminator::Ret(_) => Vec::new(),
        };
        for target in targets {
            if target as usize >= f.blocks.len() {
                return Err(format!(
                    "branch target block {target} does not exist in a {}-block function",
                    f.blocks.len()
                ));
            }
        }
    }
    // Dominance: iterative dataflow over the CFG.  Entry (block 0) is the
    // root; a value defined in block B may be used in block D only if B
    // dominates D - with the refinement that within one block, uses in
    // instructions must come after the defining instruction (enforced by
    // ordering below).
    let preds = predecessors(f);
    let mut dom: Vec<std::collections::HashSet<usize>> = (0..f.blocks.len())
        .map(|i| {
            if i == 0 {
                std::collections::HashSet::from([0])
            } else {
                (0..f.blocks.len()).collect()
            }
        })
        .collect();
    loop {
        let mut changed = false;
        for b in 1..f.blocks.len() {
            if preds[b].is_empty() {
                continue;
            }
            let mut new: std::collections::HashSet<usize> = dom[preds[b][0]].clone();
            for &p in &preds[b][1..] {
                new = new.intersection(&dom[p]).copied().collect();
            }
            new.insert(b);
            if new != dom[b] {
                dom[b] = std::mem::take(&mut new);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let use_ok = |v: ValueId,
                  at_block: usize,
                  doms: &[std::collections::HashSet<usize>]|
     -> Result<Ty, String> {
        let (ty, def_block) = def
            .get(&v)
            .copied()
            .ok_or_else(|| format!("value %{v} is never defined"))?;
        if def_block != at_block as BlockId && !doms[at_block].contains(&(def_block as usize)) {
            return Err(format!(
                "value %{v} defined in block {def_block} does not dominate its use in block {at_block}"
            ));
        }
        Ok(ty)
    };

    // The store token is not a value: nothing may use the result
    // identifier of a store instruction - as an operation operand, a
    // branch argument, or a return value.  The ban is what makes the
    // token representation honest rather than a silent second memory
    // model.
    let store_tokens: std::collections::HashSet<ValueId> = f
        .blocks
        .iter()
        .flat_map(|bl| bl.insts.iter())
        .filter(|i| matches!(i.op, Op::Store8(..)))
        .map(|i| i.result)
        .collect();
    if !store_tokens.is_empty() {
        let mut uses: Vec<ValueId> = Vec::new();
        for block in &f.blocks {
            for inst in &block.insts {
                uses.extend(inst.op.operands());
            }
            match &block.term {
                Terminator::Br(_, args) => uses.extend(args.iter().copied()),
                Terminator::Cbr(c, _, ta, _, fa) => {
                    uses.push(*c);
                    uses.extend(ta.iter().copied());
                    uses.extend(fa.iter().copied());
                }
                Terminator::Ret(v) => uses.push(*v),
            }
        }
        if let Some(bad) = uses.iter().find(|u| store_tokens.contains(u)) {
            return Err(format!(
                "the result %{bad} of a store is not a value and may not be used"
            ));
        }
    }

    for (b, block) in f.blocks.iter().enumerate() {
        // In-block ordering: instruction uses must reference earlier
        // definitions within the same block.
        let mut local_defined: std::collections::HashSet<ValueId> =
            block.params.iter().map(|(v, _)| *v).collect();
        for inst in &block.insts {
            for operand in inst.op.operands() {
                let ty = use_ok(operand, b, &dom)?;
                if def.get(&operand).map(|d| d.1) == Some(b as BlockId)
                    && !local_defined.contains(&operand)
                {
                    return Err(format!(
                        "value %{operand} used before its definition in block {b}"
                    ));
                }
                check_operand_width(&inst.op, operand, ty)?;
            }
            // Width relations that need the operand type: extension widens,
            // truncation narrows - both explicit, never implicit.
            match &inst.op {
                Op::Zext(target, v) => {
                    let source = def[v].0;
                    if target.width() <= source.width() {
                        return Err(format!(
                            "zext to {} does not widen {} source",
                            target.name(),
                            source.name()
                        ));
                    }
                }
                Op::Trunc(target, v) => {
                    let source = def[v].0;
                    if target.width() >= source.width() {
                        return Err(format!(
                            "trunc to {} does not narrow {} source",
                            target.name(),
                            source.name()
                        ));
                    }
                }
                Op::Call(name, args) => {
                    // the callee's signature is its entry block's
                    // parameters - arity and width exact, the same
                    // discipline as branch arguments
                    let callee = program
                        .and_then(|p| p.iter().find(|g| g.name == *name))
                        .expect("call resolution already validated");
                    let params = &callee.blocks[0].params;
                    if args.len() != params.len() {
                        return Err(format!(
                            "call to {name} passes {} arguments but the callee takes {}",
                            args.len(),
                            params.len()
                        ));
                    }
                    for (av, (pv, pty)) in args.iter().zip(params.iter()) {
                        let aty = def[av].0;
                        if aty != *pty {
                            return Err(format!(
                                "call argument %{av} has width {} but parameter %{pv} of {name} requires {}",
                                aty.name(),
                                pty.name()
                            ));
                        }
                    }
                }
                _ => {}
            }
            // Select operands: the condition is i1, the arms exactly the
            // operation width - the three-way width pin the unary
            // discipline cannot express.
            if let Op::Select(width, cond, then, otherwise) = &inst.op {
                if def[cond].0 != Ty::I1 {
                    return Err(format!(
                        "select condition %{cond} has width {} but requires i1",
                        def[cond].0.name()
                    ));
                }
                for arm in [then, otherwise] {
                    if def[arm].0 != *width {
                        return Err(format!(
                            "select arm %{arm} has width {} but the operation requires {}",
                            def[arm].0.name(),
                            width.name()
                        ));
                    }
                }
            }
            // Store operands: the address is i64, the byte is i8 - the
            // two width pins the unary operand discipline cannot express.
            if let Op::Store8(_, addr, value) = &inst.op {
                if def[addr].0 != Ty::I64 {
                    return Err(format!(
                        "store address %{addr} has width {} but requires i64",
                        def[addr].0.name()
                    ));
                }
                if def[value].0 != Ty::I8 {
                    return Err(format!(
                        "stored value %{value} has width {} but requires i8",
                        def[value].0.name()
                    ));
                }
            }
            check_op_shape(&inst.op)?;
            local_defined.insert(inst.result);
        }
        // Terminator discipline.
        match &block.term {
            Terminator::Br(target, args) => {
                check_branch_args(f, *target, args, b, &dom, &use_ok)?;
            }
            Terminator::Cbr(cond, tt, targs, ft, fargs) => {
                let cty = use_ok(*cond, b, &dom)?;
                if cty != Ty::I1 {
                    return Err(format!(
                        "conditional branch condition must be i1, found {}",
                        cty.name()
                    ));
                }
                check_branch_args(f, *tt, targs, b, &dom, &use_ok)?;
                check_branch_args(f, *ft, fargs, b, &dom, &use_ok)?;
            }
            Terminator::Ret(v) => {
                let ty = use_ok(*v, b, &dom)?;
                if ty != f.result_ty {
                    return Err(format!(
                        "return value width {} does not match function result {}",
                        ty.name(),
                        f.result_ty.name()
                    ));
                }
            }
        }
    }
    Ok(())
}

fn predecessors(f: &Function) -> Vec<Vec<usize>> {
    let mut preds = vec![Vec::new(); f.blocks.len()];
    for (b, block) in f.blocks.iter().enumerate() {
        let targets: Vec<BlockId> = match &block.term {
            Terminator::Br(t, _) => vec![*t],
            Terminator::Cbr(_, tt, _, ft, _) => vec![*tt, *ft],
            Terminator::Ret(_) => Vec::new(),
        };
        for t in targets {
            preds[t as usize].push(b);
        }
    }
    preds
}

fn check_operand_width(op: &Op, operand: ValueId, ty: Ty) -> Result<(), String> {
    let want = match op {
        Op::Add(w, _, _)
        | Op::Sub(w, _, _)
        | Op::Xor(w, _, _)
        | Op::And(w, _, _)
        | Op::Shr(w, _, _)
        | Op::Ult(w, _, _)
        | Op::Slt(w, _, _)
        | Op::Eq(w, _, _) => Some(*w),
        Op::Load8(..) => Some(Ty::I64),
        // store and select widths are pinned pairwise in the main check -
        // the unary discipline cannot express them
        Op::Store8(..) | Op::Select(..) => None,
        _ => None,
    };
    if let Some(w) = want {
        if ty != w {
            return Err(format!(
                "operand %{operand} has width {} but the operation requires {}",
                ty.name(),
                w.name()
            ));
        }
    }
    Ok(())
}

fn check_op_shape(op: &Op) -> Result<(), String> {
    match op {
        Op::Const(ty, value) => {
            if ty.width() < 64 && *value >= (1u64 << ty.width()) {
                return Err(format!("constant {value:#x} does not fit in {}", ty.name()));
            }
        }
        _ => {}
    }
    Ok(())
}

fn check_branch_args(
    f: &Function,
    target: BlockId,
    args: &[ValueId],
    at_block: usize,
    dom: &[std::collections::HashSet<usize>],
    use_ok: &dyn Fn(ValueId, usize, &[std::collections::HashSet<usize>]) -> Result<Ty, String>,
) -> Result<(), String> {
    let params = &f
        .blocks
        .get(target as usize)
        .ok_or_else(|| format!("branch target block {target} does not exist"))?
        .params;
    if params.len() != args.len() {
        return Err(format!(
            "branch to block {target} passes {} arguments but the block takes {} parameters",
            args.len(),
            params.len()
        ));
    }
    for ((pv, pty), av) in params.iter().zip(args.iter()) {
        let aty = use_ok(*av, at_block, dom)?;
        if aty != *pty {
            return Err(format!(
                "branch argument %{av} has width {} but block parameter %{pv} requires {}",
                aty.name(),
                pty.name()
            ));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// The sum32 example: the byte-sum loop as Core IR, exercising exactly the
// block-parameter/loop-carried-state correspondence the design centers on.
// ABI (the existing custom-entry input-len discipline): rdi = input base,
// rsi = length; result in eax as the wrapping u32 sum of the input bytes.
// ---------------------------------------------------------------------------

/// The contract consistency discipline: the ghost contract annotation
/// must parse in the audit's own specification vocabulary - the audit's
/// parser is the single source of truth for that vocabulary - and its
/// shape must be consistent with the function's signature and memory
/// declarations.  What this proves: the specification the artifact will
/// face is one the checked function can honestly carry - the abi shape
/// matches the entry parameters, the result declaration matches the
/// return type, and the memory roles the specification assumes (a
/// readable initialized input, a writable output) are exactly the
/// regions the memory discipline enforces.  What it does not prove:
/// that the machine code meets the specification - that judgment belongs
/// to the audit alone, and nothing here pretends otherwise.
/// Normalize an addition-only region term to its affine coordinates:
/// the sorted multiset of parameter values plus the constant part.
/// Anything outside the additive fragment is a precise error - the
/// footprint comparison never approximates.  Region lengths in the
/// demonstrated slice carry no constants, but the normalization is
/// complete for the grammar so the comparison is total.
fn affine_coords(term: &RegionTerm) -> Result<(Vec<ValueId>, u64), String> {
    fn go(term: &RegionTerm, params: &mut Vec<ValueId>, constant: &mut u64) -> Result<(), String> {
        match term {
            RegionTerm::Param(v) => params.push(*v),
            RegionTerm::Const(c) => *constant += c,
            RegionTerm::Add(l, r) => {
                go(l, params, constant)?;
                go(r, params, constant)?;
            }
        }
        Ok(())
    }
    let mut params = Vec::new();
    let mut constant = 0u64;
    go(term, &mut params, &mut constant)?;
    params.sort();
    Ok((params, constant))
}

/// The length term a copy-shaped contract requires of its input and
/// output regions: len repeated the row-width factor times, as the
/// additive chain the IR regions speak.  Non-copy shapes keep the
/// canonical len footprint the slice has always required.
fn required_footprint(spec: &crate::spec::Spec, len: ValueId) -> RegionTerm {
    let factor = spec.output_rules().iter().find_map(|rule| match rule {
        crate::spec::OutputRule::Copy(low, high) if matches!(low, crate::spec::Index::Const(0)) => {
            crate::spec::copy_high_factor(high)
        }
        _ => None,
    });
    let mut term = RegionTerm::Param(len);
    for _ in 1..factor.unwrap_or(1) {
        term = RegionTerm::Add(Box::new(term), Box::new(RegionTerm::Param(len)));
    }
    term
}

/// The region discipline generalizes from exact parameter equality to
/// affine footprint equality: the declared length must be exactly the
/// contract-required footprint as an affine form.  Exactness is the
/// honest slice - a region larger than the footprint is safe for the
/// machine but hides spec/implementation disagreement about row widths,
/// and a smaller one is unsound; both surface as contract mismatches
/// here rather than as audit mysteries downstream.
fn region_matches(decl: &MemDecl, base: ValueId, required_len: &RegionTerm) -> bool {
    if decl.base != RegionTerm::Param(base) {
        return false;
    }
    match (affine_coords(&decl.length), affine_coords(required_len)) {
        (Ok(d), Ok(r)) => d == r,
        _ => false,
    }
}

pub fn check_contract(f: &Function) -> Result<(), String> {
    let Some(text) = &f.contract else {
        return Ok(());
    };
    let spec = crate::spec::parse_spec(text)
        .map_err(|e| format!("function {}: contract does not parse: {e}", f.name))?;
    let entry = &f.blocks[0];
    let param_id = |at: usize| -> Result<ValueId, String> {
        entry
            .params
            .get(at)
            .map(|(v, _)| *v)
            .ok_or_else(|| format!("function {}: too few entry parameters", f.name))
    };
    let region_is = |decl: &MemDecl, base: ValueId, len: ValueId| {
        decl.base == RegionTerm::Param(base) && decl.length == RegionTerm::Param(len)
    };
    match spec.abi {
        crate::spec::Abi::InputLen => {
            if entry.params.len() != 2 {
                return Err(format!(
                    "function {}: abi input-len wants exactly (input, len), the entry block has {}",
                    f.name,
                    entry.params.len()
                ));
            }
            // the integer-returning shape: a result declaration is
            // mandatory in the vocabulary, and its width is u32 - the
            // function must return i32
            if spec.result_expr().is_some() && f.result_ty != Ty::I32 {
                return Err(format!(
                    "function {}: the contract's result is u32 but the function returns {}",
                    f.name,
                    f.result_ty.name()
                ));
            }
            let (input, len) = (param_id(0)?, param_id(1)?);
            if !f
                .mem
                .iter()
                .any(|d| d.readable && d.initialized && region_is(d, input, len))
            {
                return Err(format!(
                    "function {}: abi input-len assumes a readable initialized input                      region over the entry parameters - no declaration provides it",
                    f.name
                ));
            }
        }
        crate::spec::Abi::OutputInputLen => {
            if entry.params.len() != 3 {
                return Err(format!(
                    "function {}: abi output-input-len wants exactly (output, input, len),                      the entry block has {}",
                    f.name,
                    entry.params.len()
                ));
            }
            let (output, input, len) = (param_id(0)?, param_id(1)?, param_id(2)?);
            let footprint = required_footprint(&spec, len);
            if !f
                .mem
                .iter()
                .any(|d| d.readable && d.initialized && region_matches(d, input, &footprint))
            {
                return Err(format!(
                    "function {}: abi output-input-len assumes a readable initialized input                      region over (input, len) covering the contract footprint - no declaration provides it",
                    f.name
                ));
            }
            if !f
                .mem
                .iter()
                .any(|d| d.writable && region_matches(d, output, &footprint))
            {
                return Err(format!(
                    "function {}: abi output-input-len assumes a writable output region                      over (output, len) covering the contract footprint - no declaration provides it",
                    f.name
                ));
            }
        }
        crate::spec::Abi::OutputInputPreviousLen => {
            if entry.params.len() != 4 {
                return Err(format!(
                    "function {}: abi output-input-previous-len wants exactly (output, input, previous, len),                      the entry block has {}",
                    f.name,
                    entry.params.len()
                ));
            }
            let (output, input, previous, len) =
                (param_id(0)?, param_id(1)?, param_id(2)?, param_id(3)?);
            if !f
                .mem
                .iter()
                .any(|d| d.readable && d.initialized && region_is(d, input, len))
            {
                return Err(format!(
                    "function {}: abi output-input-previous-len assumes a readable initialized input                      region over (input, len) - no declaration provides it",
                    f.name
                ));
            }
            if !f
                .mem
                .iter()
                .any(|d| d.readable && d.initialized && region_is(d, previous, len))
            {
                return Err(format!(
                    "function {}: abi output-input-previous-len assumes a readable initialized previous                      region over (previous, len) - no declaration provides it",
                    f.name
                ));
            }
            if !f
                .mem
                .iter()
                .any(|d| d.writable && region_is(d, output, len))
            {
                return Err(format!(
                    "function {}: abi output-input-previous-len assumes a writable output region                      over (output, len) - no declaration provides it",
                    f.name
                ));
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Nesting structure of the IR's natural loops, for the evidence
// derivation's hierarchical ordering.  The analysis is the same
// discipline the audit's CFG recovery applies to machine code: an edge
// whose target dominates its source is a backedge, the target is the
// loop head, and the body is reverse-reachability from the latch back
// to the head.  A loop is nested inside another when its head lies in
// the other's body; the parent is the innermost container, the depth
// the chain length.  Reducible control flow only - type checking
// already rejects the irreducible shapes the dominance computation
// cannot describe, and the demonstrated slice is single-latch loops.
// ---------------------------------------------------------------------------

/// One natural loop of the IR control flow, with its nesting position.
#[derive(Debug, Clone)]
pub struct IrLoop {
    /// The loop head block - the backedge target.
    pub head: BlockId,
    /// The loop body including the head.
    pub body: std::collections::BTreeSet<BlockId>,
    /// The innermost loop whose body contains this head, if any.
    pub parent: Option<BlockId>,
    /// The nesting depth: zero for outermost loops.
    pub depth: usize,
}

/// Analyze the natural-loop nesting of a function's block graph.
/// Loops are returned sorted by depth then head - outermost first,
/// exactly the derivation's processing order.
pub fn analyze_ir_nesting(f: &Function) -> Vec<IrLoop> {
    let n = f.blocks.len();
    let preds = predecessors(f);
    let succs: Vec<Vec<usize>> = f
        .blocks
        .iter()
        .map(|block| match &block.term {
            Terminator::Br(t, _) => vec![*t as usize],
            Terminator::Cbr(_, tt, _, ft, _) => vec![*tt as usize, *ft as usize],
            Terminator::Ret(_) => Vec::new(),
        })
        .collect();
    // dominance: entry dominates itself, everything else starts as the
    // full set and intersects down - the same iteration type checking
    // performs
    let mut dom: Vec<std::collections::HashSet<usize>> = (0..n)
        .map(|i| {
            if i == 0 {
                std::collections::HashSet::from([0])
            } else {
                (0..n).collect()
            }
        })
        .collect();
    loop {
        let mut changed = false;
        for b in 1..n {
            if preds[b].is_empty() {
                continue;
            }
            let mut new = dom[preds[b][0]].clone();
            for &p in &preds[b][1..] {
                new = new.intersection(&dom[p]).copied().collect();
            }
            new.insert(b);
            if new != dom[b] {
                dom[b] = std::mem::take(&mut new);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    // backedges and loop bodies: reverse reachability from each latch,
    // never passing through the head
    let mut loops: std::collections::BTreeMap<BlockId, std::collections::BTreeSet<BlockId>> =
        std::collections::BTreeMap::new();
    for (b, targets) in succs.iter().enumerate() {
        for &t in targets {
            if t < n && dom[b].contains(&t) {
                let head = t as BlockId;
                let body = loops.entry(head).or_default();
                body.insert(head);
                let mut stack = vec![b as BlockId];
                while let Some(x) = stack.pop() {
                    if x == head || !body.insert(x) {
                        continue;
                    }
                    for &p in &preds[x as usize] {
                        stack.push(p as BlockId);
                    }
                }
            }
        }
    }
    // nesting: containment of the head in another body; the parent is
    // the innermost container
    let heads: Vec<BlockId> = loops.keys().copied().collect();
    let mut out: Vec<IrLoop> = Vec::new();
    for &head in &heads {
        let body = loops[&head].clone();
        let mut parent = None;
        let mut parent_size = usize::MAX;
        for &other in &heads {
            if other != head && loops[&other].contains(&head) && loops[&other].len() < parent_size {
                parent = Some(other);
                parent_size = loops[&other].len();
            }
        }
        out.push(IrLoop {
            head,
            body,
            parent,
            depth: 0,
        });
    }
    // depths from the parent chain
    let parents: std::collections::HashMap<BlockId, Option<BlockId>> =
        out.iter().map(|l| (l.head, l.parent)).collect();
    for l in &mut out {
        let mut depth = 0;
        let mut cur = l.parent;
        while let Some(p) = cur {
            depth += 1;
            cur = parents[&p];
        }
        l.depth = depth;
    }
    out.sort_by_key(|l| (l.depth, l.head));
    out
}

pub fn sum32_example() -> Function {
    // Sequential value numbering in construction order.  Blocks:
    //   0 entry(%0 ptr:i64, %1 len:i64) - hoist constants, enter the loop
    //   1 check(%5 acc:i32, %6 ptr:i64, %7 len:i64) - the natural-loop
    //     header whose parameters ARE the loop-carried state
    //   2 body(%9, %10, %11) - load/zext/add/increment/decrement
    //   3 exit(%15 acc:i32) - return
    //
    // Note the zero-trip structure: the check runs before the first
    // iteration, so len == 0 returns the zero accumulator without ever
    // loading - exactly the contract's empty-range semantics.
    let ptr_in = 0u32;
    let len_in = 1u32;
    let zero32 = 2u32;
    let zero64 = 3u32;
    let one64 = 4u32;
    let acc_p = 5u32;
    let ptr_p = 6u32;
    let len_p = 7u32;
    let is_zero = 8u32;
    let acc_b = 9u32;
    let ptr_b = 10u32;
    let len_b = 11u32;
    let byte_v = 12u32;
    let byte32 = 13u32;
    let acc2 = 14u32;
    let ptr2 = 15u32;
    let len2 = 16u32;
    let acc_done = 17u32;

    let mut invariants = std::collections::HashMap::new();
    // The cursor/countdown correspondence of the byte-sum loop: the
    // cursor advanced exactly as the countdown decreased, so their sum
    // is the constant end of the input; the countdown never exceeds the
    // original length.  Generation states these as ghost arithmetic;
    // the audit re-proves the loop semantics without them.
    let cur = AffineExpr::Add(
        Box::new(AffineExpr::Value(ptr_p)),
        Box::new(AffineExpr::Value(len_p)),
    );
    let end = AffineExpr::Add(
        Box::new(AffineExpr::Value(ptr_in)),
        Box::new(AffineExpr::Value(len_in)),
    );
    invariants.insert(
        1u32,
        vec![
            InvFact::Eq(cur.clone(), end.clone()),
            InvFact::Le(AffineExpr::Value(len_p), AffineExpr::Value(len_in)),
        ],
    );
    invariants.insert(
        2u32,
        vec![
            InvFact::Eq(
                AffineExpr::Add(
                    Box::new(AffineExpr::Value(ptr_b)),
                    Box::new(AffineExpr::Value(len_b)),
                ),
                end,
            ),
            InvFact::Le(AffineExpr::Value(len_b), AffineExpr::Value(len_in)),
        ],
    );
    Function {
        name: "sum32".into(),
        result_ty: Ty::I32,
        mem: vec![MemDecl {
            obj: MemObj("mem0"),
            base: RegionTerm::Param(ptr_in),
            length: RegionTerm::Param(len_in),
            readable: true,
            writable: false,
            initialized: true,
        }],
        invariants,
        contract: Some(
            "length 0..=64
abi input-len
def sum = fold(i, 0, len, const32(0), add32(acc, zext32(input(i))))
result u32 = sum"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([(
            1u32,
            LoopAnnotation {
                clock: LoopClock::Countdown(7u32),
                accumulator: Some((5u32, "sum".into())),
                copies: vec![],
                maps: vec![],
            },
        )]),
        blocks: vec![
            // block 0 - entry: hoist constants, enter the loop check with
            // a zero accumulator.
            Block {
                params: vec![(ptr_in, Ty::I64), (len_in, Ty::I64)],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: zero64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                ],
                term: Terminator::Br(1, vec![zero32, ptr_in, len_in]),
            },
            // block 1 - the loop check.
            Block {
                params: vec![(acc_p, Ty::I32), (ptr_p, Ty::I64), (len_p, Ty::I64)],
                insts: vec![Inst {
                    result: is_zero,
                    op: Op::Eq(Ty::I64, len_p, zero64),
                }],
                term: Terminator::Cbr(is_zero, 3, vec![acc_p], 2, vec![acc_p, ptr_p, len_p]),
            },
            // block 2 - the loop body.
            Block {
                params: vec![(acc_b, Ty::I32), (ptr_b, Ty::I64), (len_b, Ty::I64)],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), ptr_b),
                    },
                    Inst {
                        result: byte32,
                        op: Op::Zext(Ty::I32, byte_v),
                    },
                    Inst {
                        result: acc2,
                        op: Op::Add(Ty::I32, acc_b, byte32),
                    },
                    Inst {
                        result: ptr2,
                        op: Op::Add(Ty::I64, ptr_b, one64),
                    },
                    Inst {
                        result: len2,
                        op: Op::Sub(Ty::I64, len_b, one64),
                    },
                ],
                term: Terminator::Br(1, vec![acc2, ptr2, len2]),
            },
            // block 3 - exit.
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: Vec::new(),
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

/// The forward-counter counterpart of `sum32_example`: the loop carries
/// an index starting at zero and continues while `index < len`.  The
/// length entry parameter is i32, which the backend admits only because
/// the contract domain itself bounds the ABI length below 2^32; the
/// machine ABI still passes the mathematical length in the full register.
/// This is the end-to-end probe for exact unsigned-branch semantics:
/// the loop-exit edge is `len <= index`, not equality with zero.
pub fn sum32_forward_example() -> Function {
    // Blocks:
    //   0 entry(%0 ptr:i64, %1 len:i32) - hoist constants, enter the loop
    //   1 head(%5 acc:i32, %6 ptr:i64, %7 index:i32, %8 limit:i32)
    //   2 body(%10, %11, %12, %13) - load/zext/add/advance/increment
    //   3 exit(%19 acc:i32) - return
    let ptr_in = 0u32;
    let len_in = 1u32;
    let zero32 = 2u32;
    let one32 = 3u32;
    let one64 = 4u32;
    let acc_p = 5u32;
    let ptr_p = 6u32;
    let idx_p = 7u32;
    let limit_p = 8u32;
    let in_range = 9u32;
    let acc_b = 10u32;
    let ptr_b = 11u32;
    let idx_b = 12u32;
    let limit_b = 13u32;
    let byte_v = 14u32;
    let byte32 = 15u32;
    let acc2 = 16u32;
    let ptr2 = 17u32;
    let idx2 = 18u32;
    let acc_done = 19u32;

    let mut invariants = std::collections::HashMap::new();
    // Cursor correspondence for a forward counter: the cursor is the
    // input base advanced by exactly the iteration index.  The limit is
    // the original length; the branch supplies the strict in-range fact
    // the byte load needs.
    let head_cursor = AffineExpr::Add(
        Box::new(AffineExpr::Value(ptr_in)),
        Box::new(AffineExpr::Value(idx_p)),
    );
    invariants.insert(
        1u32,
        vec![
            InvFact::Eq(AffineExpr::Value(ptr_p), head_cursor),
            InvFact::Eq(AffineExpr::Value(limit_p), AffineExpr::Value(len_in)),
            InvFact::Le(AffineExpr::Value(idx_p), AffineExpr::Value(len_in)),
        ],
    );
    let body_cursor = AffineExpr::Add(
        Box::new(AffineExpr::Value(ptr_in)),
        Box::new(AffineExpr::Value(idx_b)),
    );
    invariants.insert(
        2u32,
        vec![
            InvFact::Eq(AffineExpr::Value(ptr_b), body_cursor),
            InvFact::Eq(AffineExpr::Value(limit_b), AffineExpr::Value(len_in)),
            InvFact::Le(AffineExpr::Value(idx_b), AffineExpr::Value(len_in)),
        ],
    );
    Function {
        name: "sum32_forward".into(),
        result_ty: Ty::I32,
        mem: vec![MemDecl {
            obj: MemObj("mem0"),
            base: RegionTerm::Param(ptr_in),
            length: RegionTerm::Param(len_in),
            readable: true,
            writable: false,
            initialized: true,
        }],
        invariants,
        contract: Some(
            "length 0..=64
abi input-len
def sum = fold(i, 0, len, const32(0), add32(acc, zext32(input(i))))
result u32 = sum"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([(
            1u32,
            LoopAnnotation {
                clock: LoopClock::Forward(idx_p),
                accumulator: Some((acc_p, "sum".into())),
                copies: vec![],
                maps: vec![],
            },
        )]),
        blocks: vec![
            Block {
                params: vec![(ptr_in, Ty::I64), (len_in, Ty::I32)],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: one32,
                        op: Op::Const(Ty::I32, 1),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                ],
                term: Terminator::Br(1, vec![zero32, ptr_in, zero32, len_in]),
            },
            Block {
                params: vec![
                    (acc_p, Ty::I32),
                    (ptr_p, Ty::I64),
                    (idx_p, Ty::I32),
                    (limit_p, Ty::I32),
                ],
                insts: vec![Inst {
                    result: in_range,
                    op: Op::Ult(Ty::I32, idx_p, limit_p),
                }],
                term: Terminator::Cbr(
                    in_range,
                    2,
                    vec![acc_p, ptr_p, idx_p, limit_p],
                    3,
                    vec![acc_p],
                ),
            },
            Block {
                params: vec![
                    (acc_b, Ty::I32),
                    (ptr_b, Ty::I64),
                    (idx_b, Ty::I32),
                    (limit_b, Ty::I32),
                ],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), ptr_b),
                    },
                    Inst {
                        result: byte32,
                        op: Op::Zext(Ty::I32, byte_v),
                    },
                    Inst {
                        result: acc2,
                        op: Op::Add(Ty::I32, acc_b, byte32),
                    },
                    Inst {
                        result: ptr2,
                        op: Op::Add(Ty::I64, ptr_b, one64),
                    },
                    Inst {
                        result: idx2,
                        op: Op::Add(Ty::I32, idx_b, one32),
                    },
                ],
                term: Terminator::Br(1, vec![acc2, ptr2, idx2, limit_b]),
            },
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: Vec::new(),
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

// ---------------------------------------------------------------------------
// The copy8 example: the byte-copy loop - the write-side counterpart of
// sum32.  Copies `len` bytes from the input object to the output object.
// ABI shape: rdi = output base, rsi = input base, rdx = length; no
// interesting result (the token zero is returned - results are machine
// width in the initial scope, and the interesting content is memory).
// ---------------------------------------------------------------------------

pub fn copy8_example() -> Function {
    // Blocks mirror sum32: entry hoists constants, the check is the loop
    // header, the body loads/stores/advances, exit returns.
    let dst_in = 0u32;
    let src_in = 1u32;
    let len_in = 2u32;
    let zero32 = 3u32;
    let zero64 = 4u32;
    let one64 = 5u32;
    let dst_p = 6u32;
    let src_p = 7u32;
    let len_p = 8u32;
    let is_zero = 9u32;
    let dst_b = 10u32;
    let src_b = 11u32;
    let len_b = 12u32;
    let byte_v = 13u32;
    let store_tok = 14u32;
    let dst2 = 15u32;
    let src2 = 16u32;
    let len2 = 17u32;
    let acc_done = 18u32;

    let mut invariants = std::collections::HashMap::new();
    // Both cursors advance exactly as the countdown decreases - the same
    // cursor/countdown correspondence as sum32, once per cursor.
    for (blk, (d, sr, l)) in [(1u32, (dst_p, src_p, len_p)), (2u32, (dst_b, src_b, len_b))] {
        invariants.insert(
            blk,
            vec![
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(sr)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(src_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(d)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Le(AffineExpr::Value(l), AffineExpr::Value(len_in)),
            ],
        );
    }
    Function {
        name: "copy8".into(),
        result_ty: Ty::I32,
        mem: vec![
            MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(src_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
            MemDecl {
                obj: MemObj("mem1"),
                base: RegionTerm::Param(dst_in),
                length: RegionTerm::Param(len_in),
                readable: false,
                writable: true,
                initialized: false,
            },
        ],
        invariants,
        contract: Some(
            "length 64..=64
abi output-input-len
output[0..len] = input"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([(
            1u32,
            LoopAnnotation {
                clock: LoopClock::Countdown(8u32),
                accumulator: None,
                copies: vec![(MemObj("mem1"), MemObj("mem0"))],
                maps: vec![],
            },
        )]),
        blocks: vec![
            Block {
                params: vec![(dst_in, Ty::I64), (src_in, Ty::I64), (len_in, Ty::I64)],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: zero64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                ],
                term: Terminator::Br(1, vec![dst_in, src_in, len_in]),
            },
            Block {
                params: vec![(dst_p, Ty::I64), (src_p, Ty::I64), (len_p, Ty::I64)],
                insts: vec![Inst {
                    result: is_zero,
                    op: Op::Eq(Ty::I64, len_p, zero64),
                }],
                term: Terminator::Cbr(is_zero, 3, vec![zero32], 2, vec![dst_p, src_p, len_p]),
            },
            Block {
                params: vec![(dst_b, Ty::I64), (src_b, Ty::I64), (len_b, Ty::I64)],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), src_b),
                    },
                    Inst {
                        result: store_tok,
                        op: Op::Store8(MemObj("mem1"), dst_b, byte_v),
                    },
                    Inst {
                        result: dst2,
                        op: Op::Add(Ty::I64, dst_b, one64),
                    },
                    Inst {
                        result: src2,
                        op: Op::Add(Ty::I64, src_b, one64),
                    },
                    Inst {
                        result: len2,
                        op: Op::Sub(Ty::I64, len_b, one64),
                    },
                ],
                term: Terminator::Br(1, vec![dst2, src2, len2]),
            },
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

// ---------------------------------------------------------------------------
// The mapinc example: the byte-wise increment loop - the pointwise-map
// counterpart of copy8.  Reads every input byte, stores byte + 1 to the
// output: output[k] = input(k) + 1 positionally, the simplest map shape
// the audit's ranged-map facts express.  Structure mirrors copy8 exactly
// apart from the arithmetic on the byte.
// ---------------------------------------------------------------------------

pub fn mapinc_example() -> Function {
    let dst_in = 0u32;
    let src_in = 1u32;
    let len_in = 2u32;
    let zero32 = 3u32;
    let zero64 = 4u32;
    let one64 = 5u32;
    let one32 = 6u32;
    let dst_p = 7u32;
    let src_p = 8u32;
    let len_p = 9u32;
    let is_zero = 10u32;
    let dst_b = 11u32;
    let src_b = 12u32;
    let len_b = 13u32;
    let byte_v = 14u32;
    let byte32 = 15u32;
    let inc32 = 16u32;
    let inc8 = 17u32;
    let store_tok = 18u32;
    let dst2 = 19u32;
    let src2 = 20u32;
    let len2 = 21u32;
    let acc_done = 22u32;

    let mut invariants = std::collections::HashMap::new();
    // The same cursor/countdown correspondences as copy8 - both cursors
    // advance exactly as the countdown decreases.
    for (blk, (d, sr, l)) in [(1u32, (dst_p, src_p, len_p)), (2u32, (dst_b, src_b, len_b))] {
        invariants.insert(
            blk,
            vec![
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(sr)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(src_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(d)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Le(AffineExpr::Value(l), AffineExpr::Value(len_in)),
            ],
        );
    }
    Function {
        name: "mapinc".into(),
        result_ty: Ty::I32,
        mem: vec![
            MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(src_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
            MemDecl {
                obj: MemObj("mem1"),
                base: RegionTerm::Param(dst_in),
                length: RegionTerm::Param(len_in),
                readable: false,
                writable: true,
                initialized: false,
            },
        ],
        invariants,
        contract: Some(
            "length 64..=64
abi output-input-len
output[0..len] = map(k, trunc8(add32(zext32(input(k)), const32(1))))"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([(
            1u32,
            LoopAnnotation {
                clock: LoopClock::Countdown(9u32),
                accumulator: None,
                copies: vec![],
                maps: vec![MemObj("mem1")],
            },
        )]),
        blocks: vec![
            Block {
                params: vec![(dst_in, Ty::I64), (src_in, Ty::I64), (len_in, Ty::I64)],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: zero64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                    Inst {
                        result: one32,
                        op: Op::Const(Ty::I32, 1),
                    },
                ],
                term: Terminator::Br(1, vec![dst_in, src_in, len_in]),
            },
            Block {
                params: vec![(dst_p, Ty::I64), (src_p, Ty::I64), (len_p, Ty::I64)],
                insts: vec![Inst {
                    result: is_zero,
                    op: Op::Eq(Ty::I64, len_p, zero64),
                }],
                term: Terminator::Cbr(is_zero, 3, vec![zero32], 2, vec![dst_p, src_p, len_p]),
            },
            Block {
                params: vec![(dst_b, Ty::I64), (src_b, Ty::I64), (len_b, Ty::I64)],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), src_b),
                    },
                    Inst {
                        result: byte32,
                        op: Op::Zext(Ty::I32, byte_v),
                    },
                    Inst {
                        result: inc32,
                        op: Op::Add(Ty::I32, byte32, one32),
                    },
                    Inst {
                        result: inc8,
                        op: Op::Trunc(Ty::I8, inc32),
                    },
                    Inst {
                        result: store_tok,
                        op: Op::Store8(MemObj("mem1"), dst_b, inc8),
                    },
                    Inst {
                        result: dst2,
                        op: Op::Add(Ty::I64, dst_b, one64),
                    },
                    Inst {
                        result: src2,
                        op: Op::Add(Ty::I64, src_b, one64),
                    },
                    Inst {
                        result: len2,
                        op: Op::Sub(Ty::I64, len_b, one64),
                    },
                ],
                term: Terminator::Br(1, vec![dst2, src2, len2]),
            },
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

// ---------------------------------------------------------------------------
// The upfilter example: the PNG up-filter shape - output[k] = input(k) +
// previous(k) positionally, the two-input pointwise map.  Structure
// mirrors mapinc exactly apart from the second input stream: a third
// cursor rides the loop, and the byte arithmetic adds the two loads.
// The entry parameter order is the audit's output-input-previous-len
// argument passing: rdi output, rsi input, rdx previous, rcx length.
// ---------------------------------------------------------------------------

pub fn upfilter_example() -> Function {
    let dst_in = 0u32;
    let src_in = 1u32;
    let prev_in = 2u32;
    let len_in = 3u32;
    let zero32 = 4u32;
    let zero64 = 5u32;
    let one64 = 6u32;
    let dst_p = 7u32;
    let src_p = 8u32;
    let prev_p = 9u32;
    let len_p = 10u32;
    let is_zero = 11u32;
    let dst_b = 12u32;
    let src_b = 13u32;
    let prev_b = 14u32;
    let len_b = 15u32;
    let byte_v = 16u32;
    let pbyte_v = 17u32;
    let byte32 = 18u32;
    let pbyte32 = 19u32;
    let sum32v = 20u32;
    let sum8 = 21u32;
    let store_tok = 22u32;
    let dst2 = 23u32;
    let src2 = 24u32;
    let prev2 = 25u32;
    let len2 = 26u32;
    let acc_done = 27u32;

    let mut invariants = std::collections::HashMap::new();
    // The cursor/countdown correspondences of copy8/mapinc, one per
    // stream: every cursor advances exactly as the countdown decreases.
    for (blk, (d, sr, pv, l)) in [
        (1u32, (dst_p, src_p, prev_p, len_p)),
        (2u32, (dst_b, src_b, prev_b, len_b)),
    ] {
        invariants.insert(
            blk,
            vec![
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(sr)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(src_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(pv)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(prev_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(d)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Le(AffineExpr::Value(l), AffineExpr::Value(len_in)),
            ],
        );
    }
    Function {
        name: "upfilter".into(),
        result_ty: Ty::I32,
        mem: vec![
            MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(src_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
            MemDecl {
                obj: MemObj("mem1"),
                base: RegionTerm::Param(dst_in),
                length: RegionTerm::Param(len_in),
                readable: false,
                writable: true,
                initialized: false,
            },
            MemDecl {
                obj: MemObj("mem2"),
                base: RegionTerm::Param(prev_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
        ],
        invariants,
        contract: Some(
            "length 64..=64
abi output-input-previous-len
output[0..len] = map(k, trunc8(add32(zext32(input(k)), zext32(previous(k)))))"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([(
            1u32,
            LoopAnnotation {
                clock: LoopClock::Countdown(len_p),
                accumulator: None,
                copies: vec![],
                maps: vec![MemObj("mem1")],
            },
        )]),
        blocks: vec![
            Block {
                params: vec![
                    (dst_in, Ty::I64),
                    (src_in, Ty::I64),
                    (prev_in, Ty::I64),
                    (len_in, Ty::I64),
                ],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: zero64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                ],
                term: Terminator::Br(1, vec![dst_in, src_in, prev_in, len_in]),
            },
            Block {
                params: vec![
                    (dst_p, Ty::I64),
                    (src_p, Ty::I64),
                    (prev_p, Ty::I64),
                    (len_p, Ty::I64),
                ],
                insts: vec![Inst {
                    result: is_zero,
                    op: Op::Eq(Ty::I64, len_p, zero64),
                }],
                term: Terminator::Cbr(
                    is_zero,
                    3,
                    vec![zero32],
                    2,
                    vec![dst_p, src_p, prev_p, len_p],
                ),
            },
            Block {
                params: vec![
                    (dst_b, Ty::I64),
                    (src_b, Ty::I64),
                    (prev_b, Ty::I64),
                    (len_b, Ty::I64),
                ],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), src_b),
                    },
                    Inst {
                        result: pbyte_v,
                        op: Op::Load8(MemObj("mem2"), prev_b),
                    },
                    Inst {
                        result: byte32,
                        op: Op::Zext(Ty::I32, byte_v),
                    },
                    Inst {
                        result: pbyte32,
                        op: Op::Zext(Ty::I32, pbyte_v),
                    },
                    Inst {
                        result: sum32v,
                        op: Op::Add(Ty::I32, byte32, pbyte32),
                    },
                    Inst {
                        result: sum8,
                        op: Op::Trunc(Ty::I8, sum32v),
                    },
                    Inst {
                        result: store_tok,
                        op: Op::Store8(MemObj("mem1"), dst_b, sum8),
                    },
                    Inst {
                        result: dst2,
                        op: Op::Add(Ty::I64, dst_b, one64),
                    },
                    Inst {
                        result: src2,
                        op: Op::Add(Ty::I64, src_b, one64),
                    },
                    Inst {
                        result: prev2,
                        op: Op::Add(Ty::I64, prev_b, one64),
                    },
                    Inst {
                        result: len2,
                        op: Op::Sub(Ty::I64, len_b, one64),
                    },
                ],
                term: Terminator::Br(1, vec![dst2, src2, prev2, len2]),
            },
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

// ---------------------------------------------------------------------------
// The avgmap example: the two-input average map - output byte k is
// floor((input(k) + previous(k)) / 2), the mathematical heart of the PNG
// average filter stripped of its serial row dependency.  The halving is
// the first shift the compiler emits: the spec language's shr32one is
// the exact width-32 machine shift the audit vocabulary already decides,
// and the sum of two zero-extended bytes cannot overflow width 32, so
// the computation is exact end to end.  Everything else is the upfilter
// shape - two positional input streams, one positional output - which is
// the point: a new arithmetic operation enters the pipeline without one
// new piece of evidence machinery.

/// Core IR for the average map.  Same shape as the up filter: a loop
/// counting len down to zero, three cursors advancing.  The halved sum
/// lives in width 32 until the exact byte truncation.
pub fn avgmap_example() -> Function {
    let dst_in = 0u32;
    let src_in = 1u32;
    let prev_in = 2u32;
    let len_in = 3u32;
    let zero32 = 4u32;
    let zero64 = 5u32;
    let one64 = 6u32;
    let dst_p = 7u32;
    let src_p = 8u32;
    let prev_p = 9u32;
    let len_p = 10u32;
    let is_zero = 11u32;
    let dst_b = 12u32;
    let src_b = 13u32;
    let prev_b = 14u32;
    let len_b = 15u32;
    let byte_v = 16u32;
    let pbyte_v = 17u32;
    let byte32 = 18u32;
    let pbyte32 = 19u32;
    let sum32v = 20u32;
    let half32 = 21u32;
    let sum8 = 22u32;
    let store_tok = 23u32;
    let dst2 = 24u32;
    let src2 = 25u32;
    let prev2 = 26u32;
    let len2 = 27u32;
    let acc_done = 28u32;

    let mut invariants = std::collections::HashMap::new();
    // The cursor/countdown correspondences of the up filter, one per
    // stream: every cursor advances exactly as the countdown decreases.
    for (blk, (d, sr, pv, l)) in [
        (1u32, (dst_p, src_p, prev_p, len_p)),
        (2u32, (dst_b, src_b, prev_b, len_b)),
    ] {
        invariants.insert(
            blk,
            vec![
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(sr)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(src_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(pv)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(prev_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(d)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Le(AffineExpr::Value(l), AffineExpr::Value(len_in)),
            ],
        );
    }
    Function {
        name: "avgmap".into(),
        result_ty: Ty::I32,
        mem: vec![
            MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(src_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
            MemDecl {
                obj: MemObj("mem1"),
                base: RegionTerm::Param(dst_in),
                length: RegionTerm::Param(len_in),
                readable: false,
                writable: true,
                initialized: false,
            },
            MemDecl {
                obj: MemObj("mem2"),
                base: RegionTerm::Param(prev_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
        ],
        invariants,
        contract: Some(
            "length 64..=64
abi output-input-previous-len
output[0..len] = map(k, trunc8(shr32one(add32(zext32(input(k)), zext32(previous(k))))))"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([(
            1u32,
            LoopAnnotation {
                clock: LoopClock::Countdown(len_p),
                accumulator: None,
                copies: vec![],
                maps: vec![MemObj("mem1")],
            },
        )]),
        blocks: vec![
            Block {
                params: vec![
                    (dst_in, Ty::I64),
                    (src_in, Ty::I64),
                    (prev_in, Ty::I64),
                    (len_in, Ty::I64),
                ],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: zero64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                ],
                term: Terminator::Br(1, vec![dst_in, src_in, prev_in, len_in]),
            },
            Block {
                params: vec![
                    (dst_p, Ty::I64),
                    (src_p, Ty::I64),
                    (prev_p, Ty::I64),
                    (len_p, Ty::I64),
                ],
                insts: vec![Inst {
                    result: is_zero,
                    op: Op::Eq(Ty::I64, len_p, zero64),
                }],
                term: Terminator::Cbr(
                    is_zero,
                    3,
                    vec![zero32],
                    2,
                    vec![dst_p, src_p, prev_p, len_p],
                ),
            },
            Block {
                params: vec![
                    (dst_b, Ty::I64),
                    (src_b, Ty::I64),
                    (prev_b, Ty::I64),
                    (len_b, Ty::I64),
                ],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), src_b),
                    },
                    Inst {
                        result: pbyte_v,
                        op: Op::Load8(MemObj("mem2"), prev_b),
                    },
                    Inst {
                        result: byte32,
                        op: Op::Zext(Ty::I32, byte_v),
                    },
                    Inst {
                        result: pbyte32,
                        op: Op::Zext(Ty::I32, pbyte_v),
                    },
                    Inst {
                        result: sum32v,
                        op: Op::Add(Ty::I32, byte32, pbyte32),
                    },
                    Inst {
                        result: half32,
                        op: Op::Shr(Ty::I32, sum32v, 1),
                    },
                    Inst {
                        result: sum8,
                        op: Op::Trunc(Ty::I8, half32),
                    },
                    Inst {
                        result: store_tok,
                        op: Op::Store8(MemObj("mem1"), dst_b, sum8),
                    },
                    Inst {
                        result: dst2,
                        op: Op::Add(Ty::I64, dst_b, one64),
                    },
                    Inst {
                        result: src2,
                        op: Op::Add(Ty::I64, src_b, one64),
                    },
                    Inst {
                        result: prev2,
                        op: Op::Add(Ty::I64, prev_b, one64),
                    },
                    Inst {
                        result: len2,
                        op: Op::Sub(Ty::I64, len_b, one64),
                    },
                ],
                term: Terminator::Br(1, vec![dst2, src2, prev2, len2]),
            },
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

// ---------------------------------------------------------------------------
// The absmap example: the first sign-sensitive computation in the initial
// scope - output byte k is the absolute difference of input(k) and
// previous(k), the pixel-wise frame difference of the video coding
// primitive and the arithmetic heart of the PNG Paeth predictor stripped
// to its core.  The absolute difference is the sign-test idiom exactly as
// the hand-written Paeth migrations compute it: forward difference,
// backward difference, select on the sign.  The selection cannot be a
// branch - the bounded control-flow discipline admits no input-dependent
// edge - so the sign test lowers through test+cmovs, the one signed
// conditional move the audit vocabulary carries, whose execution-driven
// certification against the independent min/max reference is precisely
// the byte-envelope mathematics this example's zero-extended operands
// inhabit unconditionally.  The spec writes the same idiom in slice
// primitives - the sign bit is shr32(fwd, 31), the audit's own extraction
// representation - so artifact and contract meet structurally in the
// congruence closure with no new reasoning anywhere.  Everything else is
// the avgmap shape - two positional input streams, one positional
// output - which is the point: signedness enters the compiler through
// exactly one new comparison operation and no new evidence machinery.
// ---------------------------------------------------------------------------

pub fn absmap_example() -> Function {
    let dst_in = 0u32;
    let src_in = 1u32;
    let prev_in = 2u32;
    let len_in = 3u32;
    let zero32 = 4u32;
    let zero64 = 5u32;
    let one64 = 6u32;
    let dst_p = 7u32;
    let src_p = 8u32;
    let prev_p = 9u32;
    let len_p = 10u32;
    let is_zero = 11u32;
    let dst_b = 12u32;
    let src_b = 13u32;
    let prev_b = 14u32;
    let len_b = 15u32;
    let byte_v = 16u32;
    let pbyte_v = 17u32;
    let byte32 = 18u32;
    let pbyte32 = 19u32;
    let fwd32 = 20u32;
    let bwd32 = 21u32;
    let neg = 22u32;
    let abs32 = 23u32;
    let abs8 = 24u32;
    let store_tok = 25u32;
    let dst2 = 26u32;
    let src2 = 27u32;
    let prev2 = 28u32;
    let len2 = 29u32;
    let acc_done = 30u32;

    let mut invariants = std::collections::HashMap::new();
    // The cursor/countdown correspondences of the average map, one per
    // stream: every cursor advances exactly as the countdown decreases.
    for (blk, (d, sr, pv, l)) in [
        (1u32, (dst_p, src_p, prev_p, len_p)),
        (2u32, (dst_b, src_b, prev_b, len_b)),
    ] {
        invariants.insert(
            blk,
            vec![
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(sr)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(src_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(pv)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(prev_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(d)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Le(AffineExpr::Value(l), AffineExpr::Value(len_in)),
            ],
        );
    }
    Function {
        name: "absmap".into(),
        result_ty: Ty::I32,
        mem: vec![
            MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(src_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
            MemDecl {
                obj: MemObj("mem1"),
                base: RegionTerm::Param(dst_in),
                length: RegionTerm::Param(len_in),
                readable: false,
                writable: true,
                initialized: false,
            },
            MemDecl {
                obj: MemObj("mem2"),
                base: RegionTerm::Param(prev_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
        ],
        invariants,
        // The spec spells the absolute difference in the sign-test idiom
        // itself: the condition is the forward difference's bit 31 -
        // shr32(fwd, 31), exactly the extraction the audit's cmovs
        // semantics produces - so artifact and contract are the same
        // mathematical object in the same structural form, the discipline
        // the clamp example established for the unsigned comparisons.
        contract: Some(
            "length 64..=64
abi output-input-previous-len
output[0..len] = map(k, trunc8(select32(shr32(sub32(zext32(input(k)), zext32(previous(k))), 31), sub32(const32(0), sub32(zext32(input(k)), zext32(previous(k)))), sub32(zext32(input(k)), zext32(previous(k))))))"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([(
            1u32,
            LoopAnnotation {
                clock: LoopClock::Countdown(len_p),
                accumulator: None,
                copies: vec![],
                maps: vec![MemObj("mem1")],
            },
        )]),
        blocks: vec![
            Block {
                params: vec![
                    (dst_in, Ty::I64),
                    (src_in, Ty::I64),
                    (prev_in, Ty::I64),
                    (len_in, Ty::I64),
                ],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: zero64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                ],
                term: Terminator::Br(1, vec![dst_in, src_in, prev_in, len_in]),
            },
            Block {
                params: vec![
                    (dst_p, Ty::I64),
                    (src_p, Ty::I64),
                    (prev_p, Ty::I64),
                    (len_p, Ty::I64),
                ],
                insts: vec![Inst {
                    result: is_zero,
                    op: Op::Eq(Ty::I64, len_p, zero64),
                }],
                term: Terminator::Cbr(
                    is_zero,
                    3,
                    vec![zero32],
                    2,
                    vec![dst_p, src_p, prev_p, len_p],
                ),
            },
            Block {
                params: vec![
                    (dst_b, Ty::I64),
                    (src_b, Ty::I64),
                    (prev_b, Ty::I64),
                    (len_b, Ty::I64),
                ],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), src_b),
                    },
                    Inst {
                        result: pbyte_v,
                        op: Op::Load8(MemObj("mem2"), prev_b),
                    },
                    Inst {
                        result: byte32,
                        op: Op::Zext(Ty::I32, byte_v),
                    },
                    Inst {
                        result: pbyte32,
                        op: Op::Zext(Ty::I32, pbyte_v),
                    },
                    Inst {
                        result: fwd32,
                        op: Op::Sub(Ty::I32, byte32, pbyte32),
                    },
                    Inst {
                        result: bwd32,
                        op: Op::Sub(Ty::I32, zero32, fwd32),
                    },
                    // the comparison immediately precedes the select -
                    // the fusion discipline the cmov lowering requires.
                    Inst {
                        result: neg,
                        op: Op::Slt(Ty::I32, fwd32, zero32),
                    },
                    Inst {
                        result: abs32,
                        op: Op::Select(Ty::I32, neg, bwd32, fwd32),
                    },
                    Inst {
                        result: abs8,
                        op: Op::Trunc(Ty::I8, abs32),
                    },
                    Inst {
                        result: store_tok,
                        op: Op::Store8(MemObj("mem1"), dst_b, abs8),
                    },
                    Inst {
                        result: dst2,
                        op: Op::Add(Ty::I64, dst_b, one64),
                    },
                    Inst {
                        result: src2,
                        op: Op::Add(Ty::I64, src_b, one64),
                    },
                    Inst {
                        result: prev2,
                        op: Op::Add(Ty::I64, prev_b, one64),
                    },
                    Inst {
                        result: len2,
                        op: Op::Sub(Ty::I64, len_b, one64),
                    },
                ],
                term: Terminator::Br(1, vec![dst2, src2, prev2, len2]),
            },
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

// ---------------------------------------------------------------------------
// The scanmap example: the first recurrence the compiler emits - output
// byte k is the cumulative byte sum of input positions 0..=k, the PNG
// sub filter at unit stride stripped to its arithmetic heart.  The
// recurrence rides a register: the loop carries the running width-32 sum
// exactly as the contract's own fold accumulates it, storing the low
// byte each iteration.  Nothing reads the output back - the register
// already holds what the sub filter's memory readback would reconstruct,
// so the memory discipline is the pointwise maps' own unchanged.  The
// spec writes the scan as the stride-one shape of the hand-written sub4
// certificate: a named fold whose bound is the map position plus one,
// the byte truncation applied once at the output fact.  The accumulator
// correspondence is the contract's own recurrence at the partial range,
// and the map correspondence is the contract's own output fact at the
// completed-iteration count - the sum32 and mapinc annotations in one
// loop, no new evidence shape anywhere.
// ---------------------------------------------------------------------------

pub fn scanmap_example() -> Function {
    let dst_in = 0u32;
    let src_in = 1u32;
    let len_in = 2u32;
    let zero32 = 3u32;
    let zero64 = 4u32;
    let one64 = 5u32;
    let dst_p = 6u32;
    let src_p = 7u32;
    let len_p = 8u32;
    let acc_p = 9u32;
    let is_zero = 10u32;
    let dst_b = 11u32;
    let src_b = 12u32;
    let len_b = 13u32;
    let acc_b = 14u32;
    let byte_v = 15u32;
    let byte32 = 16u32;
    let sum32v = 17u32;
    let out8 = 18u32;
    let store_tok = 19u32;
    let dst2 = 20u32;
    let src2 = 21u32;
    let len2 = 22u32;
    let acc_done = 23u32;

    let mut invariants = std::collections::HashMap::new();
    // The cursor/countdown correspondences of mapinc: both cursors
    // advance exactly as the countdown decreases.
    for (blk, (d, sr, l)) in [(1u32, (dst_p, src_p, len_p)), (2u32, (dst_b, src_b, len_b))] {
        invariants.insert(
            blk,
            vec![
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(sr)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(src_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(d)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Le(AffineExpr::Value(l), AffineExpr::Value(len_in)),
            ],
        );
    }
    Function {
        name: "scanmap".into(),
        result_ty: Ty::I32,
        mem: vec![
            MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(src_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
            MemDecl {
                obj: MemObj("mem1"),
                base: RegionTerm::Param(dst_in),
                length: RegionTerm::Param(len_in),
                readable: false,
                writable: true,
                initialized: false,
            },
        ],
        invariants,
        contract: Some(
            "length 64..=64
abi output-input-len
def scanpart = fold(i, 0, k + 1, const32(0), add32(acc, zext32(input(i))))
output[0..len] = map(k, trunc8(scanpart))"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([(
            1u32,
            LoopAnnotation {
                clock: LoopClock::Countdown(len_p),
                accumulator: Some((acc_p, "scanpart".into())),
                copies: vec![],
                maps: vec![MemObj("mem1")],
            },
        )]),
        blocks: vec![
            // block 0 - entry: hoist constants, enter the loop check with
            // a zero running sum.
            Block {
                params: vec![(dst_in, Ty::I64), (src_in, Ty::I64), (len_in, Ty::I64)],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: zero64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                ],
                term: Terminator::Br(1, vec![dst_in, src_in, len_in, zero32]),
            },
            // block 1 - the loop check.
            Block {
                params: vec![
                    (dst_p, Ty::I64),
                    (src_p, Ty::I64),
                    (len_p, Ty::I64),
                    (acc_p, Ty::I32),
                ],
                insts: vec![Inst {
                    result: is_zero,
                    op: Op::Eq(Ty::I64, len_p, zero64),
                }],
                term: Terminator::Cbr(
                    is_zero,
                    3,
                    vec![zero32],
                    2,
                    vec![dst_p, src_p, len_p, acc_p],
                ),
            },
            // block 2 - the loop body: load the input byte, accumulate at
            // width 32, store the low byte, carry the wide sum forward.
            Block {
                params: vec![
                    (dst_b, Ty::I64),
                    (src_b, Ty::I64),
                    (len_b, Ty::I64),
                    (acc_b, Ty::I32),
                ],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), src_b),
                    },
                    Inst {
                        result: byte32,
                        op: Op::Zext(Ty::I32, byte_v),
                    },
                    Inst {
                        result: sum32v,
                        op: Op::Add(Ty::I32, acc_b, byte32),
                    },
                    Inst {
                        result: out8,
                        op: Op::Trunc(Ty::I8, sum32v),
                    },
                    Inst {
                        result: store_tok,
                        op: Op::Store8(MemObj("mem1"), dst_b, out8),
                    },
                    Inst {
                        result: dst2,
                        op: Op::Add(Ty::I64, dst_b, one64),
                    },
                    Inst {
                        result: src2,
                        op: Op::Add(Ty::I64, src_b, one64),
                    },
                    Inst {
                        result: len2,
                        op: Op::Sub(Ty::I64, len_b, one64),
                    },
                ],
                term: Terminator::Br(1, vec![dst2, src2, len2, sum32v]),
            },
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

// ---------------------------------------------------------------------------
// The subscan example: the first memory-carried recurrence the compiler
// emits - the true PNG sub-filter shape at unit stride.  Output byte k
// is the cumulative byte sum of input positions 0..=k, exactly the
// scanmap contract, but the machine carries the recurrence in MEMORY,
// not in a register: a straight-line peel copies input[0] to output[0],
// and the loop reads the output byte one position back through a
// trailing cursor, adds the input byte at width 32, and stores the low
// byte.  Nothing about the contract changes - the readback is the
// implementation's own business, and the write-chain discipline of the
// audit is what proves the loaded byte is the scan the contract
// describes.  The countdown measures len-1 iterations (the peel did the
// first), the write and input cursors carry the peel's intercept, and
// the readback cursor trails the write cursor by exactly one position.
// ---------------------------------------------------------------------------

pub fn subscan_example() -> Function {
    let dst_in = 0u32;
    let src_in = 1u32;
    let len_in = 2u32;
    let zero32 = 3u32;
    let zero64 = 4u32;
    let one64 = 5u32;
    let peel_v = 6u32;
    let peel_tok = 7u32;
    let dst1 = 8u32;
    let src1 = 9u32;
    let len1 = 10u32;
    let dst_p = 11u32;
    let src_p = 12u32;
    let len_p = 13u32;
    let rd_p = 14u32;
    let is_zero = 15u32;
    let dst_b = 16u32;
    let src_b = 17u32;
    let len_b = 18u32;
    let rd_b = 19u32;
    let byte_v = 20u32;
    let byte32 = 21u32;
    let rb_v = 22u32;
    let rb32 = 23u32;
    let sum32v = 24u32;
    let out8 = 25u32;
    let store_tok = 26u32;
    let dst2 = 27u32;
    let src2 = 28u32;
    let len2 = 29u32;
    let rd2 = 30u32;
    let acc_done = 31u32;

    let mut invariants = std::collections::HashMap::new();
    // the entry precondition the contract's length domain guarantees:
    // len is at least one, so the peeled first position exists.  The
    // fact is the compiler's own knowledge restated as a hypothesis -
    // never trusted, the audit re-derives everything from the artifact.
    invariants.insert(
        0u32,
        vec![InvFact::Le(AffineExpr::Const(1), AffineExpr::Value(len_in))],
    );
    // The cursor/countdown correspondences of scanmap carry over
    // unchanged for the write and input cursors - the peel advances
    // both cursors exactly as it shortens the countdown, so both sums
    // are preserved.  The readback cursor trails by one position: its
    // sum with the countdown plus one is the output end.  The countdown
    // never reaches len_in in the loop because the peel consumed the
    // first iteration - the tighter bound is what places the readback
    // inside the output region.
    for (blk, (d, sr, l, rd)) in [
        (1u32, (dst_p, src_p, len_p, rd_p)),
        (2u32, (dst_b, src_b, len_b, rd_b)),
    ] {
        invariants.insert(
            blk,
            vec![
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(sr)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(src_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(d)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Add(
                            Box::new(AffineExpr::Value(rd)),
                            Box::new(AffineExpr::Value(l)),
                        )),
                        Box::new(AffineExpr::Const(1)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Le(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(l)),
                        Box::new(AffineExpr::Const(1)),
                    ),
                    AffineExpr::Value(len_in),
                ),
            ],
        );
    }
    Function {
        name: "subscan".into(),
        result_ty: Ty::I32,
        mem: vec![
            MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(src_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
            // the output object is read back inside the writing loop -
            // one declaration carrying both permissions, initialized
            // dynamically by the loop's own writes: the static
            // discipline admits the shape as an approximation, and the
            // artifact audit decides whether the reads actually consume
            // bytes the writes established.
            MemDecl {
                obj: MemObj("mem1"),
                base: RegionTerm::Param(dst_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: true,
                initialized: false,
            },
        ],
        invariants,
        contract: Some(
            "length 64..=64
abi output-input-len
def scanpart = fold(i, 0, k + 1, const32(0), add32(acc, zext32(input(i))))
output[0..len] = map(k, trunc8(scanpart))"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([(
            1u32,
            LoopAnnotation {
                clock: LoopClock::Countdown(len_p),
                // no accumulator correspondence - the recurrence rides
                // memory, not a register.
                accumulator: None,
                copies: vec![],
                maps: vec![MemObj("mem1")],
            },
        )]),
        blocks: vec![
            // block 0 - entry: peel the first position straight-line.
            // input[0] copies to output[0] byte-for-byte (the scan's
            // first position is the byte itself), both cursors advance
            // and the countdown shortens; the readback cursor starts at
            // the output base exactly as the write cursor did before
            // the peel.
            Block {
                params: vec![(dst_in, Ty::I64), (src_in, Ty::I64), (len_in, Ty::I64)],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: zero64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                    Inst {
                        result: peel_v,
                        op: Op::Load8(MemObj("mem0"), src_in),
                    },
                    Inst {
                        result: peel_tok,
                        op: Op::Store8(MemObj("mem1"), dst_in, peel_v),
                    },
                    Inst {
                        result: dst1,
                        op: Op::Add(Ty::I64, dst_in, one64),
                    },
                    Inst {
                        result: src1,
                        op: Op::Add(Ty::I64, src_in, one64),
                    },
                    Inst {
                        result: len1,
                        op: Op::Sub(Ty::I64, len_in, one64),
                    },
                ],
                term: Terminator::Br(1, vec![dst1, src1, len1, dst_in]),
            },
            // block 1 - the loop check.
            Block {
                params: vec![
                    (dst_p, Ty::I64),
                    (src_p, Ty::I64),
                    (len_p, Ty::I64),
                    (rd_p, Ty::I64),
                ],
                insts: vec![Inst {
                    result: is_zero,
                    op: Op::Eq(Ty::I64, len_p, zero64),
                }],
                term: Terminator::Cbr(is_zero, 3, vec![zero32], 2, vec![dst_p, src_p, len_p, rd_p]),
            },
            // block 2 - the loop body: load the input byte, read the
            // output byte one position back, accumulate at width 32,
            // store the low byte.  Every cursor advances, the countdown
            // decreases.
            Block {
                params: vec![
                    (dst_b, Ty::I64),
                    (src_b, Ty::I64),
                    (len_b, Ty::I64),
                    (rd_b, Ty::I64),
                ],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), src_b),
                    },
                    Inst {
                        result: byte32,
                        op: Op::Zext(Ty::I32, byte_v),
                    },
                    Inst {
                        result: rb_v,
                        op: Op::Load8(MemObj("mem1"), rd_b),
                    },
                    Inst {
                        result: rb32,
                        op: Op::Zext(Ty::I32, rb_v),
                    },
                    Inst {
                        result: sum32v,
                        op: Op::Add(Ty::I32, rb32, byte32),
                    },
                    Inst {
                        result: out8,
                        op: Op::Trunc(Ty::I8, sum32v),
                    },
                    Inst {
                        result: store_tok,
                        op: Op::Store8(MemObj("mem1"), dst_b, out8),
                    },
                    Inst {
                        result: dst2,
                        op: Op::Add(Ty::I64, dst_b, one64),
                    },
                    Inst {
                        result: src2,
                        op: Op::Add(Ty::I64, src_b, one64),
                    },
                    Inst {
                        result: len2,
                        op: Op::Sub(Ty::I64, len_b, one64),
                    },
                    Inst {
                        result: rd2,
                        op: Op::Add(Ty::I64, rd_b, one64),
                    },
                ],
                term: Terminator::Br(1, vec![dst2, src2, len2, rd2]),
            },
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

// ---------------------------------------------------------------------------
// The subscan4 example: the strided memory-carried recurrence - the PNG
// sub filter at bytes-per-pixel four exactly as the hand-written sub4
// certificate carries it.  Output byte k is the strided cumulative sum
// input(k) + input(k-4) + input(k-8) + ... down the lane, computed by
// reading the output byte four positions back.  The peel copies the
// first four positions straight-line - on the lanes themselves the
// scan's first step is the byte alone - and the loop trails the write
// cursor by exactly the stride.  The contract is the lane-decomposed
// fold of the hand-written certificate verbatim: the position k
// decomposes into lane and step by the division arithmetic, and the
// audit's congruence closes the recurrence step exactly as it does for
// the hand-written machine - the compiler's part is only ever the
// affine cursor arithmetic, which the stride does not change.
// ---------------------------------------------------------------------------

pub fn subscan4_example() -> Function {
    let dst_in = 0u32;
    let src_in = 1u32;
    let len_in = 2u32;
    let zero32 = 3u32;
    let zero64 = 4u32;
    let one64 = 5u32;
    let four64 = 6u32;
    let ld0 = 7u32;
    let st0 = 8u32;
    let s1 = 9u32;
    let d1 = 10u32;
    let ld1 = 11u32;
    let st1 = 12u32;
    let s2 = 13u32;
    let d2 = 14u32;
    let ld2 = 15u32;
    let st2 = 16u32;
    let s3 = 17u32;
    let d3 = 18u32;
    let ld3 = 19u32;
    let st3 = 20u32;
    let s4 = 21u32;
    let d4 = 22u32;
    let len1 = 23u32;
    let dst_p = 24u32;
    let src_p = 25u32;
    let len_p = 26u32;
    let rd_p = 27u32;
    let is_zero = 28u32;
    let dst_b = 29u32;
    let src_b = 30u32;
    let len_b = 31u32;
    let rd_b = 32u32;
    let byte_v = 33u32;
    let byte32 = 34u32;
    let rb_v = 35u32;
    let rb32 = 36u32;
    let sum32v = 37u32;
    let out8 = 38u32;
    let store_tok = 39u32;
    let dst2 = 40u32;
    let src2 = 41u32;
    let len2 = 42u32;
    let rd2 = 43u32;
    let acc_done = 44u32;

    let mut invariants = std::collections::HashMap::new();
    // the entry precondition the contract's length domain guarantees:
    // len is at least the stride, so the peeled lane positions exist
    invariants.insert(
        0u32,
        vec![InvFact::Le(AffineExpr::Const(4), AffineExpr::Value(len_in))],
    );
    // The cursor correspondences of the unit-stride scan with the
    // stride as the intercept: the peel advances both cursors exactly
    // as it shortens the countdown, so both sums are preserved; the
    // readback cursor trails by the stride exactly.
    for (blk, (d, sr, l, rd)) in [
        (1u32, (dst_p, src_p, len_p, rd_p)),
        (2u32, (dst_b, src_b, len_b, rd_b)),
    ] {
        invariants.insert(
            blk,
            vec![
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(sr)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(src_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(d)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Add(
                            Box::new(AffineExpr::Value(rd)),
                            Box::new(AffineExpr::Value(l)),
                        )),
                        Box::new(AffineExpr::Const(4)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Le(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(l)),
                        Box::new(AffineExpr::Const(4)),
                    ),
                    AffineExpr::Value(len_in),
                ),
            ],
        );
    }
    let peel = |result: u32,
                tok: u32,
                src_at: u32,
                dst_at: u32,
                next_src: u32,
                next_dst: u32,
                one: u32|
     -> Vec<Inst> {
        vec![
            Inst {
                result,
                op: Op::Load8(MemObj("mem0"), src_at),
            },
            Inst {
                result: tok,
                op: Op::Store8(MemObj("mem1"), dst_at, result),
            },
            Inst {
                result: next_src,
                op: Op::Add(Ty::I64, src_at, one),
            },
            Inst {
                result: next_dst,
                op: Op::Add(Ty::I64, dst_at, one),
            },
        ]
    };
    let mut entry_insts = vec![
        Inst {
            result: zero32,
            op: Op::Const(Ty::I32, 0),
        },
        Inst {
            result: zero64,
            op: Op::Const(Ty::I64, 0),
        },
        Inst {
            result: one64,
            op: Op::Const(Ty::I64, 1),
        },
        Inst {
            result: four64,
            op: Op::Const(Ty::I64, 4),
        },
    ];
    // the peel: four positions copied straight-line, the cursors
    // advancing one position per copy exactly as the machine increments
    entry_insts.extend(peel(ld0, st0, src_in, dst_in, s1, d1, one64));
    entry_insts.extend(peel(ld1, st1, s1, d1, s2, d2, one64));
    entry_insts.extend(peel(ld2, st2, s2, d2, s3, d3, one64));
    entry_insts.extend(peel(ld3, st3, s3, d3, s4, d4, one64));
    entry_insts.push(Inst {
        result: len1,
        op: Op::Sub(Ty::I64, len_in, four64),
    });
    Function {
        name: "subscan4".into(),
        result_ty: Ty::I32,
        mem: vec![
            MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(src_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
            MemDecl {
                obj: MemObj("mem1"),
                base: RegionTerm::Param(dst_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: true,
                initialized: false,
            },
        ],
        invariants,
        contract: Some(
            "length 64..=64
abi output-input-len
def lane = fold(m, 0, k / 4 + 1, const32(0), add32(acc, zext32(input(k - (k / 4) * 4 + m * 4))))
output[0..len] = map(k, trunc8(lane))"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([(
            1u32,
            LoopAnnotation {
                clock: LoopClock::Countdown(len_p),
                accumulator: None,
                copies: vec![],
                maps: vec![MemObj("mem1")],
            },
        )]),
        blocks: vec![
            Block {
                params: vec![(dst_in, Ty::I64), (src_in, Ty::I64), (len_in, Ty::I64)],
                insts: entry_insts,
                term: Terminator::Br(1, vec![d4, s4, len1, dst_in]),
            },
            // block 1 - the loop check.
            Block {
                params: vec![
                    (dst_p, Ty::I64),
                    (src_p, Ty::I64),
                    (len_p, Ty::I64),
                    (rd_p, Ty::I64),
                ],
                insts: vec![Inst {
                    result: is_zero,
                    op: Op::Eq(Ty::I64, len_p, zero64),
                }],
                term: Terminator::Cbr(is_zero, 3, vec![zero32], 2, vec![dst_p, src_p, len_p, rd_p]),
            },
            // block 2 - the loop body: load the input byte, read the
            // output byte one stride back, accumulate at width 32,
            // store the low byte.  Every cursor advances, the countdown
            // decreases.
            Block {
                params: vec![
                    (dst_b, Ty::I64),
                    (src_b, Ty::I64),
                    (len_b, Ty::I64),
                    (rd_b, Ty::I64),
                ],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), src_b),
                    },
                    Inst {
                        result: byte32,
                        op: Op::Zext(Ty::I32, byte_v),
                    },
                    Inst {
                        result: rb_v,
                        op: Op::Load8(MemObj("mem1"), rd_b),
                    },
                    Inst {
                        result: rb32,
                        op: Op::Zext(Ty::I32, rb_v),
                    },
                    Inst {
                        result: sum32v,
                        op: Op::Add(Ty::I32, rb32, byte32),
                    },
                    Inst {
                        result: out8,
                        op: Op::Trunc(Ty::I8, sum32v),
                    },
                    Inst {
                        result: store_tok,
                        op: Op::Store8(MemObj("mem1"), dst_b, out8),
                    },
                    Inst {
                        result: dst2,
                        op: Op::Add(Ty::I64, dst_b, one64),
                    },
                    Inst {
                        result: src2,
                        op: Op::Add(Ty::I64, src_b, one64),
                    },
                    Inst {
                        result: len2,
                        op: Op::Sub(Ty::I64, len_b, one64),
                    },
                    Inst {
                        result: rd2,
                        op: Op::Add(Ty::I64, rd_b, one64),
                    },
                ],
                term: Terminator::Br(1, vec![dst2, src2, len2, rd2]),
            },
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

// ---------------------------------------------------------------------------
// The avgscan example: the first NON-TELESCOPING recurrence the
// compiler emits - the arithmetic heart of the PNG average predictor,
// exactly the hand-written avg migration's certificate shape.  The scan
// recurrences telescope: their folds sum input positions only, so the
// recurrence step is the fold-unfolding congruence exactly.  The
// average does not - the fold step mixes the input byte with the
// accumulator's own halved value, shr32one(and32(acc, 255)), a genuine
// nonlinear recurrence.  The mask placement is the spec design the
// migration validates: the accumulator is masked BEFORE halving, so
// the recurrence arithmetic is exact at width 32 - no byte-boundedness
// lemma is anywhere needed, because nothing ever truncates the
// accumulator.  The machine is the register-carried shape of the scan
// map: the accumulator lives in a register across the loop, masked and
// halved at width 32 each iteration exactly as the spec step reads,
// and only the stored byte is truncated.  (The memory-carried shape -
// reading the previous output byte back - does not close for the
// average the way it does for the scan: the shift does not commute
// with truncation, so the readback byte cannot substitute for the
// accumulator without a byte-boundedness lemma the audit does not
// carry.  Even the hand-written migrations never close that shape
// inductively - the multi-row stream certificates unroll the
// recurrence positionally instead.  The register-carried shape is the
// honest one.)
// ---------------------------------------------------------------------------

pub fn avgscan_example() -> Function {
    let dst_in = 0u32;
    let src_in = 1u32;
    let len_in = 2u32;
    let zero32 = 3u32;
    let zero64 = 4u32;
    let one64 = 5u32;
    let mask255 = 6u32;
    let dst_p = 7u32;
    let src_p = 8u32;
    let len_p = 9u32;
    let acc_p = 10u32;
    let is_zero = 11u32;
    let dst_b = 12u32;
    let src_b = 13u32;
    let len_b = 14u32;
    let acc_b = 15u32;
    let byte_v = 16u32;
    let byte32 = 17u32;
    let masked = 18u32;
    let halved = 19u32;
    let sum32v = 20u32;
    let out8 = 21u32;
    let store_tok = 22u32;
    let dst2 = 23u32;
    let src2 = 24u32;
    let len2 = 25u32;
    let acc_done = 26u32;

    let mut invariants = std::collections::HashMap::new();
    // The cursor/countdown correspondences of the scan map exactly -
    // the recurrence arithmetic lives in the accumulator, never in the
    // control flow or the cursors.
    for (blk, (d, sr, l)) in [(1u32, (dst_p, src_p, len_p)), (2u32, (dst_b, src_b, len_b))] {
        invariants.insert(
            blk,
            vec![
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(sr)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(src_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(d)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Le(AffineExpr::Value(l), AffineExpr::Value(len_in)),
            ],
        );
    }
    Function {
        name: "avgscan".into(),
        result_ty: Ty::I32,
        mem: vec![
            MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(src_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
            MemDecl {
                obj: MemObj("mem1"),
                base: RegionTerm::Param(dst_in),
                length: RegionTerm::Param(len_in),
                readable: false,
                writable: true,
                initialized: false,
            },
        ],
        invariants,
        contract: Some(
            "length 64..=64
abi output-input-len
def avgscan = fold(j, 0, k + 1, const32(0), add32(zext32(input(j)), shr32one(and32(acc, 255))))
output[0..len] = map(k, trunc8(avgscan))"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([(
            1u32,
            LoopAnnotation {
                clock: LoopClock::Countdown(len_p),
                accumulator: Some((acc_p, "avgscan".into())),
                copies: vec![],
                maps: vec![MemObj("mem1")],
            },
        )]),
        blocks: vec![
            // block 0 - entry: hoist constants, enter the loop check with
            // the fold's initial accumulator.
            Block {
                params: vec![(dst_in, Ty::I64), (src_in, Ty::I64), (len_in, Ty::I64)],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: zero64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                    Inst {
                        result: mask255,
                        op: Op::Const(Ty::I32, 255),
                    },
                ],
                term: Terminator::Br(1, vec![dst_in, src_in, len_in, zero32]),
            },
            // block 1 - the loop check.
            Block {
                params: vec![
                    (dst_p, Ty::I64),
                    (src_p, Ty::I64),
                    (len_p, Ty::I64),
                    (acc_p, Ty::I32),
                ],
                insts: vec![Inst {
                    result: is_zero,
                    op: Op::Eq(Ty::I64, len_p, zero64),
                }],
                term: Terminator::Cbr(
                    is_zero,
                    3,
                    vec![zero32],
                    2,
                    vec![dst_p, src_p, len_p, acc_p],
                ),
            },
            // block 2 - the loop body: load the input byte, mask the
            // accumulator to a byte and halve it - the exact spec step
            // shr32one(and32(acc, 255)) - add the byte at width 32,
            // store the low byte, carry the unmasked sum forward.  The
            // accumulator is never truncated in the recurrence path:
            // the mask the spec applies before halving is the only
            // narrowing, and the machine performs it verbatim.
            Block {
                params: vec![
                    (dst_b, Ty::I64),
                    (src_b, Ty::I64),
                    (len_b, Ty::I64),
                    (acc_b, Ty::I32),
                ],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), src_b),
                    },
                    Inst {
                        result: byte32,
                        op: Op::Zext(Ty::I32, byte_v),
                    },
                    Inst {
                        result: masked,
                        op: Op::And(Ty::I32, acc_b, mask255),
                    },
                    Inst {
                        result: halved,
                        op: Op::Shr(Ty::I32, masked, 1),
                    },
                    Inst {
                        result: sum32v,
                        op: Op::Add(Ty::I32, byte32, halved),
                    },
                    Inst {
                        result: out8,
                        op: Op::Trunc(Ty::I8, sum32v),
                    },
                    Inst {
                        result: store_tok,
                        op: Op::Store8(MemObj("mem1"), dst_b, out8),
                    },
                    Inst {
                        result: dst2,
                        op: Op::Add(Ty::I64, dst_b, one64),
                    },
                    Inst {
                        result: src2,
                        op: Op::Add(Ty::I64, src_b, one64),
                    },
                    Inst {
                        result: len2,
                        op: Op::Sub(Ty::I64, len_b, one64),
                    },
                ],
                term: Terminator::Br(1, vec![dst2, src2, len2, sum32v]),
            },
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

// ---------------------------------------------------------------------------
// The avgfilter example: the memory-carried nonlinear recurrence - the
// true PNG average filter shape at unit stride, output byte k being
// input(k) plus half the previous output byte, the halve seeing the
// masked accumulator exactly as the spec step reads.  The scan
// recurrences close memory-carried because truncation distributes over
// addition; the average does not, because the shift does not commute
// with truncation - bit eight of the accumulator is bit seven after
// the halve, inside the low byte the readback carries.  What closes
// the recurrence instead is the spec design the hand-written average
// migration validates: the mask narrows the accumulator BEFORE the
// halve, so the readback's zext-of-trunc IS the spec's and-with-255 -
// one bitvector operation written two ways, joined by the audit's
// congruence bridge without either spelling rewriting anywhere.  The
// machine shape is the unit-stride
// scan's own: a straight-line peel writes the first position (the
// fold's first step is the byte alone, the initial accumulator halving
// to zero), the loop trails the write cursor by one position, and the
// recurrence rides memory with no register accumulator anywhere.
// ---------------------------------------------------------------------------

pub fn avgfilter_example() -> Function {
    let dst_in = 0u32;
    let src_in = 1u32;
    let len_in = 2u32;
    let zero32 = 3u32;
    let zero64 = 4u32;
    let one64 = 5u32;
    let peel_v = 6u32;
    let peel_tok = 7u32;
    let dst1 = 8u32;
    let src1 = 9u32;
    let len1 = 10u32;
    let dst_p = 11u32;
    let src_p = 12u32;
    let len_p = 13u32;
    let rd_p = 14u32;
    let is_zero = 15u32;
    let dst_b = 16u32;
    let src_b = 17u32;
    let len_b = 18u32;
    let rd_b = 19u32;
    let byte_v = 20u32;
    let byte32 = 21u32;
    let rb_v = 22u32;
    let rb32 = 23u32;
    let half = 24u32;
    let sum32v = 25u32;
    let out8 = 26u32;
    let store_tok = 27u32;
    let dst2 = 28u32;
    let src2 = 29u32;
    let len2 = 30u32;
    let rd2 = 31u32;
    let acc_done = 32u32;

    let mut invariants = std::collections::HashMap::new();
    invariants.insert(
        0u32,
        vec![InvFact::Le(AffineExpr::Const(1), AffineExpr::Value(len_in))],
    );
    // the cursor correspondences of the unit-stride scan exactly - the
    // recurrence arithmetic lives in the stored value, never in the
    // control flow or the cursors
    for (blk, (d, sr, l, rd)) in [
        (1u32, (dst_p, src_p, len_p, rd_p)),
        (2u32, (dst_b, src_b, len_b, rd_b)),
    ] {
        invariants.insert(
            blk,
            vec![
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(sr)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(src_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(d)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Add(
                            Box::new(AffineExpr::Value(rd)),
                            Box::new(AffineExpr::Value(l)),
                        )),
                        Box::new(AffineExpr::Const(1)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Le(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(l)),
                        Box::new(AffineExpr::Const(1)),
                    ),
                    AffineExpr::Value(len_in),
                ),
            ],
        );
    }
    Function {
        name: "avgfilter".into(),
        result_ty: Ty::I32,
        mem: vec![
            MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(src_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
            MemDecl {
                obj: MemObj("mem1"),
                base: RegionTerm::Param(dst_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: true,
                initialized: false,
            },
        ],
        invariants,
        contract: Some(
            "length 64..=64
abi output-input-len
def avgfilt = fold(j, 0, k + 1, const32(0), add32(zext32(input(j)), shr32one(and32(acc, 255))))
output[0..len] = map(k, trunc8(avgfilt))"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([(
            1u32,
            LoopAnnotation {
                clock: LoopClock::Countdown(len_p),
                accumulator: None,
                copies: vec![],
                maps: vec![MemObj("mem1")],
            },
        )]),
        blocks: vec![
            // block 0 - entry: peel the first position straight-line.
            Block {
                params: vec![(dst_in, Ty::I64), (src_in, Ty::I64), (len_in, Ty::I64)],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: zero64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                    Inst {
                        result: peel_v,
                        op: Op::Load8(MemObj("mem0"), src_in),
                    },
                    Inst {
                        result: peel_tok,
                        op: Op::Store8(MemObj("mem1"), dst_in, peel_v),
                    },
                    Inst {
                        result: dst1,
                        op: Op::Add(Ty::I64, dst_in, one64),
                    },
                    Inst {
                        result: src1,
                        op: Op::Add(Ty::I64, src_in, one64),
                    },
                    Inst {
                        result: len1,
                        op: Op::Sub(Ty::I64, len_in, one64),
                    },
                ],
                term: Terminator::Br(1, vec![dst1, src1, len1, dst_in]),
            },
            // block 1 - the loop check.
            Block {
                params: vec![
                    (dst_p, Ty::I64),
                    (src_p, Ty::I64),
                    (len_p, Ty::I64),
                    (rd_p, Ty::I64),
                ],
                insts: vec![Inst {
                    result: is_zero,
                    op: Op::Eq(Ty::I64, len_p, zero64),
                }],
                term: Terminator::Cbr(is_zero, 3, vec![zero32], 2, vec![dst_p, src_p, len_p, rd_p]),
            },
            // block 2 - the loop body: load the input byte, read the
            // output byte one position back, halve it at width 32, add
            // at width 32, store the low byte.  The readback byte is
            // already a byte - the zext-of-trunc the load semantics
            // produces IS the spec's mask, so the recurrence path
            // carries no mask instruction anywhere: the shift operates
            // on the readback byte's zero-extension directly, the
            // recurrence arithmetic exact by the spec design rather
            // than by any instruction here.  (The byte mask the
            // truncations lower to is the output-width discipline of
            // the store, never the recurrence's mask.)
            Block {
                params: vec![
                    (dst_b, Ty::I64),
                    (src_b, Ty::I64),
                    (len_b, Ty::I64),
                    (rd_b, Ty::I64),
                ],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), src_b),
                    },
                    Inst {
                        result: byte32,
                        op: Op::Zext(Ty::I32, byte_v),
                    },
                    Inst {
                        result: rb_v,
                        op: Op::Load8(MemObj("mem1"), rd_b),
                    },
                    Inst {
                        result: rb32,
                        op: Op::Zext(Ty::I32, rb_v),
                    },
                    Inst {
                        result: half,
                        op: Op::Shr(Ty::I32, rb32, 1),
                    },
                    Inst {
                        result: sum32v,
                        op: Op::Add(Ty::I32, byte32, half),
                    },
                    Inst {
                        result: out8,
                        op: Op::Trunc(Ty::I8, sum32v),
                    },
                    Inst {
                        result: store_tok,
                        op: Op::Store8(MemObj("mem1"), dst_b, out8),
                    },
                    Inst {
                        result: dst2,
                        op: Op::Add(Ty::I64, dst_b, one64),
                    },
                    Inst {
                        result: src2,
                        op: Op::Add(Ty::I64, src_b, one64),
                    },
                    Inst {
                        result: len2,
                        op: Op::Sub(Ty::I64, len_b, one64),
                    },
                    Inst {
                        result: rd2,
                        op: Op::Add(Ty::I64, rd_b, one64),
                    },
                ],
                term: Terminator::Br(1, vec![dst2, src2, len2, rd2]),
            },
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

// ---------------------------------------------------------------------------
// The clamp8 example: the first data-dependent value computation in the
// initial scope - output[k] = min(input(k), 200) positionally, a map
// whose body selects on an unsigned comparison.  The selection is
// branch-free by necessity: the bounded control-flow discipline admits
// no input-dependent edge, so the cmp+cmov chain is the only shape the
// computation can have.  Structure mirrors mapinc exactly apart from
// the select in the loop body - the same cursor/countdown
// correspondences carry the loop, and the invariant equations are
// identical because the data dependence lives in the stored value, not
// in the control flow.
// ---------------------------------------------------------------------------

pub fn clamp8_example() -> Function {
    let dst_in = 0u32;
    let src_in = 1u32;
    let len_in = 2u32;
    let zero32 = 3u32;
    let zero64 = 4u32;
    let one64 = 5u32;
    let cap32 = 6u32;
    let dst_p = 7u32;
    let src_p = 8u32;
    let len_p = 9u32;
    let is_zero = 10u32;
    let dst_b = 11u32;
    let src_b = 12u32;
    let len_b = 13u32;
    let byte_v = 14u32;
    let byte32 = 15u32;
    let below = 16u32;
    let clamped32 = 17u32;
    let clamped8 = 18u32;
    let store_tok = 19u32;
    let dst2 = 20u32;
    let src2 = 21u32;
    let len2 = 22u32;
    let acc_done = 23u32;

    let mut invariants = std::collections::HashMap::new();
    // The same cursor/countdown correspondences as mapinc - the loop
    // shape is unchanged, only the stored value is data-dependent.
    for (blk, (d, sr, l)) in [(1u32, (dst_p, src_p, len_p)), (2u32, (dst_b, src_b, len_b))] {
        invariants.insert(
            blk,
            vec![
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(sr)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(src_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(d)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Le(AffineExpr::Value(l), AffineExpr::Value(len_in)),
            ],
        );
    }
    Function {
        name: "clamp8".into(),
        result_ty: Ty::I32,
        mem: vec![
            MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(src_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
            MemDecl {
                obj: MemObj("mem1"),
                base: RegionTerm::Param(dst_in),
                length: RegionTerm::Param(len_in),
                readable: false,
                writable: true,
                initialized: false,
            },
        ],
        invariants,
        contract: Some(
            "length 64..=64
abi output-input-len
output[0..len] = map(k, trunc8(select32(ule32(const32(200), zext32(input(k))), const32(200), zext32(input(k)))))"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([(
            1u32,
            LoopAnnotation {
                clock: LoopClock::Countdown(9u32),
                accumulator: None,
                copies: vec![],
                maps: vec![MemObj("mem1")],
            },
        )]),
        blocks: vec![
            Block {
                params: vec![(dst_in, Ty::I64), (src_in, Ty::I64), (len_in, Ty::I64)],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: zero64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                    Inst {
                        result: cap32,
                        op: Op::Const(Ty::I32, 200),
                    },
                ],
                term: Terminator::Br(1, vec![dst_in, src_in, len_in]),
            },
            Block {
                params: vec![(dst_p, Ty::I64), (src_p, Ty::I64), (len_p, Ty::I64)],
                insts: vec![Inst {
                    result: is_zero,
                    op: Op::Eq(Ty::I64, len_p, zero64),
                }],
                term: Terminator::Cbr(is_zero, 3, vec![zero32], 2, vec![dst_p, src_p, len_p]),
            },
            Block {
                params: vec![(dst_b, Ty::I64), (src_b, Ty::I64), (len_b, Ty::I64)],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), src_b),
                    },
                    Inst {
                        result: byte32,
                        op: Op::Zext(Ty::I32, byte_v),
                    },
                    // the comparison immediately precedes the select -
                    // the fusion discipline the cmov lowering requires.
                    Inst {
                        result: below,
                        op: Op::Ult(Ty::I32, byte32, cap32),
                    },
                    Inst {
                        result: clamped32,
                        op: Op::Select(Ty::I32, below, byte32, cap32),
                    },
                    Inst {
                        result: clamped8,
                        op: Op::Trunc(Ty::I8, clamped32),
                    },
                    Inst {
                        result: store_tok,
                        op: Op::Store8(MemObj("mem1"), dst_b, clamped8),
                    },
                    Inst {
                        result: dst2,
                        op: Op::Add(Ty::I64, dst_b, one64),
                    },
                    Inst {
                        result: src2,
                        op: Op::Add(Ty::I64, src_b, one64),
                    },
                    Inst {
                        result: len2,
                        op: Op::Sub(Ty::I64, len_b, one64),
                    },
                ],
                term: Terminator::Br(1, vec![dst2, src2, len2]),
            },
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

// ---------------------------------------------------------------------------
// The nestprobe example: the smallest nested control-flow shape - an
// outer countdown whose body reinitializes and runs an inner countdown
// to completion on every iteration, the accumulator counting total
// inner iterations across the nest.  No memory at all: the probe
// exists to exercise the backend's nested control flow (layout,
// edge copies, trampolines, register allocation across two loop
// levels) and the CFG recovery's nesting structure, ahead of the
// hierarchical summarization the audit needs for it.  Blocks:
//   0 entry - hoist constants, enter the outer loop
//   1 outer head(oc, acc) - test, exit or body
//   2 outer body - reinitialize the inner countdown to two
//   3 inner head(ic, oc, acc) - test, back to the outer latch or body
//   4 inner body - acc increments, ic decreases, back edge
//   5 outer latch - oc decreases, outer back edge
//   6 exit(acc) - return
// ---------------------------------------------------------------------------

pub fn nestprobe_example() -> Function {
    let n_in = 0u32;
    let z64 = 1u32;
    let o64 = 2u32;
    let t64 = 3u32;
    let z32 = 4u32;
    let o32 = 5u32;
    let oc = 6u32;
    let acc = 7u32;
    let ocz = 8u32;
    let oc2 = 9u32;
    let acc2 = 10u32;
    let ic = 11u32;
    let oc3 = 12u32;
    let acc3 = 13u32;
    let icz = 14u32;
    let ic2 = 15u32;
    let oc4 = 16u32;
    let acc4 = 17u32;
    let acc5 = 18u32;
    let ic3 = 19u32;
    let oc5 = 20u32;
    let acc6 = 21u32;
    let oc6 = 22u32;
    let accf = 23u32;
    Function {
        name: "nestprobe".into(),
        result_ty: Ty::I32,
        mem: vec![],
        invariants: std::collections::HashMap::new(),
        contract: None,
        loop_annotations: std::collections::HashMap::new(),
        blocks: vec![
            Block {
                params: vec![(n_in, Ty::I64)],
                insts: vec![
                    Inst {
                        result: z64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: o64,
                        op: Op::Const(Ty::I64, 1),
                    },
                    Inst {
                        result: t64,
                        op: Op::Const(Ty::I64, 2),
                    },
                    Inst {
                        result: z32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: o32,
                        op: Op::Const(Ty::I32, 1),
                    },
                ],
                term: Terminator::Br(1, vec![n_in, z32]),
            },
            Block {
                params: vec![(oc, Ty::I64), (acc, Ty::I32)],
                insts: vec![Inst {
                    result: ocz,
                    op: Op::Eq(Ty::I64, oc, z64),
                }],
                term: Terminator::Cbr(ocz, 6, vec![acc], 2, vec![oc, acc]),
            },
            Block {
                params: vec![(oc2, Ty::I64), (acc2, Ty::I32)],
                insts: vec![],
                term: Terminator::Br(3, vec![t64, oc2, acc2]),
            },
            Block {
                params: vec![(ic, Ty::I64), (oc3, Ty::I64), (acc3, Ty::I32)],
                insts: vec![Inst {
                    result: icz,
                    op: Op::Eq(Ty::I64, ic, z64),
                }],
                term: Terminator::Cbr(icz, 5, vec![oc3, acc3], 4, vec![ic, oc3, acc3]),
            },
            Block {
                params: vec![(ic2, Ty::I64), (oc4, Ty::I64), (acc4, Ty::I32)],
                insts: vec![
                    Inst {
                        result: acc5,
                        op: Op::Add(Ty::I32, acc4, o32),
                    },
                    Inst {
                        result: ic3,
                        op: Op::Sub(Ty::I64, ic2, o64),
                    },
                ],
                term: Terminator::Br(3, vec![ic3, oc4, acc5]),
            },
            Block {
                params: vec![(oc5, Ty::I64), (acc6, Ty::I32)],
                insts: vec![Inst {
                    result: oc6,
                    op: Op::Sub(Ty::I64, oc5, o64),
                }],
                term: Terminator::Br(1, vec![oc6, acc6]),
            },
            Block {
                params: vec![(accf, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(accf),
            },
        ],
    }
}

// ---------------------------------------------------------------------------
// The matcopy example: the memory-bearing nested shape in the compiler's
// own vocabulary - an outer loop counting rows down from the entry
// parameter, each row a two-byte chunk the inner loop copies, both
// cursors advancing one byte per inner iteration.  The row width is the
// literal constant two (as addition, keeping every compile-time term in
// the additive fragment), so the regions span rows + rows bytes each
// and no division ever appears - the rows parameter IS the outer
// countdown's initial value.  This is the shape the hand-encoded audit
// fixture validates; the example exists to exercise the compiler's own
// pipeline on it: type checking, the compile-time memory discipline
// across two nesting levels, and the backend's nested layout with live
// cursors.  Blocks:
//   0 entry - hoist constants, enter the outer loop
//   1 outer head(oc, dcur, scur) - test, exit or body
//   2 outer body - reinitialize the inner countdown to two
//   3 inner head(ic, oc, dcur, scur) - test, back to the outer latch or body
//   4 inner body - copy one byte, advance both cursors, ic decreases
//   5 outer latch - oc decreases, outer back edge
//   6 exit(acc) - return
// ---------------------------------------------------------------------------

pub fn matcopy_example() -> Function {
    let dst_in = 0u32;
    let src_in = 1u32;
    let rows_in = 2u32;
    let zero32 = 3u32;
    let zero64 = 4u32;
    let one64 = 5u32;
    let two64 = 6u32;
    let oc = 7u32;
    let dcur = 8u32;
    let scur = 9u32;
    let ocz = 10u32;
    let oc2 = 11u32;
    let dcur2 = 12u32;
    let scur2 = 13u32;
    let ic = 14u32;
    let oc3 = 15u32;
    let dcur3 = 16u32;
    let scur3 = 17u32;
    let icz = 18u32;
    let ic2 = 19u32;
    let oc4 = 20u32;
    let dcur4 = 21u32;
    let scur4 = 22u32;
    let byte_v = 23u32;
    let store_tok = 24u32;
    let dcur5 = 25u32;
    let scur5 = 26u32;
    let ic3 = 27u32;
    let oc5 = 28u32;
    let dcur6 = 29u32;
    let scur6 = 30u32;
    let oc6 = 31u32;
    let accf = 32u32;

    let twice = |v: u32| {
        AffineExpr::Add(
            Box::new(AffineExpr::Value(v)),
            Box::new(AffineExpr::Value(v)),
        )
    };
    let add = |x: AffineExpr, y: AffineExpr| AffineExpr::Add(Box::new(x), Box::new(y));
    let rows_total = add(AffineExpr::Value(rows_in), AffineExpr::Value(rows_in));

    let mut invariants = std::collections::HashMap::new();
    // Outer head: both cursors exactly one row-length per completed row
    // into their matrices - cursor + oc + oc == base + rows + rows.
    invariants.insert(
        1u32,
        vec![
            InvFact::Eq(
                add(AffineExpr::Value(scur), twice(oc)),
                add(AffineExpr::Value(src_in), rows_total.clone()),
            ),
            InvFact::Eq(
                add(AffineExpr::Value(dcur), twice(oc)),
                add(AffineExpr::Value(dst_in), rows_total.clone()),
            ),
            InvFact::Le(AffineExpr::Value(oc), AffineExpr::Value(rows_in)),
        ],
    );
    // Inner head and body: the cursors gain the inner countdown's
    // complement - cursor + oc + oc + ic == base + rows + rows + 2,
    // exactly tight at the final byte of the final row.  The inner
    // blocks execute only inside outer iterations, so oc is at least
    // one there - the fact the upper-bound justification needs, true at
    // every arrival and revalidated by the artifact audit downstream.
    for (blk, (i_v, o_v, d_v, s_v)) in [
        (3u32, (ic, oc3, dcur3, scur3)),
        (4u32, (ic2, oc4, dcur4, scur4)),
    ] {
        invariants.insert(
            blk,
            vec![
                InvFact::Eq(
                    add(
                        add(AffineExpr::Value(s_v), twice(o_v)),
                        AffineExpr::Value(i_v),
                    ),
                    add(
                        add(AffineExpr::Value(src_in), rows_total.clone()),
                        AffineExpr::Const(2),
                    ),
                ),
                InvFact::Eq(
                    add(
                        add(AffineExpr::Value(d_v), twice(o_v)),
                        AffineExpr::Value(i_v),
                    ),
                    add(
                        add(AffineExpr::Value(dst_in), rows_total.clone()),
                        AffineExpr::Const(2),
                    ),
                ),
                InvFact::Le(AffineExpr::Value(o_v), AffineExpr::Value(rows_in)),
                InvFact::Le(AffineExpr::Value(i_v), AffineExpr::Const(2)),
                InvFact::Le(AffineExpr::Const(1), AffineExpr::Value(o_v)),
            ],
        );
    }
    // the frame equation at the inner head: the outer countdown passes
    // through the inner loop untouched, so the inner head's oc IS the
    // outer head's.  Generation-side ghost arithmetic the evidence
    // derivation solves the frame correspondence through - never
    // trusted, the artifact audit validates the pinned correspondence
    // against the actual machine at every crossing.  The cursors need
    // no such equation: they ADVANCE through the inner loop, and their
    // correspondences solve from the cursor equations directly.
    match invariants.get_mut(&3u32) {
        Some(facts) => facts.push(InvFact::Eq(AffineExpr::Value(oc3), AffineExpr::Value(oc))),
        None => unreachable!("the inner head invariants are inserted above"),
    }
    Function {
        name: "matcopy".into(),
        result_ty: Ty::I32,
        mem: vec![
            MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(src_in),
                length: RegionTerm::Add(
                    Box::new(RegionTerm::Param(rows_in)),
                    Box::new(RegionTerm::Param(rows_in)),
                ),
                readable: true,
                writable: false,
                initialized: true,
            },
            MemDecl {
                obj: MemObj("mem1"),
                base: RegionTerm::Param(dst_in),
                length: RegionTerm::Add(
                    Box::new(RegionTerm::Param(rows_in)),
                    Box::new(RegionTerm::Param(rows_in)),
                ),
                readable: false,
                writable: true,
                initialized: false,
            },
        ],
        invariants,
        contract: Some(
            "length 0..=64
abi output-input-len
output[0..len*2] = input
"
            .to_string(),
        ),
        loop_annotations: std::collections::HashMap::from([
            (
                1u32,
                LoopAnnotation {
                    clock: LoopClock::Countdown(oc),
                    accumulator: None,
                    copies: vec![(MemObj("mem1"), MemObj("mem0"))],
                    maps: vec![],
                },
            ),
            (
                3u32,
                LoopAnnotation {
                    clock: LoopClock::Countdown(ic),
                    accumulator: None,
                    copies: vec![(MemObj("mem1"), MemObj("mem0"))],
                    maps: vec![],
                },
            ),
        ]),
        blocks: vec![
            Block {
                params: vec![(dst_in, Ty::I64), (src_in, Ty::I64), (rows_in, Ty::I64)],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: zero64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                    Inst {
                        result: two64,
                        op: Op::Const(Ty::I64, 2),
                    },
                ],
                term: Terminator::Br(1, vec![rows_in, dst_in, src_in]),
            },
            Block {
                params: vec![(oc, Ty::I64), (dcur, Ty::I64), (scur, Ty::I64)],
                insts: vec![Inst {
                    result: ocz,
                    op: Op::Eq(Ty::I64, oc, zero64),
                }],
                term: Terminator::Cbr(ocz, 6, vec![zero32], 2, vec![oc, dcur, scur]),
            },
            Block {
                params: vec![(oc2, Ty::I64), (dcur2, Ty::I64), (scur2, Ty::I64)],
                insts: vec![],
                term: Terminator::Br(3, vec![two64, oc2, dcur2, scur2]),
            },
            Block {
                params: vec![
                    (ic, Ty::I64),
                    (oc3, Ty::I64),
                    (dcur3, Ty::I64),
                    (scur3, Ty::I64),
                ],
                insts: vec![Inst {
                    result: icz,
                    op: Op::Eq(Ty::I64, ic, zero64),
                }],
                term: Terminator::Cbr(
                    icz,
                    5,
                    vec![oc3, dcur3, scur3],
                    4,
                    vec![ic, oc3, dcur3, scur3],
                ),
            },
            Block {
                params: vec![
                    (ic2, Ty::I64),
                    (oc4, Ty::I64),
                    (dcur4, Ty::I64),
                    (scur4, Ty::I64),
                ],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), scur4),
                    },
                    Inst {
                        result: store_tok,
                        op: Op::Store8(MemObj("mem1"), dcur4, byte_v),
                    },
                    Inst {
                        result: dcur5,
                        op: Op::Add(Ty::I64, dcur4, one64),
                    },
                    Inst {
                        result: scur5,
                        op: Op::Add(Ty::I64, scur4, one64),
                    },
                    Inst {
                        result: ic3,
                        op: Op::Sub(Ty::I64, ic2, one64),
                    },
                ],
                term: Terminator::Br(3, vec![ic3, oc4, dcur5, scur5]),
            },
            Block {
                params: vec![(oc5, Ty::I64), (dcur6, Ty::I64), (scur6, Ty::I64)],
                insts: vec![Inst {
                    result: oc6,
                    op: Op::Sub(Ty::I64, oc5, one64),
                }],
                term: Terminator::Br(1, vec![oc6, dcur6, scur6]),
            },
            Block {
                params: vec![(accf, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(accf),
            },
        ],
    }
}

// The cubecopy example: three nested loops - an outer countdown over
// planes, a constant middle countdown over the two rows of each plane,
// and a constant inner countdown over the two bytes of each row.  The
// memory-mediated shape of matcopy one level deeper: the middle memory
// fact is affine in its own count (coefficient two, one row pair per
// middle iteration), and the inner fact composes inside it exactly.
// ---------------------------------------------------------------------------

pub fn cubecopy_example() -> Function {
    let dst_in = 0u32;
    let src_in = 1u32;
    let planes_in = 2u32;
    let zero32 = 3u32;
    let zero64 = 4u32;
    let one64 = 5u32;
    let two64 = 6u32;
    // outer loop: block 1 head, block 2 plane entry
    let pc = 7u32;
    let dcur = 8u32;
    let scur = 9u32;
    let pcz = 10u32;
    let pc2 = 11u32;
    let dcur2 = 12u32;
    let scur2 = 13u32;
    // middle loop: block 3 head, block 4 row entry
    let rc = 14u32;
    let pc3 = 15u32;
    let dcur3 = 16u32;
    let scur3 = 17u32;
    let rcz = 18u32;
    let rc2 = 19u32;
    let pc4 = 20u32;
    let dcur4 = 21u32;
    let scur4 = 22u32;
    // inner loop: block 5 head, block 6 body
    let bc = 23u32;
    let rc3 = 24u32;
    let pc5 = 25u32;
    let dcur5 = 26u32;
    let scur5 = 27u32;
    let bcz = 28u32;
    let bc2 = 29u32;
    let rc4 = 30u32;
    let pc6 = 31u32;
    let dcur6 = 32u32;
    let scur6 = 33u32;
    let byte_v = 34u32;
    let store_tok = 35u32;
    let dcur6n = 36u32;
    let scur6n = 37u32;
    let bc3 = 38u32;
    // inner exit / middle latch: block 7
    let rc5 = 39u32;
    let pc7 = 40u32;
    let dcur7 = 41u32;
    let scur7 = 42u32;
    let rc6 = 43u32;
    // middle exit / outer latch: block 8
    let pc8 = 44u32;
    let dcur8 = 45u32;
    let scur8 = 46u32;
    let pc9 = 47u32;
    // exit: block 9
    let accf = 48u32;

    let val = |v: u32| AffineExpr::Value(v);
    let add = |x: AffineExpr, y: AffineExpr| AffineExpr::Add(Box::new(x), Box::new(y));
    let twice = |v: u32| add(val(v), val(v));
    let fourfold = |v: u32| add(twice(v), twice(v));
    let planes4 = fourfold(planes_in);

    let mut invariants = std::collections::HashMap::new();
    // Outer head: both cursors exactly one plane-length per completed
    // plane into their cubes - cursor + 4*pc == base + 4*planes.
    invariants.insert(
        1u32,
        vec![
            InvFact::Eq(
                add(val(scur), fourfold(pc)),
                add(val(src_in), planes4.clone()),
            ),
            InvFact::Eq(
                add(val(dcur), fourfold(pc)),
                add(val(dst_in), planes4.clone()),
            ),
            InvFact::Le(val(pc), val(planes_in)),
        ],
    );
    // Middle head: the cursors gain the row pairs - cursor + 4*pc +
    // 2*rc == base + 4*planes + 4.  The plane countdown passes through
    // the middle loop untouched - the frame equation pins exactly that.
    invariants.insert(
        3u32,
        vec![
            InvFact::Eq(
                add(add(val(scur3), fourfold(pc3)), twice(rc)),
                add(add(val(src_in), planes4.clone()), AffineExpr::Const(4)),
            ),
            InvFact::Eq(
                add(add(val(dcur3), fourfold(pc3)), twice(rc)),
                add(add(val(dst_in), planes4.clone()), AffineExpr::Const(4)),
            ),
            InvFact::Le(val(pc3), val(planes_in)),
            InvFact::Le(val(rc), AffineExpr::Const(2)),
            InvFact::Le(AffineExpr::Const(1), val(pc3)),
            InvFact::Eq(val(pc3), val(pc)),
        ],
    );
    // Inner head and body: the cursors gain the byte countdown's
    // complement - cursor + 4*pc + 2*rc + bc == base + 4*planes + 6,
    // exactly tight at the final byte of the final row of the final
    // plane.  Both enclosing countdowns pass through untouched - the
    // frame equations pin exactly that at the head.
    for (blk, (b_v, r_v, p_v, d_v, s_v)) in [
        (5u32, (bc, rc3, pc5, dcur5, scur5)),
        (6u32, (bc2, rc4, pc6, dcur6, scur6)),
    ] {
        let mut facts = vec![
            InvFact::Eq(
                add(add(add(val(s_v), fourfold(p_v)), twice(r_v)), val(b_v)),
                add(add(val(src_in), planes4.clone()), AffineExpr::Const(6)),
            ),
            InvFact::Eq(
                add(add(add(val(d_v), fourfold(p_v)), twice(r_v)), val(b_v)),
                add(add(val(dst_in), planes4.clone()), AffineExpr::Const(6)),
            ),
            InvFact::Le(val(p_v), val(planes_in)),
            InvFact::Le(val(r_v), AffineExpr::Const(2)),
            InvFact::Le(val(b_v), AffineExpr::Const(2)),
            InvFact::Le(AffineExpr::Const(1), val(p_v)),
            InvFact::Le(AffineExpr::Const(1), val(r_v)),
        ];
        if blk == 5u32 {
            facts.push(InvFact::Eq(val(pc5), val(pc)));
            facts.push(InvFact::Eq(val(rc3), val(rc)));
        }
        invariants.insert(blk, facts);
    }
    Function {
        name: "cubecopy".into(),
        result_ty: Ty::I32,
        mem: vec![
            MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(src_in),
                length: RegionTerm::Add(
                    Box::new(RegionTerm::Add(
                        Box::new(RegionTerm::Param(planes_in)),
                        Box::new(RegionTerm::Param(planes_in)),
                    )),
                    Box::new(RegionTerm::Add(
                        Box::new(RegionTerm::Param(planes_in)),
                        Box::new(RegionTerm::Param(planes_in)),
                    )),
                ),
                readable: true,
                writable: false,
                initialized: true,
            },
            MemDecl {
                obj: MemObj("mem1"),
                base: RegionTerm::Param(dst_in),
                length: RegionTerm::Add(
                    Box::new(RegionTerm::Add(
                        Box::new(RegionTerm::Param(planes_in)),
                        Box::new(RegionTerm::Param(planes_in)),
                    )),
                    Box::new(RegionTerm::Add(
                        Box::new(RegionTerm::Param(planes_in)),
                        Box::new(RegionTerm::Param(planes_in)),
                    )),
                ),
                readable: false,
                writable: true,
                initialized: false,
            },
        ],
        invariants,
        contract: Some(
            "length 0..=64
abi output-input-len
output[0..len*4] = input
"
            .to_string(),
        ),
        loop_annotations: std::collections::HashMap::from([
            (
                1u32,
                LoopAnnotation {
                    clock: LoopClock::Countdown(pc),
                    accumulator: None,
                    copies: vec![(MemObj("mem1"), MemObj("mem0"))],
                    maps: vec![],
                },
            ),
            (
                3u32,
                LoopAnnotation {
                    clock: LoopClock::Countdown(rc),
                    accumulator: None,
                    copies: vec![(MemObj("mem1"), MemObj("mem0"))],
                    maps: vec![],
                },
            ),
            (
                5u32,
                LoopAnnotation {
                    clock: LoopClock::Countdown(bc),
                    accumulator: None,
                    copies: vec![(MemObj("mem1"), MemObj("mem0"))],
                    maps: vec![],
                },
            ),
        ]),
        blocks: vec![
            Block {
                params: vec![(dst_in, Ty::I64), (src_in, Ty::I64), (planes_in, Ty::I64)],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: zero64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                    Inst {
                        result: two64,
                        op: Op::Const(Ty::I64, 2),
                    },
                ],
                term: Terminator::Br(1, vec![planes_in, dst_in, src_in]),
            },
            // outer head: test the plane countdown
            Block {
                params: vec![(pc, Ty::I64), (dcur, Ty::I64), (scur, Ty::I64)],
                insts: vec![Inst {
                    result: pcz,
                    op: Op::Eq(Ty::I64, pc, zero64),
                }],
                term: Terminator::Cbr(pcz, 9, vec![zero32], 2, vec![pc, dcur, scur]),
            },
            // plane entry: initialize the row countdown
            Block {
                params: vec![(pc2, Ty::I64), (dcur2, Ty::I64), (scur2, Ty::I64)],
                insts: vec![],
                term: Terminator::Br(3, vec![two64, pc2, dcur2, scur2]),
            },
            // middle head: test the row countdown
            Block {
                params: vec![
                    (rc, Ty::I64),
                    (pc3, Ty::I64),
                    (dcur3, Ty::I64),
                    (scur3, Ty::I64),
                ],
                insts: vec![Inst {
                    result: rcz,
                    op: Op::Eq(Ty::I64, rc, zero64),
                }],
                term: Terminator::Cbr(
                    rcz,
                    8,
                    vec![pc3, dcur3, scur3],
                    4,
                    vec![rc, pc3, dcur3, scur3],
                ),
            },
            // row entry: initialize the byte countdown
            Block {
                params: vec![
                    (rc2, Ty::I64),
                    (pc4, Ty::I64),
                    (dcur4, Ty::I64),
                    (scur4, Ty::I64),
                ],
                insts: vec![],
                term: Terminator::Br(5, vec![two64, rc2, pc4, dcur4, scur4]),
            },
            // inner head: test the byte countdown
            Block {
                params: vec![
                    (bc, Ty::I64),
                    (rc3, Ty::I64),
                    (pc5, Ty::I64),
                    (dcur5, Ty::I64),
                    (scur5, Ty::I64),
                ],
                insts: vec![Inst {
                    result: bcz,
                    op: Op::Eq(Ty::I64, bc, zero64),
                }],
                term: Terminator::Cbr(
                    bcz,
                    7,
                    vec![rc3, pc5, dcur5, scur5],
                    6,
                    vec![bc, rc3, pc5, dcur5, scur5],
                ),
            },
            // inner body: copy the byte, advance both cursors
            Block {
                params: vec![
                    (bc2, Ty::I64),
                    (rc4, Ty::I64),
                    (pc6, Ty::I64),
                    (dcur6, Ty::I64),
                    (scur6, Ty::I64),
                ],
                insts: vec![
                    Inst {
                        result: byte_v,
                        op: Op::Load8(MemObj("mem0"), scur6),
                    },
                    Inst {
                        result: store_tok,
                        op: Op::Store8(MemObj("mem1"), dcur6, byte_v),
                    },
                    Inst {
                        result: dcur6n,
                        op: Op::Add(Ty::I64, dcur6, one64),
                    },
                    Inst {
                        result: scur6n,
                        op: Op::Add(Ty::I64, scur6, one64),
                    },
                    Inst {
                        result: bc3,
                        op: Op::Sub(Ty::I64, bc2, one64),
                    },
                ],
                term: Terminator::Br(5, vec![bc3, rc4, pc6, dcur6n, scur6n]),
            },
            // inner exit / middle latch: the row countdown decrements
            Block {
                params: vec![
                    (rc5, Ty::I64),
                    (pc7, Ty::I64),
                    (dcur7, Ty::I64),
                    (scur7, Ty::I64),
                ],
                insts: vec![Inst {
                    result: rc6,
                    op: Op::Sub(Ty::I64, rc5, one64),
                }],
                term: Terminator::Br(3, vec![rc6, pc7, dcur7, scur7]),
            },
            // middle exit / outer latch: the plane countdown decrements
            Block {
                params: vec![(pc8, Ty::I64), (dcur8, Ty::I64), (scur8, Ty::I64)],
                insts: vec![Inst {
                    result: pc9,
                    op: Op::Sub(Ty::I64, pc8, one64),
                }],
                term: Terminator::Br(1, vec![pc9, dcur8, scur8]),
            },
            Block {
                params: vec![(accf, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(accf),
            },
        ],
    }
}

// The deptwo example: two sequential DEPENDENT copy loops - the first
// copies the input into the scratch arena, the second copies the
// scratch into the output.  Memory-mediated dependence: loop two's read
// region is exactly loop one's write region, and the audit validates
// the second copy fact against writes the first loop made - the memory
// threading does the composition, no value ever leaves its region.
// The scratch is the spec language's own existential interface: the
// arena immediately past the input, scratch bytes of it, never a
// contract parameter - exactly how the streaming pipelines pass their
// chunk buffers.
// ---------------------------------------------------------------------------

pub fn deptwo_example() -> Function {
    let dst_in = 0u32;
    let src_in = 1u32;
    let len_in = 2u32;
    let zero32 = 3u32;
    let zero64 = 4u32;
    let one64 = 5u32;
    // loop one cursors: block 1 head, block 2 body
    let d1p = 6u32;
    let s1p = 7u32;
    let l1p = 8u32;
    let z1 = 9u32;
    let d1b = 10u32;
    let s1b = 11u32;
    let l1b = 12u32;
    let byte1 = 13u32;
    let st1 = 14u32;
    let d1n = 15u32;
    let s1n = 16u32;
    let l1n = 17u32;
    // loop two cursors: block 4 head, block 5 body
    let d2p = 18u32;
    let s2p = 19u32;
    let l2p = 20u32;
    let z2 = 21u32;
    let d2b = 22u32;
    let s2b = 23u32;
    let l2b = 24u32;
    let byte2 = 25u32;
    let st2 = 26u32;
    let d2n = 27u32;
    let s2n = 28u32;
    let l2n = 29u32;
    // the scratch base - the arena immediately past the input - is an
    // affine region term, not a parameter: the spec language's scratch
    // discipline places it exactly there
    let tmp_base = 30u32;
    let acc_done = 31u32;
    let d1f = 32u32;
    let s1f = 33u32;
    let len2r = 34u32;

    let mut invariants = std::collections::HashMap::new();
    // loop one: scratch cursor and input cursor advance with the countdown
    for (blk, (d, sr, l)) in [(1u32, (d1p, s1p, l1p)), (2u32, (d1b, s1b, l1b))] {
        invariants.insert(
            blk,
            vec![
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(sr)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(src_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(d)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(tmp_base)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Le(AffineExpr::Value(l), AffineExpr::Value(len_in)),
            ],
        );
    }
    // loop two: output cursor and scratch cursor advance with its countdown
    for (blk, (d, sr, l)) in [(4u32, (d2p, s2p, l2p)), (5u32, (d2b, s2b, l2b))] {
        invariants.insert(
            blk,
            vec![
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(sr)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(tmp_base)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Eq(
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(d)),
                        Box::new(AffineExpr::Value(l)),
                    ),
                    AffineExpr::Add(
                        Box::new(AffineExpr::Value(dst_in)),
                        Box::new(AffineExpr::Value(len_in)),
                    ),
                ),
                InvFact::Le(AffineExpr::Value(l), AffineExpr::Value(len_in)),
            ],
        );
    }
    let consts = vec![
        Inst {
            result: zero32,
            op: Op::Const(Ty::I32, 0),
        },
        Inst {
            result: zero64,
            op: Op::Const(Ty::I64, 0),
        },
        Inst {
            result: one64,
            op: Op::Const(Ty::I64, 1),
        },
    ];
    Function {
        name: "deptwo".into(),
        result_ty: Ty::I32,
        mem: vec![
            MemDecl {
                obj: MemObj("mem0"),
                base: RegionTerm::Param(src_in),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: false,
                initialized: true,
            },
            MemDecl {
                obj: MemObj("mem1"),
                base: RegionTerm::Param(dst_in),
                length: RegionTerm::Param(len_in),
                readable: false,
                writable: true,
                initialized: false,
            },
            // the scratch arena: read-write, uninitialized, exactly the
            // spec language's existential interface - its base is the
            // affine term src+len, not a parameter
            MemDecl {
                obj: MemObj("mem2"),
                base: RegionTerm::Add(
                    Box::new(RegionTerm::Param(src_in)),
                    Box::new(RegionTerm::Param(len_in)),
                ),
                length: RegionTerm::Param(len_in),
                readable: true,
                writable: true,
                initialized: false,
            },
        ],
        invariants,
        contract: Some(
            "length 64..=64
abi output-input-len
scratch len
output[0..len] = input"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([
            (
                1u32,
                LoopAnnotation {
                    clock: LoopClock::Countdown(l1p),
                    accumulator: None,
                    copies: vec![(MemObj("mem2"), MemObj("mem0"))],
                    maps: vec![],
                },
            ),
            (
                4u32,
                LoopAnnotation {
                    clock: LoopClock::Countdown(l2p),
                    accumulator: None,
                    copies: vec![(MemObj("mem1"), MemObj("mem2"))],
                    maps: vec![],
                },
            ),
        ]),
        blocks: vec![
            // block 0 - entry: hoist constants, compute the scratch base,
            // enter loop one with the scratch cursor at the arena base
            Block {
                params: vec![(dst_in, Ty::I64), (src_in, Ty::I64), (len_in, Ty::I64)],
                insts: {
                    let mut v = consts.clone();
                    v.push(Inst {
                        result: tmp_base,
                        op: Op::Add(Ty::I64, src_in, len_in),
                    });
                    v
                },
                term: Terminator::Br(1, vec![tmp_base, src_in, len_in]),
            },
            // block 1 - loop one head - on exit the final cursors ride
            // to the preheader: the scratch end and the input end carry
            // everything the second loop needs, because tmp = src + len
            // makes len = d1f - s1f and the scratch base s1f itself
            Block {
                params: vec![(d1p, Ty::I64), (s1p, Ty::I64), (l1p, Ty::I64)],
                insts: vec![Inst {
                    result: z1,
                    op: Op::Eq(Ty::I64, l1p, zero64),
                }],
                term: Terminator::Cbr(z1, 3, vec![d1p, s1p], 2, vec![d1p, s1p, l1p]),
            },
            // block 2 - loop one body: input byte into scratch
            Block {
                params: vec![(d1b, Ty::I64), (s1b, Ty::I64), (l1b, Ty::I64)],
                insts: vec![
                    Inst {
                        result: byte1,
                        op: Op::Load8(MemObj("mem0"), s1b),
                    },
                    Inst {
                        result: st1,
                        op: Op::Store8(MemObj("mem2"), d1b, byte1),
                    },
                    Inst {
                        result: d1n,
                        op: Op::Add(Ty::I64, d1b, one64),
                    },
                    Inst {
                        result: s1n,
                        op: Op::Add(Ty::I64, s1b, one64),
                    },
                    Inst {
                        result: l1n,
                        op: Op::Sub(Ty::I64, l1b, one64),
                    },
                ],
                term: Terminator::Br(1, vec![d1n, s1n, l1n]),
            },
            // block 3 - loop one exit / loop two PREHEADER: recover the
            // second countdown arithmetically - len = (tmp+len)-(src+len)
            // - so no entry value but dst_in survives the first loop
            Block {
                params: vec![(d1f, Ty::I64), (s1f, Ty::I64)],
                insts: vec![Inst {
                    result: len2r,
                    op: Op::Sub(Ty::I64, d1f, s1f),
                }],
                term: Terminator::Br(4, vec![dst_in, s1f, len2r]),
            },
            // block 4 - loop two head
            Block {
                params: vec![(d2p, Ty::I64), (s2p, Ty::I64), (l2p, Ty::I64)],
                insts: vec![Inst {
                    result: z2,
                    op: Op::Eq(Ty::I64, l2p, zero64),
                }],
                term: Terminator::Cbr(z2, 6, vec![zero32], 5, vec![d2p, s2p, l2p]),
            },
            // block 5 - loop two body: scratch byte into output
            Block {
                params: vec![(d2b, Ty::I64), (s2b, Ty::I64), (l2b, Ty::I64)],
                insts: vec![
                    Inst {
                        result: byte2,
                        op: Op::Load8(MemObj("mem2"), s2b),
                    },
                    Inst {
                        result: st2,
                        op: Op::Store8(MemObj("mem1"), d2b, byte2),
                    },
                    Inst {
                        result: d2n,
                        op: Op::Add(Ty::I64, d2b, one64),
                    },
                    Inst {
                        result: s2n,
                        op: Op::Add(Ty::I64, s2b, one64),
                    },
                    Inst {
                        result: l2n,
                        op: Op::Sub(Ty::I64, l2b, one64),
                    },
                ],
                term: Terminator::Br(4, vec![d2n, s2n, l2n]),
            },
            // block 6 - exit
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

// ---------------------------------------------------------------------------
// The twoloop example: two sequential independent countdown loops - the
// multi-loop shape of the hand-written corpus, in the compiler's own
// test-at-top form.  Nothing is read and nothing interesting is computed
// (the result is the constant zero); the point of the example is exactly
// the orchestration the derivation must demonstrate: two annotated loop
// heads in one function, each with its own carried countdown, the second
// reinitialized from the entry length so neither loop depends on the
// other's results.
// ---------------------------------------------------------------------------

pub fn twoloop_example() -> Function {
    let src_in = 0u32;
    let len_in = 1u32;
    let zero32 = 2u32;
    let zero64 = 3u32;
    let one64 = 4u32;
    let cd1 = 5u32;
    let z1 = 6u32;
    let cd1b = 7u32;
    let d1 = 8u32;
    let cd2 = 9u32;
    let z2 = 10u32;
    let cd2b = 11u32;
    let d2 = 12u32;
    let acc_done = 13u32;

    let mut invariants = std::collections::HashMap::new();
    // each countdown never exceeds the original length - the ghost range
    // fact of the countdown shape, stated per loop exactly as sum32 does
    for (head, cd) in [(1u32, cd1), (4u32, cd2)] {
        invariants.insert(
            head,
            vec![InvFact::Le(
                AffineExpr::Value(cd),
                AffineExpr::Value(len_in),
            )],
        );
    }
    Function {
        name: "twoloop".into(),
        result_ty: Ty::I32,
        mem: vec![MemDecl {
            obj: MemObj("mem0"),
            base: RegionTerm::Param(src_in),
            length: RegionTerm::Param(len_in),
            readable: true,
            writable: false,
            initialized: true,
        }],
        invariants,
        contract: Some(
            "length 0..=64
abi input-len
result u32 = const32(0)"
                .into(),
        ),
        loop_annotations: std::collections::HashMap::from([
            (
                1u32,
                LoopAnnotation {
                    clock: LoopClock::Countdown(cd1),
                    accumulator: None,
                    copies: vec![],
                    maps: vec![],
                },
            ),
            (
                4u32,
                LoopAnnotation {
                    clock: LoopClock::Countdown(cd2),
                    accumulator: None,
                    copies: vec![],
                    maps: vec![],
                },
            ),
        ]),
        blocks: vec![
            // block 0 - entry: hoist constants, enter the first loop with
            // the full length as its countdown.
            Block {
                params: vec![(src_in, Ty::I64), (len_in, Ty::I64)],
                insts: vec![
                    Inst {
                        result: zero32,
                        op: Op::Const(Ty::I32, 0),
                    },
                    Inst {
                        result: zero64,
                        op: Op::Const(Ty::I64, 0),
                    },
                    Inst {
                        result: one64,
                        op: Op::Const(Ty::I64, 1),
                    },
                ],
                term: Terminator::Br(1, vec![len_in]),
            },
            // block 1 - the first loop's check.
            Block {
                params: vec![(cd1, Ty::I64)],
                insts: vec![Inst {
                    result: z1,
                    op: Op::Eq(Ty::I64, cd1, zero64),
                }],
                // exit falls into the second loop's PREHEADER - the
                // copy-free edge jumps direct; the reinitialization copy
                // happens in the preheader's own unconditional branch,
                // never on a conditional edge, so no trampoline exists
                // anywhere in the emitted machine code
                term: Terminator::Cbr(z1, 3, vec![], 2, vec![cd1]),
            },
            // block 2 - the first loop's body.
            Block {
                params: vec![(cd1b, Ty::I64)],
                insts: vec![Inst {
                    result: d1,
                    op: Op::Sub(Ty::I64, cd1b, one64),
                }],
                term: Terminator::Br(1, vec![d1]),
            },
            // block 3 - the preheader of the second loop: the standard
            // structured-shape answer to a loop entered from a
            // conditional branch.  The unconditional branch carries the
            // reinitialization copy inline - conditional edges never
            // carry copies into multi-predecessor loop heads, which is
            // exactly what keeps the emitted control flow reducible.
            Block {
                params: vec![],
                insts: vec![],
                term: Terminator::Br(4, vec![len_in]),
            },
            // block 4 - the second loop's check.
            Block {
                params: vec![(cd2, Ty::I64)],
                insts: vec![Inst {
                    result: z2,
                    op: Op::Eq(Ty::I64, cd2, zero64),
                }],
                term: Terminator::Cbr(z2, 6, vec![zero32], 5, vec![cd2]),
            },
            // block 5 - the second loop's body.
            Block {
                params: vec![(cd2b, Ty::I64)],
                insts: vec![Inst {
                    result: d2,
                    op: Op::Sub(Ty::I64, cd2b, one64),
                }],
                term: Terminator::Br(4, vec![d2]),
            },
            // block 6 - exit.
            Block {
                params: vec![(acc_done, Ty::I32)],
                insts: vec![],
                term: Terminator::Ret(acc_done),
            },
        ],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The example is well-formed under its own discipline - the positive
    #[test]
    fn contract_examples_are_consistent() {
        check_contract(&sum32_example()).unwrap();
        check_contract(&copy8_example()).unwrap();
    }

    /// The nesting analysis recovers the matrix copy's structure: the
    /// inner loop inside the outer body, depths zero and one.
    #[test]
    fn nesting_analysis_recovers_the_matcopy_structure() {
        let loops = analyze_ir_nesting(&matcopy_example());
        assert_eq!(loops.len(), 2, "two natural loops in the matrix nest");
        let outer = loops.iter().find(|l| l.head == 1).expect("outer loop");
        let inner = loops.iter().find(|l| l.head == 3).expect("inner loop");
        assert_eq!(outer.depth, 0, "the outer loop is outermost");
        assert_eq!(inner.depth, 1, "the inner loop nests one deep");
        assert_eq!(inner.parent, Some(1), "the inner parent is the outer head");
        assert!(
            outer.body.contains(&3) && outer.body.contains(&4),
            "the inner loop is entirely inside the outer body"
        );
        assert!(
            !inner.body.contains(&1),
            "nesting, not interleaving: the outer head is outside the inner body"
        );
    }

    /// Sequential loops do not nest: deptwo's two loops are both depth
    /// zero, and the single-loop shapes are one depth-zero loop.
    #[test]
    fn nesting_analysis_is_flat_for_sequential_and_single_loops() {
        let dep = analyze_ir_nesting(&deptwo_example());
        assert_eq!(dep.len(), 2);
        assert!(dep.iter().all(|l| l.depth == 0 && l.parent.is_none()));
        for example in [copy8_example(), sum32_example()] {
            let loops = analyze_ir_nesting(&example);
            assert_eq!(loops.len(), 1);
            assert_eq!(loops[0].depth, 0);
        }
    }

    #[test]
    fn contract_unparseable_rejected() {
        let mut f = sum32_example();
        f.contract = Some("this is not a spec".into());
        assert!(check_contract(&f).is_err());
    }

    #[test]
    fn contract_abi_arity_mismatch_rejected() {
        // the input-len contract on the three-parameter copy shape
        let mut f = copy8_example();
        f.contract = Some(
            "length 0..=64
abi input-len
def sum = fold(i, 0, len, const32(0), add32(acc, zext32(input(i))))
result u32 = sum"
                .into(),
        );
        assert!(check_contract(&f).is_err());
    }

    #[test]
    fn contract_missing_input_region_rejected() {
        // the contract assumes the input region - removing the
        // declaration must be caught, because then the specification's
        // memory assumption is one the function does not carry
        let mut f = sum32_example();
        f.mem.clear();
        assert!(check_contract(&f).is_err());
    }

    #[test]
    fn contract_result_width_mismatch_rejected() {
        let mut f = sum32_example();
        f.result_ty = Ty::I64;
        assert!(check_contract(&f).is_err());
    }

    #[test]
    fn contract_write_region_readonly_rejected() {
        // the output role must be writable: a contract facing a
        // read-only output declaration is inconsistent
        let mut f = copy8_example();
        f.mem[1].writable = false;
        assert!(check_contract(&f).is_err());
    }

    #[test]
    fn contract_absent_is_not_an_error() {
        let mut f = sum32_example();
        f.contract = None;
        check_contract(&f).unwrap();
    }

    #[test]
    fn contract_annotation_is_erased() {
        // the ghost contract never reaches the machine code: annotated
        // and unannotated lowerings are byte-identical
        let annotated = crate::coreir_x86::lower(&sum32_example()).unwrap();
        let mut bare = sum32_example();
        bare.contract = None;
        let bare = crate::coreir_x86::lower(&bare).unwrap();
        assert_eq!(annotated.bytes, bare.bytes);
    }

    #[test]
    fn loop_annotation_is_erased() {
        // the decreases/accumulator annotations are ghost exactly like
        // the contract and the invariant facts: they exist for the
        // evidence derivation alone and never reach the machine code.
        // Pinning this keeps the lowering honest if a future increment
        // is tempted to thread them into codegen.
        let annotated = crate::coreir_x86::lower(&sum32_example()).unwrap();
        let mut bare = sum32_example();
        bare.loop_annotations.clear();
        let bare = crate::coreir_x86::lower(&bare).unwrap();
        assert_eq!(annotated.bytes, bare.bytes);
    }

    /// control every negative test is a mutation of.
    #[test]
    fn sum32_example_is_well_formed() {
        type_check(&sum32_example()).unwrap();
    }

    #[test]
    fn sum32_forward_example_is_well_formed() {
        type_check(&sum32_forward_example()).unwrap();
        check_contract(&sum32_forward_example()).unwrap();
    }

    /// operand width mismatch: an i64 add over an i32 value rejects.
    #[test]
    fn width_mismatch_rejects() {
        let mut f = sum32_example();
        // body add32 -> add64 against the i32 accumulator
        for inst in &mut f.blocks[2].insts {
            if let Op::Add(ty, _, _) = &mut inst.op {
                if *ty == Ty::I32 {
                    *ty = Ty::I64;
                }
            }
        }
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("width"), "unexpected error: {err}");
    }

    /// The clamp example - the first select shape - is type-correct: the
    /// condition is the i1 unsigned comparison and both arms are the
    /// width-32 values the operation declares.
    #[test]
    fn clamp8_example_type_checks() {
        type_check(&clamp8_example()).unwrap();
    }

    /// The subscan example - the first memory-carried recurrence - is
    /// type-correct: the readback load names the output memory object
    /// exactly as the stores do, and every cursor is the width-64
    /// machine address the memory operations declare.
    #[test]
    fn subscan_example_type_checks() {
        type_check(&subscan_example()).unwrap();
    }

    /// The subscan4 example - the strided recurrence - is type-correct:
    /// the peel is four straight-line positions of the same shape and
    /// the readback trails by exactly the stride.
    #[test]
    fn subscan4_example_type_checks() {
        type_check(&subscan4_example()).unwrap();
    }

    /// A select condition must be i1: selecting on the width-32 compared
    /// value itself is a type error, never an implicit nonzero test.
    #[test]
    fn select_non_i1_condition_rejects() {
        let mut f = clamp8_example();
        for inst in &mut f.blocks[2].insts {
            if let Op::Select(width, _, then, otherwise) = inst.op {
                inst.op = Op::Select(width, then, then, otherwise);
            }
        }
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("requires i1"), "unexpected error: {err}");
    }

    /// Both select arms must be exactly the operation width: the machine
    /// never converts implicitly, so neither does the IR.
    #[test]
    fn select_arm_width_mismatch_rejects() {
        let mut f = clamp8_example();
        for inst in &mut f.blocks[2].insts {
            if let Op::Select(_, cond, then, otherwise) = inst.op {
                inst.op = Op::Select(Ty::I8, cond, then, otherwise);
            }
        }
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("select arm"), "unexpected error: {err}");
    }

    /// zext must widen: a zext to the same width rejects.
    #[test]
    fn non_widening_zext_rejects() {
        let mut f = sum32_example();
        for inst in &mut f.blocks[2].insts {
            if matches!(inst.op, Op::Zext(..)) {
                inst.op = Op::Zext(Ty::I8, 12);
            }
        }
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("does not widen"), "unexpected error: {err}");
    }

    /// trunc must narrow: a trunc to a wider width rejects.
    #[test]
    fn non_narrowing_trunc_rejects() {
        let mut f = sum32_example();
        f.blocks[2].insts[1].op = Op::Trunc(Ty::I64, 12);
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("does not narrow"), "unexpected error: {err}");
    }

    /// constants must fit their width.
    #[test]
    fn out_of_range_constant_rejects() {
        let mut f = sum32_example();
        f.blocks[0].insts[0].op = Op::Const(Ty::I32, 0x1_0000_0000);
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("does not fit"), "unexpected error: {err}");
    }

    /// SSA uniqueness: a value defined twice rejects.
    #[test]
    fn double_definition_rejects() {
        let mut f = sum32_example();
        f.blocks[2].insts[0].result = 13; // byte_v collides with byte32
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("more than once"), "unexpected error: {err}");
    }

    /// use-before-definition within a block rejects.
    #[test]
    fn use_before_definition_rejects() {
        let mut f = sum32_example();
        // swap the body's first two instructions: zext now precedes the load
        f.blocks[2].insts.swap(0, 1);
        let err = type_check(&f).unwrap_err();
        assert!(
            err.contains("used before its definition"),
            "unexpected error: {err}"
        );
    }

    /// undefined value use rejects.
    #[test]
    fn undefined_value_rejects() {
        let mut f = sum32_example();
        f.blocks[2].insts[1].op = Op::Zext(Ty::I32, 99);
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("never defined"), "unexpected error: {err}");
    }

    /// branch argument count mismatch rejects.
    #[test]
    fn branch_arity_rejects() {
        let mut f = sum32_example();
        if let Terminator::Br(_, args) = &mut f.blocks[0].term {
            args.pop();
        }
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("arguments"), "unexpected error: {err}");
    }

    /// branch argument width mismatch rejects.
    #[test]
    fn branch_width_rejects() {
        let mut f = sum32_example();
        // pass len (i64) where the accumulator (i32) belongs
        if let Terminator::Br(_, args) = &mut f.blocks[0].term {
            args[0] = 1;
        }
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("width"), "unexpected error: {err}");
    }

    /// cbr on a non-i1 condition rejects.
    #[test]
    fn cbr_non_i1_rejects() {
        let mut f = sum32_example();
        if let Terminator::Cbr(cond, ..) = &mut f.blocks[1].term {
            *cond = 7; // len_p is i64, not i1
        }
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("i1"), "unexpected error: {err}");
    }

    /// return width mismatch rejects.
    #[test]
    fn return_width_rejects() {
        let mut f = sum32_example();
        f.result_ty = Ty::I64;
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("result"), "unexpected error: {err}");
    }

    /// dominance: a use in the entry block of a loop-body value rejects -
    /// the body does not dominate the entry.
    #[test]
    fn dominance_violation_rejects() {
        let mut f = sum32_example();
        // entry passes the body's acc2 (defined in block 2) into the loop
        if let Terminator::Br(_, args) = &mut f.blocks[0].term {
            args[0] = 14;
        }
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("dominate"), "unexpected error: {err}");
    }

    /// Out-of-range branch targets are static type errors, not panics.
    #[test]
    fn out_of_range_branch_target_rejects() {
        let mut f = sum32_example();
        if let Terminator::Br(target, _) = &mut f.blocks[0].term {
            *target = 99;
        }
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("target"), "unexpected error: {err}");
    }

    /// memory loads must address through i64 values.
    #[test]
    fn load_address_width_rejects() {
        let mut f = sum32_example();
        // load through the i32 accumulator instead of the i64 pointer
        f.blocks[2].insts[0].op = Op::Load8(MemObj("mem0"), 9);
        let err = type_check(&f).unwrap_err();
        assert!(err.contains("width"), "unexpected error: {err}");
    }
}
