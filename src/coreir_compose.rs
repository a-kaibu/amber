//! Composition for the Core IR: function contracts at call boundaries
//! and compilation by inlining - the second increment of the Phase 2
//! implementation example, `docs/regions-effects-contracts-design.md`
//! Sections 4, 7 and 8.
//!
//! Two compile-time artifacts live here:
//!
//! - **Contract discharge at call sites** (`check_calls`): the callee's
//!   memory contract - its declared regions in terms of its own entry
//!   parameters - is instantiated with the caller's actual argument
//!   forms, and containment in the caller's own regions is proven in the
//!   linear fragment with the call block's hypotheses.  This is the
//!   memory-safety and framing content of the design's contract
//!   discipline: the handoff is checked arithmetic, never a shape
//!   assumption.  Effects in the initial slice are read-only - stores
//!   arrive with the write-effect discipline, and the exclusivity rule
//!   of design Section 3 is documented here as its future boundary.
//!
//! - **Compilation by inlining** (`inline_program`): implementation
//!   freedom in its purest form.  The contract is what checking relies
//!   on; the call mechanism is the compiler's choice.  Inlining the
//!   callee means the machine artifact is one piece of straight machine
//!   code and the artifact-first audit validates it exactly as it
//!   validates any artifact - no compositional machinery needs trusting,
//!   because composition never reaches the trust boundary.  Separate
//!   compilation with machine-level calls is a later increment; the
//!   contract discipline checked here is unchanged by it.
//!
//! Ghost arithmetic flows through inlining exactly as the design
//! requires: the callee's loop invariants are remapped with the body,
//! and the entry-parameter substitution rewrites them into facts about
//! the caller's actuals - the invariant that justified the callee's
//! memory use in isolation justifies the inlined memory use in context,
//! with no additional proof content.

use crate::coreir::*;
use crate::coreir_region::{Affine, analyze, facts_for, prove_nonneg, region_form};
use std::collections::HashMap;

/// Instantiate a callee region term with the caller's actual argument
/// forms: entry parameters substitute to the affine forms of the call's
/// arguments, everything else structurally unchanged.
fn instantiate(term: &RegionTerm, actuals: &HashMap<ValueId, Affine>) -> Result<Affine, String> {
    match term {
        RegionTerm::Param(v) => actuals
            .get(v)
            .cloned()
            .ok_or_else(|| format!("region term references %{v} which is not an entry parameter")),
        RegionTerm::Const(k) => Ok(Affine::konst(*k as i128)),
        RegionTerm::Add(a, b) => Ok(instantiate(a, actuals)?.add(&instantiate(b, actuals)?)),
    }
}

/// Discharge the memory contract of every call in `f` against the
/// caller's own memory declarations.  Rejection is a compile-time error;
/// acceptance is never a guarantee - the artifact-first audit decides.
pub fn check_calls(f: &Function, program: &[Function]) -> Result<(), String> {
    let forms = analyze(f);
    for (b, block) in f.blocks.iter().enumerate() {
        let hypotheses = facts_for(f, b);
        for inst in &block.insts {
            let Op::Call(name, args) = &inst.op else {
                continue;
            };
            let callee = program
                .iter()
                .find(|g| g.name == *name)
                .ok_or_else(|| format!("call to unknown function {name}"))?;
            // actual argument forms keyed by the callee's entry parameters
            let mut actuals: HashMap<ValueId, Affine> = HashMap::new();
            for ((pv, _), av) in callee.blocks[0].params.iter().zip(args.iter()) {
                actuals.insert(
                    *pv,
                    forms.get(av).cloned().unwrap_or_else(|| Affine::atom(*av)),
                );
            }
            for decl in &callee.mem {
                let base = instantiate(&decl.base, &actuals)?;
                let length = instantiate(&decl.length, &actuals)?;
                let end = base.add(&length);
                // the caller must hold a region of the same object that
                // covers the callee's extent, with at least the
                // permissions and initialization the callee requires
                let covering: Vec<&MemDecl> = f.mem.iter().filter(|d| d.obj == decl.obj).collect();
                if covering.is_empty() {
                    return Err(format!(
                        "call to {name} in block {b} requires memory object {} \
                         the caller does not hold",
                        decl.obj.0
                    ));
                }
                let mut justified = false;
                for outer in &covering {
                    if decl.readable && !outer.readable {
                        continue;
                    }
                    if decl.writable && !outer.writable {
                        continue;
                    }
                    if decl.initialized && !outer.initialized {
                        continue;
                    }
                    let obase = region_form(&outer.base);
                    let oend = obase.add(&region_form(&outer.length));
                    let lower_ok = prove_nonneg(&base.sub(&obase), &hypotheses);
                    let upper_ok = prove_nonneg(&oend.sub(&end), &hypotheses);
                    if lower_ok && upper_ok {
                        justified = true;
                        break;
                    }
                }
                if !justified {
                    return Err(format!(
                        "call to {name} in block {b}: the callee's extent in memory \
                         object {} is not provably contained in any region the caller \
                         holds - the contract discipline rejects the handoff statically",
                        decl.obj.0
                    ));
                }
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Inlining
// ---------------------------------------------------------------------------

/// Remap every value use in an operation through `f`.
fn remap_op(op: &mut Op, f: &dyn Fn(ValueId) -> ValueId) {
    match op {
        Op::Const(..) => {}
        Op::Add(_, a, b)
        | Op::Sub(_, a, b)
        | Op::Xor(_, a, b)
        | Op::And(_, a, b)
        | Op::Ult(_, a, b)
        | Op::Slt(_, a, b)
        | Op::Eq(_, a, b) => {
            *a = f(*a);
            *b = f(*b);
        }
        Op::Shr(_, a, _) | Op::Zext(_, a) | Op::Trunc(_, a) | Op::Load8(_, a) => {
            *a = f(*a);
        }
        Op::Select(_, c, t, e) => {
            *c = f(*c);
            *t = f(*t);
            *e = f(*e);
        }
        Op::Store8(_, a, v) => {
            *a = f(*a);
            *v = f(*v);
        }
        Op::Call(_, args) => {
            for a in args.iter_mut() {
                *a = f(*a);
            }
        }
    }
}

fn remap_term(
    term: &mut Terminator,
    f: &dyn Fn(ValueId) -> ValueId,
    g: &dyn Fn(BlockId) -> BlockId,
) {
    match term {
        Terminator::Br(t, args) => {
            *t = g(*t);
            for a in args.iter_mut() {
                *a = f(*a);
            }
        }
        Terminator::Cbr(c, tt, targs, ft, fargs) => {
            *c = f(*c);
            *tt = g(*tt);
            *ft = g(*ft);
            for a in targs.iter_mut().chain(fargs.iter_mut()) {
                *a = f(*a);
            }
        }
        Terminator::Ret(v) => {
            *v = f(*v);
        }
    }
}

fn remap_affine(expr: &AffineExpr, f: &dyn Fn(ValueId) -> ValueId) -> AffineExpr {
    match expr {
        AffineExpr::Value(v) => AffineExpr::Value(f(*v)),
        AffineExpr::Const(k) => AffineExpr::Const(*k),
        AffineExpr::Add(a, b) => {
            AffineExpr::Add(Box::new(remap_affine(a, f)), Box::new(remap_affine(b, f)))
        }
    }
}

/// The largest value id in use anywhere in the function.
fn max_value(f: &Function) -> ValueId {
    let mut top = 0;
    for block in &f.blocks {
        for (v, _) in &block.params {
            top = top.max(*v);
        }
        for inst in &block.insts {
            top = top.max(inst.result);
            for operand in inst.op.operands() {
                top = top.max(operand);
            }
        }
    }
    top
}

/// Inline one call site: the instruction at `inst_index` of block
/// `block_index` in `f`, calling `callee`.  The transformation:
///
/// - the callee's blocks are copied with every value id and block index
///   shifted beyond anything in use - freshness by construction;
/// - the callee's entry parameters are *substituted away entirely*: their
///   uses - including the uses inside ghost invariant expressions - are
///   rewritten to the call's actual argument values, so the inlined
///   reasoning speaks of the caller's values directly and no equality
///   transport is ever needed;
/// - the caller's block is split at the call: the prefix branches to the
///   callee-entry copy, the callee's returns become branches to the
///   suffix, and the call's result value becomes the suffix block's
///   parameter - SSA identifiers stable throughout, dominance inherited
///   from the path structure.
fn inline_one(
    f: &mut Function,
    block_index: usize,
    inst_index: usize,
    callee: &Function,
) -> Result<(), String> {
    let (result_value, args) = match &f.blocks[block_index].insts[inst_index].op {
        Op::Call(_, args) => (f.blocks[block_index].insts[inst_index].result, args.clone()),
        _ => return Err("inline_one target is not a call".into()),
    };
    let value_base = max_value(f).max(max_value(callee)) + 1;
    let block_base = f.blocks.len() as BlockId;

    // clone and shift the callee
    let shift = |v: ValueId| v + value_base;
    let bshift = |b: BlockId| b + block_base;
    let mut copy: Vec<Block> = callee
        .blocks
        .iter()
        .map(|block| {
            let mut params = block.params.clone();
            for (v, _) in params.iter_mut() {
                *v = shift(*v);
            }
            let mut insts = block.insts.clone();
            for inst in insts.iter_mut() {
                inst.result = shift(inst.result);
                remap_op(&mut inst.op, &shift);
            }
            let mut term = block.term.clone();
            remap_term(&mut term, &shift, &bshift);
            Block {
                params,
                insts,
                term,
            }
        })
        .collect();

    // entry-parameter substitution: every use of a callee entry
    // parameter - in operations, terminators and ghost invariants alike -
    // becomes the actual argument value
    let mut substitution: HashMap<ValueId, ValueId> = HashMap::new();
    for ((pv, _), av) in callee.blocks[0].params.iter().zip(args.iter()) {
        substitution.insert(shift(*pv), *av);
    }
    let subst = |v: ValueId| substitution.get(&v).copied().unwrap_or(v);
    for block in copy.iter_mut() {
        for inst in block.insts.iter_mut() {
            remap_op(&mut inst.op, &subst);
        }
        remap_term(&mut block.term, &subst, &|b| b);
    }
    // the entry copy drops its parameters: the arguments are already
    // substituted, and the block is reached exactly once from the prefix
    copy[0].params.clear();

    // the callee copy's ghost invariants: shift block keys, shift and
    // substitute the value references
    let mut copy_invariants: HashMap<BlockId, Vec<InvFact>> = HashMap::new();
    for (bk, facts) in &callee.invariants {
        let remapped: Vec<InvFact> = facts
            .iter()
            .map(|fact| match fact {
                InvFact::Eq(x, y) => InvFact::Eq(
                    remap_affine(&remap_affine(x, &shift), &subst),
                    remap_affine(&remap_affine(y, &shift), &subst),
                ),
                InvFact::Le(x, y) => InvFact::Le(
                    remap_affine(&remap_affine(x, &shift), &subst),
                    remap_affine(&remap_affine(y, &shift), &subst),
                ),
            })
            .collect();
        copy_invariants.insert(bshift(*bk), remapped);
    }

    // the callee copy's loop annotations: same shift, and the clock /
    // accumulator value references ride the entry-parameter substitution
    // exactly like the invariant arithmetic does
    let mut copy_loop_annotations: HashMap<BlockId, crate::coreir::LoopAnnotation> = HashMap::new();
    for (bk, ann) in &callee.loop_annotations {
        let clock = match ann.clock {
            crate::coreir::LoopClock::Countdown(v) => {
                crate::coreir::LoopClock::Countdown(subst(shift(v)))
            }
            crate::coreir::LoopClock::Forward(v) => {
                crate::coreir::LoopClock::Forward(subst(shift(v)))
            }
        };
        copy_loop_annotations.insert(
            bshift(*bk),
            crate::coreir::LoopAnnotation {
                clock,
                accumulator: ann
                    .accumulator
                    .as_ref()
                    .map(|(v, def)| (subst(shift(*v)), def.clone())),
                copies: ann.copies.clone(),
                maps: ann.maps.clone(),
            },
        );
    }

    // split the caller block at the call
    let suffix_id = (block_base + callee.blocks.len() as BlockId) as BlockId;
    let original = &mut f.blocks[block_index];
    let suffix_insts = original.insts.split_off(inst_index + 1);
    let suffix_term = original.term.clone();
    // remove the call instruction itself from the prefix
    original.insts.pop();
    // the prefix branches to the callee-entry copy
    original.term = Terminator::Br(block_base, Vec::new());

    // callee returns become branches to the suffix, passing the result
    for block in copy.iter_mut() {
        if let Terminator::Ret(v) = block.term.clone() {
            block.term = Terminator::Br(suffix_id, vec![v]);
        }
    }

    // the suffix: the call result is its parameter
    let suffix = Block {
        params: vec![(result_value, callee.result_ty)],
        insts: suffix_insts,
        term: suffix_term,
    };

    // assemble: callee copies land at block_base.. in order, the suffix
    // last; the ghost anchoring follows the copy keys exactly
    f.blocks.extend(copy);
    f.blocks.push(suffix);
    f.invariants.extend(copy_invariants);
    f.loop_annotations.extend(copy_loop_annotations);
    Ok(())
}

/// Reject cyclic call graphs: inlining is total exactly on acyclic
/// structure, and recursion is outside the initial scope (design
/// Section 7) rather than silently half-supported.
fn check_acyclic(program: &[Function]) -> Result<(), String> {
    for f in program {
        // depth-first reachability from f back to f
        let mut stack: Vec<String> = vec![f.name.clone()];
        let mut seen: Vec<String> = Vec::new();
        while let Some(name) = stack.pop() {
            for g in program.iter().filter(|g| g.name == name) {
                for block in &g.blocks {
                    for inst in &block.insts {
                        if let Op::Call(target, _) = &inst.op {
                            if *target == f.name {
                                return Err(format!(
                                    "cyclic call graph through {} - recursion is outside                                      the initial scope",
                                    f.name
                                ));
                            }
                            let target = target.to_string();
                            if !seen.contains(&target) {
                                seen.push(target.clone());
                                stack.push(target);
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// Compile a program to one function by inlining every call,
/// outermost-first: contract discharge runs on the original program
/// first - the composition discipline is checked where the contracts
/// live - and the inlined result is the single artifact the backend
/// compiles and the audit validates.
pub fn inline_program(entry: &Function, program: &[Function]) -> Result<Function, String> {
    check_acyclic(program)?;
    check_calls(entry, program)?;
    let mut work = entry.clone();
    // nested callees discharge their own contracts as inlining exposes
    // them - iterate to the fixpoint, bounded by the acyclic structure
    for _ in 0..256 {
        let mut site: Option<(usize, usize)> = None;
        'scan: for (b, block) in work.blocks.iter().enumerate() {
            for (i, inst) in block.insts.iter().enumerate() {
                if matches!(inst.op, Op::Call(..)) {
                    site = Some((b, i));
                    break 'scan;
                }
            }
        }
        let Some((b, i)) = site else {
            return Ok(work);
        };
        let Op::Call(name, _) = &work.blocks[b].insts[i].op else {
            unreachable!()
        };
        let callee = program
            .iter()
            .find(|g| g.name == *name)
            .ok_or_else(|| format!("call to unknown function {name}"))?;
        // the callee's own calls discharge against the callee's regions
        check_calls(callee, program)?;
        inline_one(&mut work, b, i, callee)?;
    }
    Err(
        "inlining did not terminate within 256 iterations on an acyclic graph - \
         the program structure is beyond the initial scope"
            .into(),
    )
}

/// The identity composition: a caller whose entire body is one call
/// to the byte-sum callee.  Thin on purpose - the point is the
/// machinery, not the program.
pub fn wrapper_example() -> Function {
    let ptr_in = 0u32;
    let len_in = 1u32;
    let result = 2u32;
    Function {
        name: "wrapper".into(),
        result_ty: Ty::I32,
        mem: vec![MemDecl {
            obj: MemObj("mem0"),
            base: RegionTerm::Param(ptr_in),
            length: RegionTerm::Param(len_in),
            readable: true,
            writable: false,
            initialized: true,
        }],
        invariants: HashMap::new(),
        contract: Some(
            "length 0..=64
abi input-len
def sum = fold(i, 0, len, const32(0), add32(acc, zext32(input(i))))
result u32 = sum"
                .into(),
        ),
        loop_annotations: HashMap::new(),
        blocks: vec![Block {
            params: vec![(ptr_in, Ty::I64), (len_in, Ty::I64)],
            insts: vec![Inst {
                result,
                op: Op::Call("sum32", vec![ptr_in, len_in]),
            }],
            term: Terminator::Ret(result),
        }],
    }
}

/// The write-side identity composition: a caller whose entire body is
/// one call to the byte-copy callee.  The callee writes the output
/// object end to end - the composition discipline face of writes:
/// the handoff containment discharges at the call site, and the frame
/// structure falls out of exclusivity - the callee's write footprint
/// can only overlap the caller's writable region it was handed, because
/// every other region of the object is already disjoint from it.
pub fn copy_wrapper_example() -> Function {
    let dst_in = 0u32;
    let src_in = 1u32;
    let len_in = 2u32;
    let result = 3u32;
    Function {
        name: "copy_wrapper".into(),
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
        invariants: HashMap::new(),
        contract: Some(
            "length 64..=64
abi output-input-len
output[0..len] = input"
                .into(),
        ),
        loop_annotations: HashMap::new(),
        blocks: vec![Block {
            params: vec![(dst_in, Ty::I64), (src_in, Ty::I64), (len_in, Ty::I64)],
            insts: vec![Inst {
                result,
                op: Op::Call("copy8", vec![dst_in, src_in, len_in]),
            }],
            term: Terminator::Ret(result),
        }],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Contract discharge: the exact handoff passes.
    #[test]
    fn exact_handoff_passes() {
        let program = vec![wrapper_example(), crate::coreir::sum32_example()];
        crate::coreir::type_check_program(&program).unwrap();
        check_calls(&program[0], &program).unwrap();
    }

    /// A handoff that overstates the length by one is statically
    /// rejected: the callee's extent then provably escapes the caller's
    /// region - the memory-safety content of the contract discipline.
    #[test]
    fn overstated_handoff_rejected() {
        let mut wrapper = wrapper_example();
        // extend the caller's length argument by one byte beyond its own
        // region: len_in + 1 as the length actual - construct it as
        // arithmetic in the caller
        let len_in = 1u32;
        let one = 3u32;
        let len_plus = 4u32;
        let result = 2u32;
        wrapper.blocks[0].insts = vec![
            Inst {
                result: one,
                op: Op::Const(Ty::I64, 1),
            },
            Inst {
                result: len_plus,
                op: Op::Add(Ty::I64, len_in, one),
            },
            Inst {
                result,
                op: Op::Call("sum32", vec![0u32, len_plus]),
            },
        ];
        let program = vec![wrapper, crate::coreir::sum32_example()];
        crate::coreir::type_check_program(&program).unwrap();
        assert!(check_calls(&program[0], &program).is_err());
    }

    /// Inlining produces a single self-contained function that passes
    /// every static discipline - type correctness and the memory
    /// discipline alike - with the callee's loop structure intact.
    #[test]
    fn inlined_composition_passes_all_disciplines() {
        let program = vec![wrapper_example(), crate::coreir::sum32_example()];
        let inlined = inline_program(&program[0], &program).unwrap();
        // no calls remain
        assert!(
            !inlined
                .blocks
                .iter()
                .flat_map(|b| b.insts.iter())
                .any(|i| matches!(i.op, Op::Call(..)))
        );
        crate::coreir::type_check(&inlined).unwrap();
        crate::coreir_region::check_memory(&inlined).unwrap();
        // and the machine-code backend accepts it: the composition
        // compiles end to end
        crate::coreir_x86::lower(&inlined).unwrap();
    }

    /// Write composition: the copy handoff discharges - the callee's
    /// write footprint lands exactly in the caller's writable region.
    #[test]
    fn copy_handoff_passes() {
        let program = vec![copy_wrapper_example(), crate::coreir::copy8_example()];
        crate::coreir::type_check_program(&program).unwrap();
        check_calls(&program[0], &program).unwrap();
    }

    /// A write handoff into a read-only region is statically rejected:
    /// handing the input object as the output is exactly the aliasing
    /// bug the discipline exists to catch.
    #[test]
    fn write_into_readonly_rejected() {
        let mut wrapper = copy_wrapper_example();
        // the handoff targets a region the caller holds read-only:
        // containment arithmetic closes but the permission check must
        // reject - writes can never flow into a read-only region
        wrapper.mem[1].writable = false;
        let program = vec![wrapper, crate::coreir::copy8_example()];
        crate::coreir::type_check_program(&program).unwrap();
        assert!(check_calls(&program[0], &program).is_err());
    }

    /// The write composition inlines and passes every static discipline:
    /// the callee's stores re-justify against the caller's regions
    /// with the cursor invariant carried through the substitution.
    #[test]
    fn inlined_copy_composition_passes_all_disciplines() {
        let program = vec![copy_wrapper_example(), crate::coreir::copy8_example()];
        let inlined = inline_program(&program[0], &program).unwrap();
        assert!(
            !inlined
                .blocks
                .iter()
                .flat_map(|b| b.insts.iter())
                .any(|i| matches!(i.op, Op::Call(..)))
        );
        crate::coreir::type_check(&inlined).unwrap();
        crate::coreir_region::check_memory(&inlined).unwrap();
        crate::coreir_x86::lower(&inlined).unwrap();
    }

    /// Recursion is rejected explicitly, never silently mishandled.
    #[test]
    fn recursion_rejected() {
        let mut recursive = wrapper_example();
        recursive.blocks[0].insts[0].op = Op::Call("wrapper", vec![0u32, 1u32]);
        let program = vec![recursive];
        assert!(inline_program(&program[0], &program).is_err());
    }
}
