//! Compile-time memory discipline for the Core IR: the static region
//! checker of `docs/regions-effects-contracts-design.md` Sections 1-3.
//!
//! Every memory operation is validated against the function's declared
//! memory objects - affine arithmetic over mathematical integers, with
//! loop invariants as generation-supplied ghost hypotheses and branch
//! conditions propagated through edges as exact facts.
//!
//! Position in the trust architecture: this is generation-side static
//! checking, exactly as the design document fixes.  Its purpose is early
//! rejection and evidence structure - never assurance.  The artifact-first
//! audit re-validates the machine code against the contract independently,
//! so incompleteness here costs convenience (legal programs rejected),
//! and the integer abstraction of machine arithmetic cannot produce a
//! wrong guarantee either: a program this checker wrongly accepts still
//! faces the audit.  Both directions are honest by construction.
//!
//! The arithmetic decision procedure is Fourier-Motzkin elimination over
//! the linear fragment: solver-less, deterministic, total, and free of
//! the ordering sensitivities a rewriting procedure would have.  It is a
//! rational relaxation of the natural arithmetic - sound in the direction
//! the checker needs, since a system infeasible over the rationals is
//! infeasible over the naturals - and deliberately incomplete in the
//! other direction: facts the fragment cannot carry are rejection, never
//! assumption.  This is the design's small-arithmetic discipline (Section
//! 6), sharing semantics with the audit's rewriting procedure though not
//! implementation - exactly the arrangement Section 11 leaves open.

use crate::coreir::*;
use std::collections::{BTreeMap, HashMap};

/// An affine form in mathematical integers: a constant plus coefficients
/// over atoms.  Atoms are SSA values the analysis cannot decompose -
/// parameters, loads, non-affine operations - each known non-negative by
/// the natural-length discipline of the memory contracts they serve.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Affine {
    pub(crate) constant: i128,
    pub(crate) coeffs: BTreeMap<ValueId, i128>,
}

impl Affine {
    pub(crate) fn atom(v: ValueId) -> Self {
        Affine {
            constant: 0,
            coeffs: BTreeMap::from([(v, 1)]),
        }
    }
    pub(crate) fn konst(k: i128) -> Self {
        Affine {
            constant: k,
            coeffs: BTreeMap::new(),
        }
    }
    pub(crate) fn add(&self, other: &Affine) -> Affine {
        let mut coeffs = self.coeffs.clone();
        for (atom, coeff) in &other.coeffs {
            let entry = coeffs.entry(*atom).or_insert(0);
            *entry += coeff;
            if *entry == 0 {
                coeffs.remove(atom);
            }
        }
        Affine {
            constant: self.constant + other.constant,
            coeffs,
        }
    }
    fn neg(&self) -> Affine {
        Affine {
            constant: -self.constant,
            coeffs: self.coeffs.iter().map(|(a, c)| (*a, -c)).collect(),
        }
    }
    pub(crate) fn sub(&self, other: &Affine) -> Affine {
        self.add(&other.neg())
    }
}

/// A linear inequality `form >= 0` in the Fourier-Motzkin system.
pub(crate) type Inequality = Affine;

/// Fourier-Motzkin feasibility over the rationals: eliminate every atom
/// and decide whether the remaining constant-only system is consistent.
/// Soundly incomplete for naturals in exactly one direction - rational
/// feasibility does not imply natural feasibility, but infeasibility
/// does - and capped against combinatorial blowup, since the systems the
/// memory discipline generates are small and anything larger is a
/// generation problem to restructure, never a reason to guess.
fn fm_infeasible(system: &[Inequality]) -> bool {
    let mut current: Vec<Inequality> = system.to_vec();
    loop {
        if current.len() > 4096 {
            // blowup cap: sound failure - the caller treats indeterminate
            // as unproven
            return false;
        }
        // collect atoms still present
        let mut atoms: Vec<ValueId> = Vec::new();
        for ineq in &current {
            for atom in ineq.coeffs.keys() {
                if !atoms.contains(atom) {
                    atoms.push(*atom);
                }
            }
        }
        let Some(&var) = atoms.first() else {
            // constant-only system: infeasible iff some constant is negative
            return current.iter().any(|ineq| ineq.constant < 0);
        };
        let mut positives: Vec<&Inequality> = Vec::new();
        let mut negatives: Vec<&Inequality> = Vec::new();
        let mut zeros: Vec<Inequality> = Vec::new();
        for ineq in &current {
            match ineq.coeffs.get(&var).copied().unwrap_or(0).cmp(&0) {
                std::cmp::Ordering::Greater => positives.push(ineq),
                std::cmp::Ordering::Less => negatives.push(ineq),
                std::cmp::Ordering::Equal => zeros.push(ineq.clone()),
            }
        }
        let mut next: Vec<Inequality> = zeros;
        if positives.is_empty() || negatives.is_empty() {
            // unbounded direction: the variable can be driven to satisfy
            // its constraints, so they drop out entirely
            current = next;
            continue;
        }
        // normalize each inequality so the variable coefficient is +/-1,
        // then combine every positive with every negative
        let scale = |ineq: &Inequality| -> (i128, Inequality) {
            let c = ineq.coeffs[&var].abs();
            (c, ineq.clone())
        };
        for pos in &positives {
            let (pc, pf) = scale(pos);
            for neg in &negatives {
                let (nc, nf) = scale(neg);
                // lcm combination: nc*pf + pc*nf eliminates var exactly.
                // Coefficient blowup can overflow exact arithmetic on
                // adversarial input; overflow is indeterminate - sound
                // failure - never a wrapped proof.
                let Some(constant) = pf
                    .constant
                    .checked_mul(nc)
                    .and_then(|a| nf.constant.checked_mul(pc).and_then(|b| a.checked_add(b)))
                else {
                    return false;
                };
                let mut combined = Affine::konst(constant);
                let mut coeffs: BTreeMap<ValueId, i128> = BTreeMap::new();
                let mut overflow = false;
                for (atom, coeff) in &pf.coeffs {
                    match coeff.checked_mul(nc) {
                        Some(c) => {
                            coeffs.insert(*atom, c);
                        }
                        None => overflow = true,
                    }
                }
                for (atom, coeff) in &nf.coeffs {
                    match coeff.checked_mul(pc) {
                        Some(c) => {
                            let entry = coeffs.entry(*atom).or_insert(0);
                            match entry.checked_add(c) {
                                Some(total) => {
                                    *entry = total;
                                    if total == 0 {
                                        coeffs.remove(atom);
                                    }
                                }
                                None => overflow = true,
                            }
                        }
                        None => overflow = true,
                    }
                }
                if overflow {
                    return false;
                }
                combined.coeffs = coeffs;
                next.push(combined);
            }
        }
        current = next;
    }
}

/// Prove that `d >= 0` follows from the given inequality hypotheses
/// (`q >= 0` shapes) with every atom a natural.  The proof obligation is
/// the infeasibility of the negation: over mathematical integers `d < 0`
/// is `d <= -1`, so add `-d - 1 >= 0` - the rational relaxation keeps
/// the sound direction exactly.
pub(crate) fn prove_nonneg(d: &Affine, hypotheses: &[Inequality]) -> bool {
    let mut system: Vec<Inequality> = hypotheses.to_vec();
    // atoms are naturals: non-negative by sort
    let mut atoms: Vec<ValueId> = Vec::new();
    for ineq in system.iter().chain(std::iter::once(d)) {
        for atom in ineq.coeffs.keys() {
            if !atoms.contains(atom) {
                atoms.push(*atom);
            }
        }
    }
    for atom in atoms {
        system.push(Affine::atom(atom));
    }
    // the negation of the goal, integer-encoded
    system.push(d.neg().sub(&Affine::konst(1)));
    fm_infeasible(&system)
}

/// Forward affine analysis: the affine form of every analysable SSA
/// value.  Values outside the affine fragment (loads, non-linear
/// operations) are opaque atoms - sound, since atoms are only ever
/// assumed non-negative.
pub(crate) fn analyze(f: &Function) -> HashMap<ValueId, Affine> {
    let mut forms: HashMap<ValueId, Affine> = HashMap::new();
    for block in &f.blocks {
        for (v, ty) in &block.params {
            if *ty == Ty::I64 {
                forms.insert(*v, Affine::atom(*v));
            }
        }
        for inst in &block.insts {
            let form = match &inst.op {
                Op::Const(_, value) => Affine::konst(*value as i128),
                Op::Add(ty, a, b) if *ty == Ty::I64 => match (forms.get(a), forms.get(b)) {
                    (Some(x), Some(y)) => x.add(y),
                    _ => Affine::atom(inst.result),
                },
                Op::Sub(ty, a, b) if *ty == Ty::I64 => match (forms.get(a), forms.get(b)) {
                    (Some(x), Some(y)) => x.sub(y),
                    _ => Affine::atom(inst.result),
                },
                _ => Affine::atom(inst.result),
            };
            forms.insert(inst.result, form);
        }
    }
    forms
}

/// Translate a region term (compile-time affine over entry parameters)
/// into the affine form - entry parameters are already atoms.
pub(crate) fn region_form(term: &RegionTerm) -> Affine {
    match term {
        RegionTerm::Param(v) => Affine::atom(*v),
        RegionTerm::Const(k) => Affine::konst(*k as i128),
        RegionTerm::Add(a, b) => region_form(a).add(&region_form(b)),
    }
}

/// Translate an invariant affine expression with SSA values expanded
/// through the forward affine analysis.  The expansion is exact - the
/// analyzed form of every analysable value IS the value's mathematical
/// content - and it is what makes a computed anchor (the scratch arena
/// base src+len, an SSA addition rather than an entry parameter) connect
/// to the region extent the memory discipline checks against.  Values
/// outside the affine fragment stay atoms, exactly as before.
fn inv_form_expanded(expr: &AffineExpr, forms: &HashMap<ValueId, Affine>) -> Affine {
    match expr {
        AffineExpr::Value(v) => forms.get(v).cloned().unwrap_or_else(|| Affine::atom(*v)),
        AffineExpr::Const(k) => Affine::konst(*k as i128),
        AffineExpr::Add(a, b) => inv_form_expanded(a, forms).add(&inv_form_expanded(b, forms)),
    }
}

/// Collect the inequality hypotheses of one block: invariant hypotheses
/// anchored at the block, plus the exact edge facts.  A conditional
/// branch's condition is a comparison instruction in the predecessor; on
/// the edge where the comparison fails, the compared operand is nonzero -
/// at least one in naturals - and the fact transfers to the target block
/// through the argument the operand rides in on.
pub(crate) fn facts_for(f: &Function, b: usize) -> Vec<Inequality> {
    let forms = analyze(f);
    let mut hypotheses: Vec<Inequality> = Vec::new();
    // invariant hypotheses anchored at this block - ghost arithmetic,
    // with computed SSA anchors expanded through the forward analysis
    if let Some(invs) = f.invariants.get(&(b as BlockId)) {
        for inv in invs {
            match inv {
                InvFact::Eq(x, y) => {
                    let xa = inv_form_expanded(x, &forms);
                    let ya = inv_form_expanded(y, &forms);
                    // an equality is a pair of inequalities in the system
                    hypotheses.push(xa.sub(&ya));
                    hypotheses.push(ya.sub(&xa));
                }
                InvFact::Le(x, y) => {
                    hypotheses
                        .push(inv_form_expanded(y, &forms).sub(&inv_form_expanded(x, &forms)));
                }
            }
        }
    }
    // edge facts: scan predecessors for terminators targeting this block
    for pred in &f.blocks {
        let transfer =
            |cond: ValueId, true_edge: bool, args: &[ValueId], out: &mut Vec<Inequality>| {
                // Resolve the condition value to its defining comparison in
                // the predecessor.  Equality keeps the original countdown
                // fact: failing a zero test means the tested operand is at
                // least one.  Unsigned less-than is exact on both edges:
                // true is right - left - 1 >= 0, false is left - right >= 0.
                let Some(def) = pred.insts.iter().find(|i| i.result == cond) else {
                    return;
                };
                match def.op {
                    Op::Eq(_, operand, other) => {
                        if true_edge {
                            return;
                        }
                        // zero constants are function-scoped SSA values - the
                        // definition may live in any dominating block, so resolve
                        // across the whole function rather than the predecessor alone
                        let defines_zero = |v: ValueId| -> bool {
                            f.blocks
                                .iter()
                                .flat_map(|bl| bl.insts.iter())
                                .any(|i| i.result == v && matches!(i.op, Op::Const(_, 0)))
                        };
                        if !defines_zero(other) && !defines_zero(operand) {
                            return;
                        }
                        let tested = if defines_zero(other) { operand } else { other };
                        if let Some(pos) = args.iter().position(|a| *a == tested) {
                            let pv = f.blocks[b].params[pos].0;
                            out.push(Affine::atom(pv).sub(&Affine::konst(1)));
                        }
                    }
                    Op::Ult(_, left, right) => {
                        let Some(left_pos) = args.iter().position(|a| *a == left) else {
                            return;
                        };
                        let Some(right_pos) = args.iter().position(|a| *a == right) else {
                            return;
                        };
                        let left = Affine::atom(f.blocks[b].params[left_pos].0);
                        let right = Affine::atom(f.blocks[b].params[right_pos].0);
                        if true_edge {
                            out.push(right.sub(&left).sub(&Affine::konst(1)));
                        } else {
                            out.push(left.sub(&right));
                        }
                    }
                    _ => {}
                }
            };
        match &pred.term {
            Terminator::Cbr(cond, tt, targs, ft, fargs) => {
                if *tt as usize == b {
                    transfer(*cond, true, targs, &mut hypotheses);
                }
                if *ft as usize == b {
                    transfer(*cond, false, fargs, &mut hypotheses);
                }
            }
            _ => {}
        }
    }
    hypotheses
}

/// The static memory discipline: validate every memory access against
/// the declared regions.  Rejection is a compile-time error; acceptance
/// means every access is justified in the fragment - never a guarantee,
/// which is the audit's role.
pub fn check_memory(f: &Function) -> Result<(), String> {
    let forms = analyze(f);
    // Write-before-read initialization across sequential loops: a region
    // uninitialized at entry is readable in blocks AFTER the head of a
    // loop whose copy annotation writes it, in machine-layout order.
    // The discipline is the compiler checking its own construction -
    // the annotations are exactly the compiler's knowledge that the
    // earlier loop stores the region's contents before control reaches
    // the later reads, and machine order conservatively rejects reads
    // positioned before the writing loop.  This is a compile-time
    // approximation of the ordering, never a coverage proof: whether the
    // writes actually establish the bytes the reads consume is the
    // artifact audit's obligation, discharged solver-less against the
    // derived evidence.  Single-loop functions carry no cross-loop
    // initialization and the discipline is exactly the entry flag there.
    let mut initialized_after: std::collections::HashMap<crate::coreir::MemObj, u32> =
        std::collections::HashMap::new();
    for (&head, ann) in f.loop_annotations.iter() {
        for (write, _) in &ann.copies {
            initialized_after
                .entry(*write)
                .and_modify(|h| *h = (*h).min(head))
                .or_insert(head);
        }
        // a map loop writes its object exactly as a copy loop does -
        // the positions behind the write cursor are the initialized
        // prefix, and the same positional approximation admits reads
        // after the head.  Within the writing loop itself this is the
        // readback shape of the memory-carried recurrences: the
        // discipline deliberately does not order reads against writes
        // inside one iteration - whether the read position is already
        // written is the artifact audit's write-chain obligation,
        // never this approximation's claim.
        for write in &ann.maps {
            initialized_after
                .entry(*write)
                .and_modify(|h| *h = (*h).min(head))
                .or_insert(head);
        }
    }
    for (b, block) in f.blocks.iter().enumerate() {
        let hypotheses = facts_for(f, b);
        for inst in &block.insts {
            let (obj, addr, write) = match &inst.op {
                Op::Load8(obj, addr) => (obj, addr, false),
                Op::Store8(obj, addr, _) => (obj, addr, true),
                _ => continue,
            };
            let candidates: Vec<&MemDecl> = f.mem.iter().filter(|d| d.obj == *obj).collect();
            if candidates.is_empty() {
                return Err(format!(
                    "memory access of object {} with no declaration in function {}",
                    obj.0, f.name
                ));
            }
            // several declarations may cover one object - disjoint
            // extents of different roles, exactly the positive case the
            // exclusivity rule admits.  The access is legal when some
            // one declaration permits it wholly; the arithmetic decides
            // which, never the declaration order.
            let addr_form = forms
                .get(addr)
                .cloned()
                .unwrap_or_else(|| Affine::atom(*addr));
            let access_end = addr_form.add(&Affine::konst(1));
            let mut justified = false;
            for decl in &candidates {
                if write {
                    if !decl.writable {
                        continue;
                    }
                } else {
                    let initialized = decl.initialized
                        || initialized_after
                            .get(obj)
                            .is_some_and(|h| (*h as usize) < b);
                    if !decl.readable || !initialized {
                        continue;
                    }
                }
                let base = region_form(&decl.base);
                let end = base.add(&region_form(&decl.length));
                let lower_ok = prove_nonneg(&addr_form.sub(&base), &hypotheses);
                let upper_ok = prove_nonneg(&end.sub(&access_end), &hypotheses);
                if lower_ok && upper_ok {
                    justified = true;
                    break;
                }
            }
            if !justified {
                return Err(format!(
                    "memory address %{addr} in block {b} is not provably inside any                      declared extent of {} with the required permissions - the memory                      discipline rejects it statically",
                    obj.0
                ));
            }
        }
    }
    // Exclusivity, the initial-scope form of design Section 3: at most
    // one writable declaration per memory object per function.  Writes
    // to overlapping extents of one object would make every read's
    // justification depend on ordering the fragment does not track;
    // the discipline declines the question entirely rather than
    // answering it half-way.  Read regions overlapping write regions of
    // one object inside one function face the same ordering problem and
    // are rejected the same way unless statically disjoint - the dynamic
    // initialization discipline that would order them is future work,
    // documented in the design rather than half-present here.
    {
        let mut writables: Vec<&MemDecl> = Vec::new();
        for decl in &f.mem {
            if decl.writable {
                if writables.iter().any(|w| w.obj == decl.obj) {
                    return Err(format!(
                        "memory object {} has more than one writable declaration -                          the initial-scope exclusivity discipline rejects it",
                        decl.obj.0
                    ));
                }
                writables.push(decl);
            }
        }
        for w in &writables {
            for other in &f.mem {
                if std::ptr::eq(*w, other) || other.obj != w.obj {
                    continue;
                }
                // overlapping same-object regions of different roles:
                // provable disjointness is required in the fragment,
                // with no hypotheses - the static footprint itself must
                // separate them
                let wb = region_form(&w.base);
                let we = wb.add(&region_form(&w.length));
                let ob = region_form(&other.base);
                let oe = ob.add(&region_form(&other.length));
                let apart = prove_nonneg(&ob.sub(&we), &[]) || prove_nonneg(&wb.sub(&oe), &[]);
                if !apart {
                    return Err(format!(
                        "memory object {} has a writable region overlapping another                          declaration - disjointness is not provable, and the                          discipline fails closed",
                        w.obj.0
                    ));
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The example itself passes the discipline: the byte loads of the
    /// sum loop are justified by the cursor invariant and the branch
    /// condition.
    #[test]
    fn sum32_example_passes_memory_discipline() {
        let f = sum32_example();
        check_memory(&f).unwrap();
    }

    #[test]
    fn sum32_forward_example_passes_memory_discipline() {
        let f = sum32_forward_example();
        check_memory(&f).unwrap();
    }

    /// A load at a constant zero address is statically rejected: nothing
    /// can place it at or above the symbolic region base.
    #[test]
    fn load_before_base_rejected() {
        let mut f = sum32_example();
        // value 3 is the hoisted constant zero64 - an address no
        // hypothesis can justify against a symbolic base
        f.blocks[2].insts[0].op = Op::Load8(MemObj("mem0"), 3);
        assert!(check_memory(&f).is_err());
    }

    /// A load through an unrelatable address atom is statically
    /// rejected: the accumulator is opaque to the cursor arithmetic.
    #[test]
    fn load_past_end_rejected() {
        let mut f = sum32_example();
        // value 9 is acc_b - affine-opaque and impossible to bound
        f.blocks[2].insts[0].op = Op::Load8(MemObj("mem0"), 9);
        assert!(check_memory(&f).is_err());
    }

    /// Without the invariant hypotheses the loop load is unprovable:
    /// the discipline fails closed rather than guessing.
    #[test]
    fn missing_invariant_rejects() {
        let mut f = sum32_example();
        f.invariants.clear();
        assert!(check_memory(&f).is_err());
    }

    /// A memory object with no declaration rejects every access.
    #[test]
    fn undeclared_object_rejects() {
        let mut f = sum32_example();
        f.blocks[2].insts[0].op = Op::Load8(MemObj("memX"), 10);
        assert!(check_memory(&f).is_err());
    }

    /// The subscan example passes the discipline both ways: the peel's
    /// straight-line accesses are justified by the entry length
    /// precondition, and the readback load inside the writing loop is
    /// admitted by the loop's own map correspondence - the positional
    /// approximation exactly as documented, with coverage left to the
    /// artifact audit.
    #[test]
    fn subscan_example_passes_memory_discipline() {
        let f = crate::coreir::subscan_example();
        check_memory(&f).unwrap();
    }

    /// The readback admission is the map correspondence's own: remove
    /// the annotation and the output object is uninitialized at entry
    /// with no loop writing it into the initialized-after ordering -
    /// the discipline rejects the readback exactly as it rejects every
    /// unjustified read.
    #[test]
    fn subscan_readback_without_map_annotation_rejects() {
        let mut f = crate::coreir::subscan_example();
        for ann in f.loop_annotations.values_mut() {
            ann.maps.clear();
        }
        assert!(check_memory(&f).is_err());
    }

    /// The strided scan passes the discipline unchanged: the stride
    /// lives in the affine intercepts, and the fragment carries
    /// constants exactly - the peel's four positions are justified by
    /// the stride-length entry precondition, the readback by the
    /// trailing cursor's stride arithmetic.
    #[test]
    fn subscan4_example_passes_memory_discipline() {
        let f = crate::coreir::subscan4_example();
        check_memory(&f).unwrap();
    }

    /// The copy example passes the write side of the discipline: the
    /// stores are justified by the cursor invariant and the branch
    /// condition exactly as the loads are.
    #[test]
    fn copy8_example_passes_memory_discipline() {
        let f = crate::coreir::copy8_example();
        crate::coreir::type_check(&f).unwrap();
        check_memory(&f).unwrap();
    }

    /// A store into the read-only input object is statically rejected:
    /// permissions are checked, not assumed.
    #[test]
    fn store_to_input_rejected() {
        let mut f = crate::coreir::copy8_example();
        // redirect the store at the input object
        f.blocks[2].insts[1].op = Op::Store8(MemObj("mem0"), 11, 13);
        assert!(check_memory(&f).is_err());
    }

    /// A store past the end of the output extent is statically rejected:
    /// write the store at the output base plus the length - construct it
    /// by exploiting a missing invariant, which is exactly how such a
    /// bug presents in practice.
    #[test]
    fn store_outside_extent_rejected() {
        let mut f = crate::coreir::copy8_example();
        // drop the dst cursor invariant: the store can no longer be
        // bounded and the discipline fails closed
        for facts in f.invariants.values_mut() {
            facts.retain(|fact| match fact {
                InvFact::Eq(x, _) => !matches!(x, AffineExpr::Add(a, _) if matches!(**a, AffineExpr::Value(6) | AffineExpr::Value(10))),
                _ => true,
            });
        }
        assert!(check_memory(&f).is_err());
    }

    /// Overlapping writable and readable declarations of one object are
    /// statically rejected when disjointness is unprovable - the
    /// exclusivity discipline fails closed.
    #[test]
    fn overlapping_write_read_rejected() {
        let mut f = crate::coreir::copy8_example();
        // make the input a region of the output object overlapping the
        // writable extent - same base, so disjointness is impossible
        f.mem[0].obj = MemObj("mem1");
        assert!(check_memory(&f).is_err());
    }

    /// Statically disjoint same-object regions are accepted: a small
    /// straight-line function with constant-size abutting extents -
    /// write region [dst, dst+8), read region [dst+8, dst+16) - passes
    /// the discipline whole: accesses justified, disjointness proven,
    /// nothing assumed.
    #[test]
    fn disjoint_write_read_accepted() {
        let dst = 0u32;
        let eight = 1u32;
        let rbase = 2u32;
        let byte = 3u32;
        let tok = 4u32;
        let zero = 5u32;
        let f = crate::coreir::Function {
            name: "copyone".into(),
            result_ty: crate::coreir::Ty::I32,
            mem: vec![
                crate::coreir::MemDecl {
                    obj: MemObj("mem1"),
                    base: RegionTerm::Param(dst),
                    length: RegionTerm::Const(8),
                    readable: false,
                    writable: true,
                    initialized: false,
                },
                crate::coreir::MemDecl {
                    obj: MemObj("mem1"),
                    base: RegionTerm::Add(
                        Box::new(RegionTerm::Param(dst)),
                        Box::new(RegionTerm::Const(8)),
                    ),
                    length: RegionTerm::Const(8),
                    readable: true,
                    writable: false,
                    initialized: true,
                },
            ],
            invariants: std::collections::HashMap::new(),
            contract: None,
            loop_annotations: std::collections::HashMap::new(),
            blocks: vec![crate::coreir::Block {
                params: vec![(dst, crate::coreir::Ty::I64)],
                insts: vec![
                    Inst {
                        result: eight,
                        op: Op::Const(crate::coreir::Ty::I64, 8),
                    },
                    Inst {
                        result: rbase,
                        op: Op::Add(crate::coreir::Ty::I64, dst, eight),
                    },
                    Inst {
                        result: byte,
                        op: Op::Load8(MemObj("mem1"), rbase),
                    },
                    Inst {
                        result: tok,
                        op: Op::Store8(MemObj("mem1"), dst, byte),
                    },
                    Inst {
                        result: zero,
                        op: Op::Const(crate::coreir::Ty::I32, 0),
                    },
                ],
                term: crate::coreir::Terminator::Ret(zero),
            }],
        };
        crate::coreir::type_check(&f).unwrap();
        check_memory(&f).unwrap();
    }

    /// The store token is not a value: using it is a type error.
    #[test]
    fn store_token_use_rejected() {
        let mut f = crate::coreir::copy8_example();
        // use the store token as the return value
        f.blocks[3].term = crate::coreir::Terminator::Ret(14);
        assert!(crate::coreir::type_check(&f).is_err());
    }

    /// Stores with wrongly-typed operands are type errors: the byte is
    /// i8, the address i64, exactly.
    #[test]
    fn store_width_rejected() {
        let mut f = crate::coreir::copy8_example();
        // store the i32 zero instead of the loaded byte
        f.blocks[2].insts[1].op = Op::Store8(MemObj("mem1"), 10, 3);
        assert!(crate::coreir::type_check(&f).is_err());
    }

    /// The ghost annotations erase completely: two functions differing
    /// only in redundant ghost content - both passing the discipline -
    /// lower to byte-identical machine code.  Principle 2 pinned as a
    /// regression test against any future coupling of lowering to ghost
    /// state.
    #[test]
    fn ghost_annotations_erase_completely() {
        let minimal = crate::coreir_x86::lower(&sum32_example()).unwrap();
        let mut redundant = sum32_example();
        // duplicate the invariant facts - logically redundant content
        // that still passes the discipline
        let extra = redundant.invariants.get(&1u32).cloned().unwrap();
        redundant.invariants.entry(1u32).or_default().extend(extra);
        check_memory(&redundant).unwrap();
        let redundant = crate::coreir_x86::lower(&redundant).unwrap();
        assert_eq!(minimal.bytes, redundant.bytes);
    }
}
