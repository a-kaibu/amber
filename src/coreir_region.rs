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
    constant: i128,
    coeffs: BTreeMap<ValueId, i128>,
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

/// Translate an invariant affine expression into the checker's form.
fn inv_form(expr: &AffineExpr) -> Affine {
    match expr {
        AffineExpr::Value(v) => Affine::atom(*v),
        AffineExpr::Const(k) => Affine::konst(*k as i128),
        AffineExpr::Add(a, b) => inv_form(a).add(&inv_form(b)),
    }
}

/// Collect the inequality hypotheses of one block: invariant hypotheses
/// anchored at the block, plus the exact edge facts.  A conditional
/// branch's condition is a comparison instruction in the predecessor; on
/// the edge where the comparison fails, the compared operand is nonzero -
/// at least one in naturals - and the fact transfers to the target block
/// through the argument the operand rides in on.
pub(crate) fn facts_for(f: &Function, b: usize) -> Vec<Inequality> {
    let mut hypotheses: Vec<Inequality> = Vec::new();
    // invariant hypotheses anchored at this block - ghost arithmetic
    if let Some(invs) = f.invariants.get(&(b as BlockId)) {
        for inv in invs {
            match inv {
                InvFact::Eq(x, y) => {
                    let xa = inv_form(x);
                    let ya = inv_form(y);
                    // an equality is a pair of inequalities in the system
                    hypotheses.push(xa.sub(&ya));
                    hypotheses.push(ya.sub(&xa));
                }
                InvFact::Le(x, y) => {
                    hypotheses.push(inv_form(y).sub(&inv_form(x)));
                }
            }
        }
    }
    // edge facts: scan predecessors for terminators targeting this block
    for pred in &f.blocks {
        let transfer =
            |cond: ValueId, nonzero_edge: bool, args: &[ValueId], out: &mut Vec<Inequality>| {
                if !nonzero_edge {
                    return;
                }
                // resolve the condition value to its defining comparison in
                // the predecessor: an equality test against a zero constant
                // failing means the tested operand is at least one
                let Some(def) = pred.insts.iter().find(|i| i.result == cond) else {
                    return;
                };
                let Op::Eq(_, operand, other) = def.op else {
                    return;
                };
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
                // the tested (non-constant) operand
                let tested = if defines_zero(other) { operand } else { other };
                // transfer through the edge arguments: if the tested value is
                // passed to the target, the fact belongs to the parameter
                if let Some(pos) = args.iter().position(|a| *a == tested) {
                    let pv = f.blocks[b].params[pos].0;
                    // pv >= 1  as  pv - 1 >= 0
                    out.push(Affine::atom(pv).sub(&Affine::konst(1)));
                }
            };
        match &pred.term {
            Terminator::Cbr(cond, tt, targs, ft, fargs) => {
                if *tt as usize == b {
                    // the true edge: the comparison holds - the tested
                    // operand IS zero; nothing affine is gained beyond
                    // what the equality case would give, so only the
                    // nonzero edge produces a fact today
                    let _ = (cond, targs);
                }
                if *ft as usize == b {
                    transfer(*cond, true, fargs, &mut hypotheses);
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
    for (b, block) in f.blocks.iter().enumerate() {
        let hypotheses = facts_for(f, b);
        for inst in &block.insts {
            if let Op::Load8(obj, addr) = &inst.op {
                let decl = f.mem.iter().find(|d| d.obj == *obj).ok_or_else(|| {
                    format!(
                        "load from memory object {} with no declaration in function {}",
                        obj.0, f.name
                    )
                })?;
                if !decl.readable {
                    return Err(format!(
                        "load from non-readable memory object {} in block {b}",
                        obj.0
                    ));
                }
                if !decl.initialized {
                    return Err(format!(
                        "load from uninitialized memory object {} in block {b}",
                        obj.0
                    ));
                }
                let addr_form = forms
                    .get(addr)
                    .cloned()
                    .unwrap_or_else(|| Affine::atom(*addr));
                let base = region_form(&decl.base);
                let length = region_form(&decl.length);
                let end = base.add(&length);
                // lower bound: base <= addr
                if !prove_nonneg(&addr_form.sub(&base), &hypotheses) {
                    return Err(format!(
                        "load address %{addr} in block {b} is not provably at or above \
                         the region base of {} - the memory discipline rejects it \
                         statically",
                        obj.0
                    ));
                }
                // upper bound: addr + 1 <= base + length
                let access_end = addr_form.add(&Affine::konst(1));
                if !prove_nonneg(&end.sub(&access_end), &hypotheses) {
                    return Err(format!(
                        "load address %{addr} in block {b} is not provably inside the \
                         region extent of {} - the memory discipline rejects it \
                         statically",
                        obj.0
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
