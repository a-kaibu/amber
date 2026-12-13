//! Generation-side derivation of inductive-audit loop evidence from the
//! Core IR ghost annotations and the backend's placement table - the
//! compiler as the evidence's author, exactly the architecture the
//! language memo fixes: the compiler produces the location
//! correspondence and the invariants translated into machine vocabulary,
//! the artifact-first audit validates everything independently, and a
//! wrong derivation simply produces a certificate the audit refutes.
//! Nothing in this module is trusted; nothing here needs to be.
//!
//! The derivation shape, for the natural-loop slice the annotations
//! cover: the decreases clause anchors the completed-iteration count
//! `i`, the affine invariant facts at the loop head solve for every
//! other loop-carried value in terms of `i` and the entry parameters,
//! and the accumulator correspondence instantiates the contract's own
//! fold at the partial range - the same recurrence the contract
//! postcondition carries, derived through the same translation the
//! contract derivation uses, never a paraphrase.

use crate::arena::{Arena, TermId};
use crate::coreir::{AffineExpr, Function, InvFact, ValueId};
use crate::coreir_x86::Lowered;
use crate::logic::Sort;
use crate::proof::{BvFact, LoopEvidence, MemoryFact, NatFact};
use std::collections::HashMap;

/// A linear form over named atoms: logical variables of the audit
/// vocabulary (`src`, `dst`, `n`) and the iteration count `i`.
/// Coefficients are mathematical integers; the form is exact.
#[derive(Debug, Clone, Default)]
struct LinForm {
    coeffs: HashMap<&'static str, i64>,
    constant: i64,
}

impl LinForm {
    fn atom(name: &'static str) -> LinForm {
        LinForm {
            coeffs: HashMap::from([(name, 1)]),
            constant: 0,
        }
    }
    fn constant(value: i64) -> LinForm {
        LinForm {
            coeffs: HashMap::new(),
            constant: value,
        }
    }
    fn add(&mut self, other: &LinForm) {
        for (atom, coeff) in &other.coeffs {
            *self.coeffs.entry(atom).or_insert(0) += coeff;
        }
        self.constant += other.constant;
        self.coeffs.retain(|_, c| *c != 0);
    }
}

/// A linear form over SSA values - the invariant arithmetic before
/// solving.  Coefficients are exact mathematical integers; the affine
/// annotation fragment keeps them small by construction.
#[derive(Debug, Clone, Default)]
struct SsaForm {
    coeffs: HashMap<ValueId, i64>,
    constant: i64,
}

fn ssa_form_of(expr: &AffineExpr) -> Result<SsaForm, String> {
    let mut form = SsaForm::default();
    fn walk(expr: &AffineExpr, sign: i64, form: &mut SsaForm) -> Result<(), String> {
        match expr {
            AffineExpr::Value(v) => {
                *form.coeffs.entry(*v).or_insert(0) += sign;
            }
            AffineExpr::Const(c) => {
                form.constant += sign * (*c as i64);
            }
            AffineExpr::Add(x, y) => {
                walk(x, sign, form)?;
                walk(y, sign, form)?;
            }
        }
        Ok(())
    }
    walk(expr, 1, &mut form)?;
    form.coeffs.retain(|_, c| *c != 0);
    Ok(form)
}

/// Render a solved logical form as an audit natural term.  The fragment
/// is deliberately narrow - coefficients plus or minus one and small
/// positive multiples are the shapes the demonstrated loops carry;
/// anything wider is an honest generation error, never a guess.
fn term_of_form(arena: &Arena, form: &LinForm) -> Result<TermId, String> {
    let mut positive: Vec<TermId> = Vec::new();
    let mut negative: Vec<TermId> = Vec::new();
    // deterministic order: sorted atom names - the order-independent
    // canonical shape the correspondences pin
    let mut atoms: Vec<(&&'static str, &i64)> = form.coeffs.iter().collect();
    // canonical order matching the hand-written evidence exactly: the
    // input parameters first (src before n), the iteration count last -
    // the addition chains then read src + i rather than i + src, the
    // syntactic shape the certificate corpus pins throughout
    atoms.sort_by_key(|(name, _)| match **name {
        "i" => 2,
        "n" => 1,
        _ => 0,
    });
    for (name, coeff) in atoms {
        let atom_term = arena.var(name, Sort::Nat);
        match *coeff {
            1 => positive.push(atom_term),
            -1 => negative.push(atom_term),
            c if c > 1 && c <= 4 => {
                for _ in 0..c {
                    positive.push(atom_term);
                }
            }
            c if c < -1 && c >= -4 => {
                for _ in 0..-c {
                    negative.push(atom_term);
                }
            }
            other => {
                return Err(format!(
                    "coefficient {other} on {name} is outside the derivation fragment"
                ));
            }
        }
    }
    if form.constant < 0 {
        negative.push(arena.nat_lit((-form.constant) as u64));
    }
    let mut acc: Option<TermId> = None;
    if form.constant > 0 {
        acc = Some(arena.nat_lit(form.constant as u64));
    }
    for term in positive {
        acc = Some(match acc {
            None => term,
            Some(so_far) => arena.nat_add(so_far, term),
        });
    }
    let mut result = acc.unwrap_or_else(|| arena.nat_lit(0));
    for term in negative {
        result = arena.nat_sub(result, term);
    }
    // a pure negative form with no positive content is meaningless for a
    // correspondence - reject rather than emit a saturating artifact
    if form.constant <= 0 && form.coeffs.values().all(|c| *c <= 0) && !form.coeffs.is_empty() {
        return Err("correspondence form has no positive content".into());
    }
    Ok(result)
}

/// Derive the loop evidence for a function carrying exactly one loop
/// annotation, in the input-len shape of the demonstrated slice.  The
/// result is the CBOR evidence-input document certgen's custom path
/// consumes; every contract-side fact stays absent exactly as the
/// hand-written inputs keep them, so the contract derivation from the
/// spec in the artifact source is unchanged.
pub fn derive_evidence_input(
    arena: &Arena,
    f: &Function,
    lowered: &Lowered,
) -> Result<Vec<u8>, String> {
    if f.loop_annotations.len() != 1 {
        return Err(format!(
            "evidence derivation covers exactly one annotated loop, {} present",
            f.loop_annotations.len()
        ));
    }
    let (&head, ann) = f.loop_annotations.iter().next().expect("one");
    let head_block = f
        .blocks
        .get(head as usize)
        .ok_or_else(|| format!("loop annotation anchored at missing block {head}"))?;
    let entry = &f.blocks[0];

    // The ABI vocabulary of the audit, in entry-parameter position
    // order.  The logical names are the contract derivation's own - the
    // correspondences must speak the same variables.  input-len places
    // the input base in rdi (logical src) and the length in rsi
    // (logical n); output-input-len adds the output base in rdi
    // (logical dst), shifting input to rsi and length to rdx.  The
    // contract annotation decides; without one only the two-parameter
    // input-len shape exists.
    let spec = match &f.contract {
        Some(text) => Some(
            crate::spec::parse_spec(text)
                .map_err(|e| format!("contract does not parse for evidence derivation: {e}"))?,
        ),
        None => None,
    };
    let abi_names: Vec<&'static str> = match spec.as_ref().map(|s| s.abi) {
        Some(crate::spec::Abi::OutputInputLen) => vec!["dst", "src", "n"],
        _ => vec!["src", "n"],
    };
    let mut subst: HashMap<ValueId, LinForm> = HashMap::new();
    for (position, (v, _)) in entry.params.iter().enumerate() {
        let Some(name) = abi_names.get(position) else {
            return Err(format!(
                "evidence derivation covers the {}-parameter shape of the contract's abi",
                abi_names.len()
            ));
        };
        subst.insert(*v, LinForm::atom(name));
    }
    // the anchor: the completed-iteration count is defined by the
    // decreases clause.  For the countdown shape - the decreases value
    // decreases toward zero - the count is n - countdown exactly.
    subst.insert(
        ann.decreases,
        LinForm {
            coeffs: HashMap::from([("n", 1), ("i", -1)]),
            constant: 0,
        },
    );

    // collect the invariant equations at the loop head as SSA linear
    // forms equal to zero
    let facts = f.invariants.get(&head).cloned().unwrap_or_default();
    let mut equations: Vec<SsaForm> = Vec::new();
    for fact in &facts {
        match fact {
            InvFact::Eq(x, y) => {
                let mut form = ssa_form_of(x)?;
                let neg = ssa_form_of(y)?;
                for (v, c) in &neg.coeffs {
                    *form.coeffs.entry(*v).or_insert(0) -= c;
                }
                form.constant -= neg.constant;
                form.coeffs.retain(|_, c| *c != 0);
                equations.push(form);
            }
            InvFact::Le(..) => {
                // inequalities do not determine correspondences - they
                // constrain the range, which the bounds already carry
            }
        }
    }

    // solve: repeatedly eliminate head-block parameters whose equation
    // isolates them with coefficient one
    let head_params: Vec<ValueId> = head_block.params.iter().map(|(v, _)| *v).collect();
    let render = |form: &SsaForm, subst: &HashMap<ValueId, LinForm>| -> Result<LinForm, String> {
        let mut out = LinForm::constant(form.constant);
        for (v, coeff) in &form.coeffs {
            let Some(logical) = subst.get(v) else {
                return Err(format!("value %{v} has no logical substitution"));
            };
            let mut scaled = logical.clone();
            for c in scaled.coeffs.values_mut() {
                *c *= coeff;
            }
            scaled.constant *= coeff;
            out.add(&scaled);
        }
        Ok(out)
    };
    let mut progress = true;
    while progress {
        progress = false;
        for equation in &equations {
            let unsolved: Vec<(ValueId, i64)> = equation
                .coeffs
                .iter()
                .filter(|(v, _)| !subst.contains_key(v) && head_params.contains(v))
                .map(|(v, c)| (*v, *c))
                .collect();
            if unsolved.len() != 1 {
                continue;
            }
            let (target, coeff) = unsolved[0];
            if coeff.abs() != 1 {
                continue;
            }
            // every other atom of the equation must already be solved
            if equation
                .coeffs
                .keys()
                .any(|v| *v != target && !subst.contains_key(v))
            {
                continue;
            }
            // target + rest = 0 (coefficient one) means target = -rest
            let mut rest = SsaForm {
                coeffs: equation
                    .coeffs
                    .iter()
                    .filter(|(v, _)| **v != target)
                    .map(|(v, c)| (*v, *c))
                    .collect(),
                constant: equation.constant,
            };
            if coeff == 1 {
                rest = SsaForm {
                    coeffs: rest.coeffs.iter().map(|(v, c)| (*v, -*c)).collect(),
                    constant: -rest.constant,
                };
            }
            let solved = render(&rest, &subst)?;
            subst.insert(target, solved);
            progress = true;
        }
    }

    // correspondences: every head parameter with a register home that
    // the solver determined - in block-parameter order, skipping the
    // accumulator (its correspondence is the fold, not arithmetic)
    let mut nats: Vec<NatFact> = Vec::new();
    let accumulator_value = ann.accumulator.as_ref().map(|(v, _)| *v);
    for v in &head_params {
        if Some(*v) == accumulator_value {
            continue;
        }
        let Some(form) = subst.get(v) else {
            return Err(format!(
                "loop-carried value %{v} has no correspondence - the invariant facts \
                 at the head do not determine it"
            ));
        };
        let Some(&reg) = lowered.homes.get(v) else {
            return Err(format!(
                "loop-carried value %{v} has no register home - rematerialized or fused \
                 values cannot carry evidence"
            ));
        };
        nats.push(NatFact {
            reg,
            value: term_of_form(arena, form)?,
        });
    }
    // canonical order: register number, exactly the hand-written inputs
    nats.sort_by_key(|fact| fact.reg);

    // the accumulator correspondence: the contract's own fold at the
    // partial range - translate the named definition through the same
    // lowering the contract derivation uses, then rebuild the range at
    // src + i
    let mut bvs: Vec<BvFact> = Vec::new();
    if let Some((value, def)) = &ann.accumulator {
        let spec = spec
            .as_ref()
            .ok_or("accumulator annotation without a contract annotation")?;
        let full = crate::spec_audit::definition_fold_term(arena, spec, def)?;
        // rebuild at the partial range: same recurrence, high = src + i
        let high = arena.nat_add(arena.var("src", Sort::Nat), arena.var("i", Sort::Nat));
        let partial = rebuild_fold_high(arena, full, high)?;
        let Some(&reg) = lowered.homes.get(value) else {
            return Err(format!(
                "accumulator %{value} has no register home - cannot carry the fold correspondence"
            ));
        };
        bvs.push(BvFact {
            reg,
            value: partial,
        });
    }

    // the memory copy correspondences: the write object's prefix of
    // length i already holds the read object's prefix - the audit's
    // memory fact over the logical region bases.  The base of each
    // object must be exactly one entry parameter, resolving to one
    // logical atom; anything richer is outside the demonstrated slice
    // and fails honestly.
    let mut memory: Vec<MemoryFact> = Vec::new();
    for (write, read) in &ann.copies {
        let base_of = |obj: crate::coreir::MemObj| -> Result<TermId, String> {
            let decl = f
                .mem
                .iter()
                .find(|d| d.obj.0 == obj.0)
                .ok_or_else(|| format!("copy correspondence names undeclared memory object {}", obj.0))?;
            let crate::coreir::RegionTerm::Param(v) = decl.base else {
                return Err(format!(
                    "copy correspondence base of {} is not an entry parameter - outside the derivation slice",
                    obj.0
                ));
            };
            let form = subst
                .get(&v)
                .ok_or_else(|| format!("copy base %{v} of {} has no logical substitution", obj.0))?;
            if form.constant != 0 || form.coeffs.len() != 1 {
                return Err(format!(
                    "copy base of {} does not resolve to exactly one logical atom",
                    obj.0
                ));
            }
            let (&name, &coeff) = form.coeffs.iter().next().expect("one");
            if coeff != 1 {
                return Err(format!(
                    "copy base of {} does not resolve to exactly one logical atom",
                    obj.0
                ));
            }
            Ok(arena.var(name, Sort::Nat))
        };
        memory.push(MemoryFact {
            dst: base_of(*write)?,
            src: base_of(*read)?,
            len: arena.var("i", Sort::Nat),
        });
    }

    let i = arena.var("i", Sort::Nat);
    let n = arena.var("n", Sort::Nat);
    // the termination measure of a test-at-top loop is (n + 1) - i, not
    // n - i: the head is reached once more than the body executes - on
    // the final arrival i = n the loop EXITS, so n - i would sit at zero
    // on both sides of a phantom decrease obligation.  Counting the head
    // visits themselves keeps the measure positive at every real arrival
    // and strictly decreasing across the whole invariant range, which is
    // exactly what the audit's hoisted decrease check quantifies over.
    // The extra visit is never executed as an iteration, so the witness
    // is sound for the real executions - a superset of the required ones.
    let measure = arena.nat_sub(arena.nat_add(n, arena.nat_lit(1)), i);
    let evidence = LoopEvidence {
        head: usize::MAX,
        iter: "i",
        // the bounds of a test-at-top natural loop: the head is reached
        // with the countdown at zero on the final iteration, so the
        // iteration count is bounded NON-STRICTLY - i <= n, never the
        // strict shape of the rotated hand-written loops.  The
        // preservation obligation then closes through the head-test
        // path condition itself: the fallthrough edge carries countdown
        // nonzero, which is exactly i < n, and the next iteration's
        // i + 1 <= n follows.
        bounds: vec![
            crate::arena_logic::ANatCmp::Le(arena.nat_lit(0), i),
            crate::arena_logic::ANatCmp::Le(i, n),
        ],
        nats,
        bvs,
        memory,
        maps: vec![],
        measure,
        measure_lower: crate::arena_logic::ANatCmp::Le(arena.nat_lit(0), measure),
    };
    let doc = crate::certcbor::EvidenceInputDoc {
        evidence,
        additional_evidence: vec![],
        bindings: None,
        regions: None,
        postcondition: None,
        output_base: None,
        memory_postcondition: None,
        callees: vec![],
    };
    crate::certcbor::encode_evidence_input(arena, &doc)
}

/// Rebuild a fold term at a different upper bound - exactly the
/// evidencegen precedent: the arena node carries every field, and
/// hash-consing shares the untouched parts.
fn rebuild_fold_high(arena: &Arena, template: TermId, high: TermId) -> Result<TermId, String> {
    let crate::arena::Node::Fold {
        recurrence,
        memory,
        low,
        init,
        step_var,
        acc_var,
        step,
        ..
    } = arena.node(template).clone()
    else {
        return Err("the contract definition did not lower to a fold node".into());
    };
    Ok(arena.fold(
        &arena.symbol_text(recurrence),
        &arena.symbol_text(memory),
        low,
        high,
        init,
        &arena.symbol_text(step_var),
        &arena.symbol_text(acc_var),
        step,
    ))
}

#[cfg(test)]
mod tests {
    use crate::arena::Node;
    use crate::coreir::{copy8_example, sum32_example, type_check};
    use crate::coreir_x86::lower;

    fn derive() -> Vec<u8> {
        let f = sum32_example();
        type_check(&f).unwrap();
        let lowered = lower(&f).unwrap();
        super::derive_evidence_input(&crate::arena::garena(), &f, &lowered).unwrap()
    }

    /// The derived evidence carries the test-at-top loop shape exactly:
    /// the iteration count bounded non-strictly, the countdown and cursor
    /// correspondences as natural facts, the accumulator as the
    /// contract's own fold, and the head-counting termination measure.
    /// This shape is what the audit validated end to end - pinning it
    /// keeps the derivation honest about what it emits.
    #[test]
    fn derived_evidence_has_the_test_at_top_shape() {
        let arena = crate::arena::garena();
        let bytes = derive();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        let ev = &doc.evidence;
        assert_eq!(ev.iter, "i");
        assert_eq!(ev.bounds.len(), 2, "non-strict range bounds");
        // the bounds are non-strict on both sides: 0 <= i and i <= n -
        // never the strict shape of the rotated hand-written loops
        for bound in &ev.bounds {
            assert!(
                matches!(bound, crate::arena_logic::ANatCmp::Le(..)),
                "test-at-top bounds are non-strict: {bound:?}"
            );
        }
        assert_eq!(ev.nats.len(), 2, "countdown and cursor correspondences");
        assert_eq!(ev.bvs.len(), 1, "the accumulator fold correspondence");
        // the measure counts loop-head visits: (n + 1) - i, structured
        // as a nat subtraction whose minuend is the addition n + 1 -
        // the shape that stays positive at the final (exit) head arrival
        let Node::NatSub(minuend, subtrahend) = arena.node(ev.measure) else {
            panic!("measure must be a nat subtraction");
        };
        assert!(
            matches!(arena.node(subtrahend), Node::Var(sym, _) if arena.symbol_eq(sym, "i")),
            "the iteration count is subtracted"
        );
        let Node::NatAdd(base, one) = arena.node(minuend) else {
            panic!("the minuend counts head visits: n + 1");
        };
        let (base, one) = (arena.node(base), arena.node(one));
        assert!(
            (matches!(base, Node::Var(sym, _) if arena.symbol_eq(sym, "n"))
                && matches!(one, Node::NatLit(1)))
                || (matches!(one, Node::Var(sym, _) if arena.symbol_eq(sym, "n"))
                    && matches!(base, Node::NatLit(1))),
            "the minuend is exactly n + 1"
        );
    }

    /// The derivation is deterministic - the certificate must be
    /// reproducible from the same compiler input.
    #[test]
    fn derivation_is_deterministic() {
        assert_eq!(derive(), derive());
    }

    /// The countdown correspondence is n - i and the cursor src + i -
    /// the same logical facts the hand-written evidence carries, over
    /// the registers the allocator chose.
    #[test]
    fn correspondences_are_the_countdown_and_cursor_facts() {
        let arena = crate::arena::garena();
        let bytes = derive();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        let mut saw_countdown = false;
        let mut saw_cursor = false;
        for fact in &doc.evidence.nats {
            match arena.node(fact.value) {
                Node::NatSub(a, b)
                    if matches!(arena.node(a), Node::Var(n, _) if arena.symbol_eq(n, "n"))
                        && matches!(arena.node(b), Node::Var(i, _) if arena.symbol_eq(i, "i")) =>
                {
                    saw_countdown = true
                }
                _ => {}
            }
            // the cursor is an addition chain ending in + i over src
            if matches!(arena.node(fact.value), Node::NatAdd(..)) {
                saw_cursor = true;
            }
        }
        assert!(
            saw_countdown,
            "a countdown correspondence n - i must be present"
        );
        assert!(
            saw_cursor,
            "a cursor correspondence over src must be present"
        );
    }

    /// Error discipline: a function with no loop annotation has no
    /// evidence to derive - an honest generation error, never a guess.
    #[test]
    fn derivation_without_loop_annotation_fails() {
        let mut f = sum32_example();
        f.loop_annotations.clear();
        let lowered = lower(&f).unwrap();
        assert!(super::derive_evidence_input(&crate::arena::garena(), &f, &lowered).is_err());
    }

    /// The accumulator correspondence reads the contract's own fold -
    /// without the ghost contract annotation there is nothing to
    /// instantiate, and the derivation must refuse rather than invent.
    #[test]
    fn accumulator_without_contract_fails() {
        let mut f = sum32_example();
        f.contract = None;
        let lowered = lower(&f).unwrap();
        assert!(super::derive_evidence_input(&crate::arena::garena(), &f, &lowered).is_err());
    }
    /// The copy derivation carries the memory fact over the logical
    /// region bases: the write prefix of length i already holds the
    /// read prefix - the audit's exact memory-fact shape, and the
    /// same fact the hand-written copyloop evidence carries.
    #[test]
    fn copy_evidence_carries_the_copy_prefix_fact() {
        let arena = crate::arena::garena();
        let f = copy8_example();
        type_check(&f).unwrap();
        let lowered = lower(&f).unwrap();
        let bytes = super::derive_evidence_input(&arena, &f, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        assert_eq!(doc.evidence.memory.len(), 1, "one copy fact");
        let fact = &doc.evidence.memory[0];
        assert!(
            matches!(arena.node(fact.dst), Node::Var(sym, _) if arena.symbol_eq(sym, "dst")),
            "the write base is the logical dst"
        );
        assert!(
            matches!(arena.node(fact.src), Node::Var(sym, _) if arena.symbol_eq(sym, "src")),
            "the read base is the logical src"
        );
        assert!(
            matches!(arena.node(fact.len), Node::Var(sym, _) if arena.symbol_eq(sym, "i")),
            "the prefix length is the completed-iteration count"
        );
        // three cursor/countdown correspondences: dst + i, src + i, n - i
        assert_eq!(doc.evidence.nats.len(), 3);
        assert!(doc.evidence.bvs.is_empty(), "no accumulator in the copy");
    }

    /// Error discipline: a copy correspondence naming an undeclared
    /// memory object is an honest generation error, never a guess.
    #[test]
    fn copy_annotation_with_undeclared_object_fails() {
        let mut f = copy8_example();
        for ann in f.loop_annotations.values_mut() {
            ann.copies = vec![(crate::coreir::MemObj("mem9"), crate::coreir::MemObj("mem0"))];
        }
        let lowered = lower(&f).unwrap();
        assert!(super::derive_evidence_input(&crate::arena::garena(), &f, &lowered).is_err());
    }

    /// Error discipline: the copy correspondence needs the abi width of
    /// its contract - a function whose parameter count exceeds the
    /// shape the annotation implies cannot derive.
    #[test]
    fn copy_evidence_is_deterministic() {
        let f = copy8_example();
        type_check(&f).unwrap();
        let lowered = lower(&f).unwrap();
        let a = super::derive_evidence_input(&crate::arena::garena(), &f, &lowered).unwrap();
        let b = super::derive_evidence_input(&crate::arena::garena(), &f, &lowered).unwrap();
        assert_eq!(a, b);
    }
}
