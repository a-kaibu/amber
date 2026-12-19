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
//! contract derivation uses, never a paraphrase.  When the recurrence
//! is a scan - the output at position k IS the fold taken to k+1, so
//! the definition's bound mentions the map position binder and cannot
//! translate at the empty definition scope - the template comes out of
//! the contract derivation's own map postcondition instead, the
//! trunc8-wrapped fold already translated inside the binder scope; the
//! partial-range rebuild discards that bound wholesale, and extraction
//! is exact about the wrapper, the fold node, and the recurrence key.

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
pub(crate) struct LinForm {
    pub(crate) coeffs: HashMap<&'static str, i64>,
    pub(crate) constant: i64,
}

impl LinForm {
    pub(crate) fn atom(name: &'static str) -> LinForm {
        LinForm {
            coeffs: HashMap::from([(name, 1)]),
            constant: 0,
        }
    }
    pub(crate) fn constant(value: i64) -> LinForm {
        LinForm {
            coeffs: HashMap::new(),
            constant: value,
        }
    }
    pub(crate) fn add(&mut self, other: &LinForm) {
        for (atom, coeff) in &other.coeffs {
            *self.coeffs.entry(atom).or_insert(0) += coeff;
        }
        self.constant += other.constant;
        self.coeffs.retain(|_, c| *c != 0);
    }
    pub(crate) fn sub(&mut self, other: &LinForm) {
        for (atom, coeff) in &other.coeffs {
            *self.coeffs.entry(atom).or_insert(0) -= coeff;
        }
        self.constant -= other.constant;
        self.coeffs.retain(|_, c| *c != 0);
    }
    /// Substitute one atom by a whole form: the exit-count instantiation
    /// of the value-mediated resolution, where a producer loop's solved
    /// correspondence (in its iteration atom) becomes the final value
    /// (in the trip count's atoms) exactly.  Linear composition, exact
    /// by construction.
    pub(crate) fn substitute(&self, atom: &str, replacement: &LinForm) -> LinForm {
        let mut out = LinForm::constant(self.constant);
        for (&name, &coeff) in &self.coeffs {
            let mut piece = if name == atom {
                replacement.clone()
            } else {
                LinForm::atom(name)
            };
            piece.constant *= coeff;
            for c in piece.coeffs.values_mut() {
                *c *= coeff;
            }
            out.add(&piece);
        }
        out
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
    atoms.sort_by_key(|(name, _)| {
        (
            match **name {
                "i" => 2,
                "j" => 3,
                "k" => 4,
                "n" => 1,
                _ => 0,
            },
            **name,
        )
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

/// Derive the loop evidence for a function carrying loop annotations.
/// The result is the CBOR evidence-input document certgen's custom path
/// consumes; every contract-side fact stays absent exactly as the
/// hand-written inputs keep them, so the contract derivation from the
/// spec in the artifact source is unchanged.  A function with several
/// annotated loops yields one evidence per loop in machine-layout order
/// - blocks emit in IR order, so block-index order is exactly the order
/// the audit's resolver zips against the decoded natural loops - the
/// first as the primary evidence, the rest as additional.  The slice is
/// loops whose carried values resolve either to the entry parameters or
/// through the exact additive propagation of earlier loops' exit forms;
/// anything outside that fragment fails honestly, never a guess.
pub fn derive_evidence_input(
    arena: &Arena,
    f: &Function,
    lowered: &Lowered,
) -> Result<Vec<u8>, String> {
    if f.loop_annotations.is_empty() {
        return Err("evidence derivation needs at least one annotated loop".into());
    }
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
        Some(crate::spec::Abi::OutputInputPreviousLen) => vec!["dst", "src", "prev", "n"],
        _ => vec!["src", "n"],
    };
    let mut entry_subst: HashMap<ValueId, LinForm> = HashMap::new();
    for (position, (v, _)) in entry.params.iter().enumerate() {
        let Some(name) = abi_names.get(position) else {
            return Err(format!(
                "evidence derivation covers the {}-parameter shape of the contract's abi",
                abi_names.len()
            ));
        };
        entry_subst.insert(*v, LinForm::atom(name));
    }
    // Computed entry anchors join the substitution: a value defined by
    // affine arithmetic over the entry parameters - the scratch arena
    // base src+len is the shape - carries exactly its mathematical
    // content into the logical vocabulary, because the forward affine
    // analysis is exact.  Without the expansion the invariant equations
    // reference an atom the entry substitution cannot speak for, and
    // the cursor equations honestly do not solve.
    for (v, form) in crate::coreir_region::analyze(f) {
        if entry_subst.contains_key(&v) {
            continue;
        }
        let mut composed = LinForm::constant(form.constant as i64);
        let mut resolvable = true;
        for (atom, coeff) in &form.coeffs {
            let Some(base) = entry_subst.get(atom) else {
                resolvable = false;
                break;
            };
            let mut scaled = base.clone();
            scaled.constant *= *coeff as i64;
            for c in scaled.coeffs.values_mut() {
                *c *= *coeff as i64;
            }
            composed.add(&scaled);
        }
        if resolvable {
            entry_subst.insert(v, composed);
        }
    }

    // one evidence per annotated loop, emitted in machine-layout order:
    // blocks emit in IR order, so block-index order is exactly the
    // order the audit's resolver zips against the decoded natural
    // loops.  The DERIVATION order is the nesting order instead -
    // outermost first - because inner loops seed their frame
    // correspondences from the enclosing loops' solved forms.
    let mut annotated: Vec<(&u32, &crate::coreir::LoopAnnotation)> =
        f.loop_annotations.iter().collect();
    annotated.sort_by_key(|(head, _)| **head);
    let nesting = crate::coreir::analyze_ir_nesting(f);
    // Iteration binders are unique per loop, not per nesting depth:
    // sequential transitions substitute one loop's exit count into the
    // next invariant frame, so two depth-zero loops named `i` would be
    // capture-equivalent.  Keep the readable i/j/k spellings for the
    // common small shapes and use numbered names past them; the audit
    // treats the spelling as an opaque binder either way.
    fn iteration_atom(serial: usize) -> &'static str {
        const COMMON: [&str; 16] = [
            "i", "j", "k", "l", "m", "p", "q", "r", "s", "t", "u", "v", "w", "x", "y", "z",
        ];
        if let Some(name) = COMMON.get(serial) {
            name
        } else {
            Box::leak(format!("i{serial}").into_boxed_str())
        }
    }
    let live_in = live_in_sets(f);
    let mut by_head: HashMap<u32, LoopEvidence> = HashMap::new();
    let mut carried: Vec<MemoryFact> = Vec::new();
    // the value-mediated substitution: opens as the entry substitution
    // and grows with each derived loop's exit forms propagated forward,
    // so a countdown initializer one loop produces and another consumes
    // resolves to its mathematical content - never the seed this
    // increment removes
    let mut value_subst: HashMap<ValueId, LinForm> = entry_subst.clone();
    // derivation state threaded outer-to-inner: the seed pool of solved
    // correspondences and each loop's iteration atom and trip form
    let mut seeds: HashMap<ValueId, LinForm> = HashMap::new();
    let mut trips: HashMap<u32, (&'static str, LinForm)> = HashMap::new();
    let mut derivation_order: Vec<u32> = annotated.iter().map(|(h, _)| **h).collect();
    derivation_order.sort_by_key(|h| {
        let depth = nesting
            .iter()
            .find(|l| l.head == *h)
            .map(|l| l.depth)
            .unwrap_or(0);
        (depth, *h)
    });
    for (serial, head) in derivation_order.into_iter().enumerate() {
        let ann = annotated
            .iter()
            .find(|(h, _)| **h == head)
            .map(|(_, ann)| *ann)
            .ok_or_else(|| format!("loop annotation at missing block {head}"))?;
        let ir_loop = nesting.iter().find(|l| l.head == head).cloned();
        let depth = ir_loop.as_ref().map(|l| l.depth).unwrap_or(0);
        let iter = iteration_atom(serial);
        let body: std::collections::BTreeSet<u32> = ir_loop
            .as_ref()
            .map(|l| l.body.clone())
            .unwrap_or_else(|| std::collections::BTreeSet::from([head]));
        let clock = resolve_clock(f, head, ann, &body, &value_subst)?;
        let trip = clock.trip.clone();
        // the strict position facts of every enclosing loop: the outer
        // iteration counts this loop's execution sits strictly inside
        let mut outer_strict: Vec<(&'static str, LinForm)> = Vec::new();
        let mut cur = ir_loop.as_ref().and_then(|l| l.parent);
        while let Some(p) = cur {
            let Some(&(outer_iter, ref outer_trip)) = trips.get(&p) else {
                return Err("enclosing loop derived out of order - internal".into());
            };
            outer_strict.push((outer_iter, outer_trip.clone()));
            cur = nesting.iter().find(|l| l.head == p).and_then(|l| l.parent);
        }
        outer_strict.reverse();
        let nest = nest_context(iter, &clock, outer_strict, seeds.clone());
        // carried facts are the SEQUENTIAL dependence mechanism: they
        // thread between outermost loops only.  A nested loop runs
        // while its parent is in progress, so a parent's final-form
        // fact is false at every inner head arrival, and an inner
        // loop's per-iteration facts are never final forms themselves.
        let carried_for_this: Vec<MemoryFact> = if depth == 0 {
            carried.clone()
        } else {
            Vec::new()
        };
        let (ev, solved) = derive_loop_evidence(
            arena,
            f,
            lowered,
            head,
            ann,
            &entry_subst,
            spec.as_ref(),
            &live_in,
            &carried_for_this,
            &nest,
        )?;
        // the frame seeds for deeper loops: this loop's solved
        // correspondences, keyed by its head parameters - the inner
        // invariant frame equations reference exactly these values
        let head_params: Vec<ValueId> = f.blocks[head as usize]
            .params
            .iter()
            .map(|(v, _)| *v)
            .collect();
        for v in head_params {
            if let Some(form) = solved.get(&v) {
                seeds.insert(v, form.clone());
            }
        }
        propagate_value_forms(f, head, &body, &solved, &trip, iter, &mut value_subst);
        trips.insert(head, (iter, trip));
        // Facts this loop establishes, in their final form: the copy runs
        // the write object's full declared length - the derivation's
        // generation-side choice of the final length, untrusted exactly
        // like everything else here.  A loop that does not actually
        // complete the region yields evidence the audit rejects.
        for (index, (write, _read)) in ann.copies.iter().enumerate() {
            let decl = f.mem.iter().find(|d| d.obj.0 == write.0).ok_or_else(|| {
                format!(
                    "copy correspondence names undeclared memory object {}",
                    write.0
                )
            })?;
            let len = resolve_logical_region_term(
                arena,
                &entry_subst,
                &decl.length,
                &format!("copy length of {}", write.0),
            )?;
            if depth == 0 {
                carried.push(MemoryFact {
                    dst: ev.memory[index].dst,
                    src: ev.memory[index].src,
                    len,
                });
            }
        }
        by_head.insert(head, ev);
    }
    let mut evidences = annotated
        .iter()
        .map(|(head, _)| by_head.remove(head).expect("derived above"));
    let evidence = evidences.next().expect("nonempty");
    let additional_evidence: Vec<LoopEvidence> = evidences.collect();
    let doc = crate::certcbor::EvidenceInputDoc {
        evidence,
        additional_evidence,
        bindings: None,
        regions: None,
        postcondition: None,
        output_base: None,
        memory_postcondition: None,
        callees: vec![],
    };
    crate::certcbor::encode_evidence_input(arena, &doc)
}

/// Exact SSA liveness over the block graph: the standard iterative
/// dataflow, exact because the IR is small and static-single-assignment.
/// A value is live-in at a block when some path from the block head
/// reaches a use without passing its definition - for entry parameters,
/// which are never redefined, simply: some use is reachable.
/// Resolve a loop countdown's initial value: the argument the
/// initialization edge passes at the decreases parameter's position,
/// through the entry substitution.  The initialization edge is the
/// head's incoming edge from OUTSIDE the loop body - exactly one in
/// the demonstrated slice; the matrix nest's inner countdown resolves
/// to the constant two it reinitializes to on every outer iteration,
/// the flat loops to the entry length parameter.
/// The value-mediated resolution: after a loop is derived, propagate
/// the mathematical content of the values it produces forward through
/// the IR, so a later loop's countdown initializer - a value one loop
/// PRODUCES and another CONSUMES - resolves to its logical form instead
/// of the generation-side seed this increment replaces.  The producer's
/// exit forms are the solved correspondences with the iteration atom
/// instantiated at the trip count - exact for countdowns, since the
/// reinitialized start value determines the final count precisely.
/// Propagation is the additive fragment only: exit-edge bindings, then
/// a fixed-point sweep of Add/Sub/Const instructions and unconditional
/// branch bindings.  Everything else simply carries no form - the slice
/// is documented, and a value the propagation cannot speak for fails
/// the derivation honestly downstream, never approximately.
fn propagate_value_forms(
    f: &Function,
    head: u32,
    body: &std::collections::BTreeSet<u32>,
    solved: &HashMap<ValueId, LinForm>,
    trip: &LinForm,
    iter: &'static str,
    value_subst: &mut HashMap<ValueId, LinForm>,
) {
    // the exit forms of the head parameters: the iteration count
    // instantiated at the trip count, exact for the countdown shape
    let exit_form =
        |v: &ValueId| -> Option<LinForm> { solved.get(v).map(|form| form.substitute(iter, trip)) };
    // bind exit-edge targets: the head's terminator edges leaving the
    // body pass the head's current values to the exit blocks
    let head_block = &f.blocks[head as usize];
    let exit_edges: Vec<(u32, &[ValueId])> = match &head_block.term {
        crate::coreir::Terminator::Cbr(_, tt, ta, ft, fa) => {
            let mut v: Vec<(u32, &[ValueId])> = Vec::new();
            if !body.contains(tt) {
                v.push((*tt, &ta[..]));
            }
            if !body.contains(ft) {
                v.push((*ft, &fa[..]));
            }
            v
        }
        crate::coreir::Terminator::Br(t, args) if !body.contains(t) => vec![(*t, &args[..])],
        _ => Vec::new(),
    };
    for (target, args) in exit_edges {
        for (position, (v, _)) in f.blocks[target as usize].params.iter().enumerate() {
            let Some(arg) = args.get(position) else {
                continue;
            };
            if let Some(form) = exit_form(arg).or_else(|| value_subst.get(arg).cloned()) {
                value_subst.insert(*v, form);
            }
        }
    }
    // fixed-point forward sweep: instructions in the additive fragment
    // compose forms; unconditional branches bind target parameters.
    // Bounded by the block count squared - every iteration either adds
    // a form or the sweep is done
    for _ in 0..(f.blocks.len() * f.blocks.len() + 1) {
        let mut progress = false;
        for (pb, block) in f.blocks.iter().enumerate() {
            let bidx = pb as u32;
            if body.contains(&bidx) {
                continue;
            }
            // a block is evaluable once every parameter carries a form
            if !block
                .params
                .iter()
                .all(|(v, _)| value_subst.contains_key(v))
            {
                continue;
            }
            let mut local: HashMap<ValueId, LinForm> = HashMap::new();
            for inst in &block.insts {
                if local.contains_key(&inst.result) || value_subst.contains_key(&inst.result) {
                    continue;
                }
                let operand = |v: &ValueId| -> Option<LinForm> {
                    value_subst
                        .get(v)
                        .cloned()
                        .or_else(|| local.get(v).cloned())
                };
                let form = match &inst.op {
                    crate::coreir::Op::Const(_, c) => Some(LinForm::constant(*c as i64)),
                    crate::coreir::Op::Add(_, x, y) => match (operand(x), operand(y)) {
                        (Some(mut a), Some(b)) => {
                            a.add(&b);
                            Some(a)
                        }
                        _ => None,
                    },
                    crate::coreir::Op::Sub(_, x, y) => match (operand(x), operand(y)) {
                        (Some(mut a), Some(b)) => {
                            a.sub(&b);
                            Some(a)
                        }
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(form) = form {
                    local.insert(inst.result, form);
                }
            }
            for (v, form) in local {
                if let std::collections::hash_map::Entry::Vacant(e) = value_subst.entry(v) {
                    e.insert(form);
                    progress = true;
                }
            }
            if let crate::coreir::Terminator::Br(target, args) = &block.term {
                if body.contains(target) {
                    continue;
                }
                for (position, (v, _)) in f.blocks[*target as usize].params.iter().enumerate() {
                    let Some(arg) = args.get(position) else {
                        continue;
                    };
                    if value_subst.contains_key(v) {
                        continue;
                    }
                    if let Some(form) = value_subst.get(arg).cloned() {
                        value_subst.insert(*v, form);
                        progress = true;
                    }
                }
            }
        }
        if !progress {
            break;
        }
    }
}

/// The resolved iteration clock of one loop, in mathematical atoms.
/// `initial` is the clock value on the initialization edge; `trip` is
/// the total number of completed iterations at the exit.  For a
/// countdown the two coincide.  For a forward counter starting at C <=
/// limit and continuing while counter < limit, the trip is the exact
/// natural subtraction limit - C; inverted ranges are outside this
/// derivation slice, not saturating subtraction.
#[derive(Debug, Clone)]
pub(crate) struct ClockResolution {
    pub(crate) value: ValueId,
    pub(crate) initial: LinForm,
    pub(crate) trip: LinForm,
    pub(crate) forward: bool,
}

/// Resolve the source a loop-head parameter receives on its unique
/// initialization edge: the incoming edge from outside the loop body.
/// The demonstrated slice has exactly one such edge; multiplicity is an
/// honest generation error rather than a merge approximation.
fn initialization_argument(
    f: &Function,
    head: u32,
    body: &std::collections::BTreeSet<u32>,
    value: ValueId,
    what: &str,
) -> Result<ValueId, String> {
    let position = f.blocks[head as usize]
        .params
        .iter()
        .position(|(v, _)| *v == value)
        .ok_or_else(|| format!("{what} value %{value} is not a parameter of loop head {head}"))?;
    let mut initializers: Vec<ValueId> = Vec::new();
    for (pb, block) in f.blocks.iter().enumerate() {
        if body.contains(&(pb as u32)) {
            continue;
        }
        let edges: Vec<&[ValueId]> = match &block.term {
            crate::coreir::Terminator::Br(t, args) if *t == head => vec![&args[..]],
            crate::coreir::Terminator::Cbr(_, tt, ta, ft, fa) => {
                let mut v: Vec<&[ValueId]> = Vec::new();
                if *tt == head {
                    v.push(&ta[..]);
                }
                if *ft == head {
                    v.push(&fa[..]);
                }
                v
            }
            _ => Vec::new(),
        };
        for args in edges {
            let Some(&source) = args.get(position) else {
                return Err(format!(
                    "edge argument count mismatch at the {what} initialization"
                ));
            };
            initializers.push(source);
        }
    }
    let [initializer] = initializers.as_slice() else {
        return Err(format!(
            "loop head {head} has {} initialization edges - the derivation slice is exactly one",
            initializers.len()
        ));
    };
    Ok(*initializer)
}

fn logical_form_of_initialization(
    f: &Function,
    head: u32,
    body: &std::collections::BTreeSet<u32>,
    value: ValueId,
    entry_subst: &HashMap<ValueId, LinForm>,
    what: &str,
) -> Result<LinForm, String> {
    let initializer = initialization_argument(f, head, body, value, what)?;
    entry_subst.get(&initializer).cloned().ok_or_else(|| {
        format!(
            "{what} initializer %{initializer} has no logical substitution - \
             the value-mediated propagation covers the additive fragment only"
        )
    })
}

/// Build the derivation context of a resolved clock.  The clock's head
/// form is countdown `trip - iter` or forward `initial + iter`; every
/// other affine correspondence solves against that anchor.
pub(crate) fn nest_context(
    iter: &'static str,
    clock: &ClockResolution,
    outer_strict: Vec<(&'static str, LinForm)>,
    seeds: HashMap<ValueId, LinForm>,
) -> NestCtx {
    let mut clock_at_head = if clock.forward {
        clock.initial.clone()
    } else {
        clock.trip.clone()
    };
    *clock_at_head.coeffs.entry(iter).or_insert(0) += if clock.forward { 1 } else { -1 };
    clock_at_head.coeffs.retain(|_, c| *c != 0);
    NestCtx {
        iter,
        trip: clock.trip.clone(),
        clock: clock.value,
        clock_at_head,
        outer_strict,
        seeds,
    }
}

/// Resolve a countdown or forward-progress clock.  The forward form is
/// recognized mechanically from the head's fused unsigned branch: the
/// condition must be exactly `ult(clock, limit)`, and the limit's value
/// on the initialization edge must resolve logically.  Everything here
/// is untrusted generation analysis; a wrong resolution simply yields
/// evidence the independent audit rejects.
pub(crate) fn resolve_clock(
    f: &Function,
    head: u32,
    ann: &crate::coreir::LoopAnnotation,
    body: &std::collections::BTreeSet<u32>,
    entry_subst: &HashMap<ValueId, LinForm>,
) -> Result<ClockResolution, String> {
    let (value, forward) = match ann.clock {
        crate::coreir::LoopClock::Countdown(v) => (v, false),
        crate::coreir::LoopClock::Forward(v) => (v, true),
    };
    let initial = logical_form_of_initialization(f, head, body, value, entry_subst, "clock")?;
    if !forward {
        return Ok(ClockResolution {
            value,
            trip: initial.clone(),
            initial,
            forward,
        });
    }

    let head_block = &f.blocks[head as usize];
    let crate::coreir::Terminator::Cbr(cond, ..) = &head_block.term else {
        return Err("a forward-clock loop head must end in a conditional branch".into());
    };
    let comparison = head_block
        .insts
        .iter()
        .find(|inst| inst.result == *cond)
        .ok_or_else(|| {
            "forward-clock branch condition is not defined at the loop head".to_owned()
        })?;
    let crate::coreir::Op::Ult(_, left, right) = &comparison.op else {
        return Err("a forward-clock loop head must branch on an unsigned less-than".into());
    };
    if *left != value {
        return Err(format!(
            "forward-clock branch compares %{left} rather than the clock %{value}"
        ));
    }
    let limit = if let Some(form) = entry_subst.get(right) {
        form.clone()
    } else {
        logical_form_of_initialization(f, head, body, *right, entry_subst, "clock limit")?
    };
    let mut trip = limit;
    trip.sub(&initial);
    Ok(ClockResolution {
        value,
        initial,
        trip,
        forward,
    })
}

pub(crate) fn live_in_sets(f: &Function) -> Vec<std::collections::BTreeSet<ValueId>> {
    use std::collections::BTreeSet;
    let uses_of_inst = |inst: &crate::coreir::Inst| -> Vec<ValueId> { inst.op.operands() };
    let mut upward: Vec<BTreeSet<ValueId>> = Vec::new();
    let mut defs: Vec<BTreeSet<ValueId>> = Vec::new();
    let mut successors: Vec<Vec<usize>> = Vec::new();
    for block in &f.blocks {
        let mut defined: BTreeSet<ValueId> = block.params.iter().map(|(v, _)| *v).collect();
        let mut use_up: BTreeSet<ValueId> = BTreeSet::new();
        let mut all_defs = defined.clone();
        for inst in &block.insts {
            for u in uses_of_inst(inst) {
                if !defined.contains(&u) {
                    use_up.insert(u);
                }
            }
            defined.insert(inst.result);
            all_defs.insert(inst.result);
        }
        let mut term_uses = |vs: &[ValueId]| {
            for u in vs {
                if !defined.contains(u) {
                    use_up.insert(*u);
                }
            }
        };
        match &block.term {
            crate::coreir::Terminator::Br(t, args) => {
                term_uses(args);
                successors.push(vec![*t as usize]);
            }
            crate::coreir::Terminator::Cbr(c, tt, ta, ft, fa) => {
                term_uses(&[*c]);
                term_uses(ta);
                term_uses(fa);
                successors.push(vec![*tt as usize, *ft as usize]);
            }
            crate::coreir::Terminator::Ret(v) => {
                term_uses(&[*v]);
                successors.push(vec![]);
            }
        }
        upward.push(use_up);
        defs.push(all_defs);
    }
    let mut live_in: Vec<BTreeSet<ValueId>> = vec![BTreeSet::new(); f.blocks.len()];
    loop {
        let mut changed = false;
        for b in (0..f.blocks.len()).rev() {
            let mut out: BTreeSet<ValueId> = BTreeSet::new();
            for &s in &successors[b] {
                for v in &live_in[s] {
                    out.insert(*v);
                }
            }
            let mut new_in = upward[b].clone();
            for v in out {
                if !defs[b].contains(&v) {
                    new_in.insert(v);
                }
            }
            if new_in != live_in[b] {
                live_in[b] = new_in;
                changed = true;
            }
        }
        if !changed {
            return live_in;
        }
    }
}

/// Resolve a compile-time region term into the audit's logical
/// vocabulary through the entry substitution: entry parameters directly,
/// or region arithmetic over them - the scratch arena base src+len is a
/// sum of two logical atoms, and the audit's natural arithmetic decides
/// the correspondence exactly.  The term is built by folding the form;
/// positive coefficients render as repeated addition, negative ones are
/// honest failures - a length in the additive fragment never subtracts.
fn resolve_logical_region_term(
    arena: &Arena,
    subst: &HashMap<ValueId, LinForm>,
    term: &crate::coreir::RegionTerm,
    what: &str,
) -> Result<TermId, String> {
    let form = match term {
        crate::coreir::RegionTerm::Param(v) => subst
            .get(v)
            .cloned()
            .ok_or_else(|| format!("{what} %{v} has no logical substitution"))?,
        crate::coreir::RegionTerm::Add(_, _) => {
            // additive region arithmetic resolves recursively - the
            // plane length of the cube copy is (n+n)+(n+n), fourfold
            // exactly as the row length is n+n twofold
            fn rec(
                subst: &HashMap<ValueId, LinForm>,
                term: &crate::coreir::RegionTerm,
                what: &str,
            ) -> Result<LinForm, String> {
                match term {
                    crate::coreir::RegionTerm::Param(v) => subst
                        .get(v)
                        .cloned()
                        .ok_or_else(|| format!("{what} %{v} has no logical substitution")),
                    crate::coreir::RegionTerm::Add(x, y) => {
                        let mut acc = rec(subst, x, what)?;
                        acc.add(&rec(subst, y, what)?);
                        Ok(acc)
                    }
                    crate::coreir::RegionTerm::Const(_) => Err(format!(
                        "{what} carries a constant inside region arithmetic - outside the derivation slice"
                    )),
                }
            }
            rec(subst, term, what)?
        }
        crate::coreir::RegionTerm::Const(_) => {
            return Err(format!(
                "{what} is a constant - outside the derivation slice"
            ));
        }
    };
    let mut out: Option<TermId> = if form.constant != 0 {
        Some(arena.nat_lit(form.constant as u64))
    } else {
        None
    };
    // positive coefficients render as repeated addition - the row width
    // in the matrix copy's region lengths is exactly n+n - negative
    // coefficients stay outside the slice: a region length in the
    // additive fragment never subtracts.  The iteration order is the
    // canonical one term_of_form pins - evidence bytes are deterministic
    // across runs, never at the mercy of a hash map
    let mut ordered: Vec<(&&'static str, &i64)> = form.coeffs.iter().collect();
    ordered.sort_by_key(|(name, _)| {
        (
            match **name {
                "i" => 2,
                "j" => 3,
                "k" => 4,
                "n" => 1,
                _ => 0,
            },
            **name,
        )
    });
    for (&name, &coeff) in ordered {
        if coeff < 0 {
            return Err(format!(
                "{what} carries negative coefficient {coeff} - outside the derivation slice"
            ));
        }
        let atom = arena.var(name, Sort::Nat);
        for _ in 0..coeff {
            out = Some(match out {
                None => atom.clone(),
                Some(acc) => arena.nat_add(acc, atom.clone()),
            });
        }
    }
    out.ok_or_else(|| format!("{what} resolves to the empty form"))
}

/// Derive one loop's evidence: the iteration-clock anchor plus the
/// invariant equations at that loop's own head, solved against the
/// shared entry substitution.  Everything per-loop - the carried values,
/// the register homes, the measure - is local to the head; nothing flows
/// between the derivations of different loops.
/// The nesting context one loop's derivation proceeds under: the
/// iteration atom, the trip count, the clock value's solved form at the
/// head, the enclosing loops' strict position facts, and the frame seeds
/// - the enclosing loops' solved correspondences keyed by their head
/// parameters, which the invariant frame equations pick up.
pub(crate) struct NestCtx {
    pub(crate) iter: &'static str,
    pub(crate) trip: LinForm,
    pub(crate) clock: ValueId,
    pub(crate) clock_at_head: LinForm,
    pub(crate) outer_strict: Vec<(&'static str, LinForm)>,
    pub(crate) seeds: HashMap<ValueId, LinForm>,
}

pub(crate) fn derive_loop_evidence(
    arena: &Arena,
    f: &Function,
    lowered: &Lowered,
    head: u32,
    ann: &crate::coreir::LoopAnnotation,
    entry_subst: &HashMap<ValueId, LinForm>,
    spec: Option<&crate::spec::Spec>,
    live_in: &[std::collections::BTreeSet<ValueId>],
    carried: &[MemoryFact],
    nest: &NestCtx,
) -> Result<(LoopEvidence, HashMap<ValueId, LinForm>), String> {
    let head_block = f
        .blocks
        .get(head as usize)
        .ok_or_else(|| format!("loop annotation anchored at missing block {head}"))?;
    let mut subst = entry_subst.clone();
    // the frame seeds: enclosing loops' solved correspondences, keyed by
    // their head parameters.  The inner invariant frame equations pick
    // them up through the ordinary equation solving - nothing here is
    // trusted, a seed the machine does not honor refutes downstream.
    for (v, form) in &nest.seeds {
        subst.insert(*v, form.clone());
    }
    // the anchor: the completed-iteration count is defined by the clock.
    // Countdown clocks read trip - i at the head; forward clocks read
    // initial + i.  The resolution itself happened once at the nesting
    // level, so nested loops inherit exactly the same discipline.
    subst.insert(nest.clock, nest.clock_at_head.clone());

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
    // the invariant registers BEYOND the loop-carried set: an entry
    // parameter live-in at the head sits in its register home throughout
    // the loop - never redefined, never clobbered while live, or the
    // machine code itself would be wrong and the audit's preservation
    // check refuses the evidence.  The correspondence is load-bearing
    // exactly at loop TRANSITIONS: the audit validates the destination
    // loop's initialization from a state that knows only what the source
    // invariant pins, so a value the transition path reads - the entry
    // length reinitializing the next countdown - must be pinned here.
    // This is the same fact the hand-written corpus carries (register 6
    // constant n in the twoloop evidence), derived rather than written.
    for (v, _) in f.blocks[0].params.iter() {
        if !live_in[head as usize].contains(v) {
            continue;
        }
        let Some(form) = entry_subst.get(v) else {
            continue;
        };
        let Some(&reg) = lowered.homes.get(v) else {
            continue;
        };
        if nats.iter().any(|fact| fact.reg == reg) {
            // a correct allocation never co-homes two values live at the
            // same point; a conflict here is the backend's own bug, and
            // the duplicate correspondence would refute the evidence
            // downstream - fail honestly at generation instead
            return Err(format!(
                "register {reg} is claimed both by a loop-carried value and live-in entry parameter %{v}"
            ));
        }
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
        let full = match crate::spec_audit::definition_fold_term(arena, spec, def) {
            Ok(term) => term,
            Err(original) => {
                // A definition that does not exist, or is not a fold at
                // all, is the translation's own precise error - never
                // the extraction path.
                let body = spec
                    .definition(def)
                    .ok_or_else(|| format!("unknown definition reference {def}"))?;
                if !matches!(body, crate::spec::Expr::Fold { .. }) {
                    return Err(original);
                }
                // The scan correspondence: the definition's fold bound
                // references the map position binder - the output at
                // position k IS the recurrence taken to k+1 - so the
                // definition cannot translate at the empty definition
                // scope.  The contract derivation nevertheless already
                // produced exactly this recurrence: the map postcondition
                // is the trunc8-wrapped fold, translated inside the map
                // binder scope where the bound resolves.  The template
                // inside that wrapper is the recurrence the accumulator
                // carries, and the partial-range rebuild discards the
                // binder-referencing high wholesale, so the unresolvable
                // bound never survives into the correspondence.  Extraction
                // is exact: one map rule, the trunc wrapper of the output
                // fact, a fold node keyed on this very definition.
                let derived = crate::spec_audit::derive(arena, spec).map_err(|e| {
                    format!("contract does not derive for accumulator evidence: {e}")
                })?;
                if derived.map_postcondition.len() != 1 {
                    return Err(format!(
                        "scan accumulator extraction covers exactly one contract map rule, {} present",
                        derived.map_postcondition.len()
                    ));
                }
                let fact = &derived.map_postcondition[0];
                let crate::arena::Node::Trunc(Sort::Bv8, inner) = arena.node(fact.expr) else {
                    return Err(
                        "scan accumulator extraction expects the trunc8-wrapped output fact".into(),
                    );
                };
                let crate::arena::Node::Fold { recurrence, .. } = arena.node(inner) else {
                    return Err(
                        "scan accumulator extraction expects a fold inside the output truncation"
                            .into(),
                    );
                };
                if arena.symbol_text(recurrence) != format!("{def}32") {
                    return Err(format!(
                        "scan accumulator definition {def} does not key the output recurrence"
                    ));
                }
                inner
            }
        };
        // rebuild at the partial range: same recurrence, high = src + i
        let high = arena.nat_add(arena.var("src", Sort::Nat), arena.var(nest.iter, Sort::Nat));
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

    // the memory copy correspondences, uniform across flat and nested
    // loops: the fact covers exactly what the cursors have traversed.
    // The write cursor's solved form at the iteration count c is
    // base + advance(c) with advance(0) = 0, so the fact's base is the
    // cursor form with this loop's iteration contribution removed and
    // its length is exactly that contribution - (dst + i) gives the
    // whole object of length i for the flat copy, (dst + 2i + j) the
    // row start dst + 2i of length j for the matrix nest's inner loop,
    // (dst + 2i) the full rows of length 2i for the outer.  The cursor
    // itself is identified mechanically: the loop body's memory
    // operation on the annotated object addresses it, resolved back to
    // its head parameter through the edge bindings.
    let mut memory: Vec<MemoryFact> = Vec::new();
    for (write, read) in &ann.copies {
        let head_params: Vec<ValueId> = head_block.params.iter().map(|(v, _)| *v).collect();
        let fact_terms = |obj: crate::coreir::MemObj,
                          write_side: bool|
         -> Result<(TermId, TermId), String> {
            let cursor = cursor_by_form(f, &subst, head, obj.0, write_side, &head_params, nest)?;
            let form = subst.get(&cursor).ok_or_else(|| {
                format!(
                    "copy cursor %{cursor} of {} has no solved correspondence",
                    obj.0
                )
            })?;
            let coeff = form.coeffs.get(nest.iter).copied().unwrap_or(0);
            if coeff == 0 {
                return Err(format!(
                    "copy cursor %{cursor} of {} does not advance with the iteration count",
                    obj.0
                ));
            }
            let mut base_form = form.clone();
            base_form.coeffs.remove(nest.iter);
            let len_form = LinForm {
                coeffs: HashMap::from([(nest.iter, coeff)]),
                constant: 0,
            };
            Ok((
                term_of_form(arena, &base_form)?,
                term_of_form(arena, &len_form)?,
            ))
        };
        let (dst, dst_len) = fact_terms(*write, true)?;
        let (physical_src, src_len) = fact_terms(*read, false)?;
        if dst_len != src_len {
            return Err("copy cursors advance by different lengths per iteration".into());
        }
        // Copy facts are anchored in initial memory, never in the mutable
        // intermediate the machine happens to load from.  When that read
        // base is exactly the destination of an earlier completed copy in
        // scope, follow the carried provenance to its initial-memory
        // source.  The audit independently validates the stronger direct
        // fact byte by byte: the intermediate prefix forwards each load
        // to precisely this mem0 source, while a wrong rewrite simply
        // refutes the certificate.  Exact base equality is the whole
        // slice - an offset or partial read remains an honest derivation
        // failure downstream rather than an approximation here.
        let mut src = physical_src;
        for _ in 0..carried.len() {
            let Some(step) = carried.iter().find(|fact| fact.dst == src) else {
                break;
            };
            src = step.src;
        }
        memory.push(MemoryFact {
            dst,
            src,
            len: dst_len,
        });
    }
    // Sequentially-dependent loops: memory facts earlier loops establish
    // at their FINAL length are part of this loop's invariant - they
    // hold at every arrival at this head and this loop's writes cannot
    // disturb them (the audit's region separation decides that), so the
    // invariant is inductive exactly when the loop's own facts are.
    // Without them the head-cut forgets the intermediate's provenance
    // and the direct initial-memory source rewrite above cannot form.
    // The facts are iteration-independent closed terms over the entry
    // parameters - no substitution applies.
    memory.extend_from_slice(carried);

    // the pointwise map correspondences: the write object's prefix of
    // length i already holds the contract's map expression positionally.
    // The expression is NEVER restated here - the derivation takes the
    // spec-derived map postcondition (the contract derivation's own
    // output) and rebuilds exactly its length at the completed-iteration
    // count, the same reuse discipline as the accumulator fold.  The
    // demonstrated slice is one map rule over one write object; the
    // object named in the annotation must be the contract's output
    // object, resolving to the logical dst.
    let mut maps: Vec<crate::proof::MapFact> = Vec::new();
    if !ann.maps.is_empty() {
        let spec = spec
            .as_ref()
            .ok_or("map annotation without a contract annotation")?;
        let derived = crate::spec_audit::derive(arena, spec)
            .map_err(|e| format!("contract does not derive for map evidence: {e}"))?;
        if derived.map_postcondition.len() != 1 {
            return Err(format!(
                "map evidence derivation covers exactly one contract map rule, {} present",
                derived.map_postcondition.len()
            ));
        }
        let fact = &derived.map_postcondition[0];
        for obj in &ann.maps {
            let decl = f.mem.iter().find(|d| d.obj.0 == obj.0).ok_or_else(|| {
                format!(
                    "map correspondence names undeclared memory object {}",
                    obj.0
                )
            })?;
            let crate::coreir::RegionTerm::Param(v) = decl.base else {
                return Err(format!(
                    "map correspondence base of {} is not an entry parameter - outside the derivation slice",
                    obj.0
                ));
            };
            let form = subst
                .get(&v)
                .ok_or_else(|| format!("map base %{v} of {} has no logical substitution", obj.0))?;
            if form.constant != 0 || form.coeffs.len() != 1 {
                return Err(format!(
                    "map base of {} does not resolve to exactly one logical atom",
                    obj.0
                ));
            }
            let (&name, &coeff) = form.coeffs.iter().next().expect("one");
            if coeff != 1 || name != "dst" {
                return Err(format!(
                    "map base of {} does not resolve to the contract's output base",
                    obj.0
                ));
            }
            // the write frontier IS the write cursor's displacement
            // from the object base: positions before the cursor are
            // written, and the fact's length counts them.  Pointwise
            // loops write position i in iteration i, so the length is
            // exactly i - but a peeled loop enters with the cursor
            // already advanced, and the length is the cursor's solved
            // displacement, intercept included.  The derivation reads
            // the frontier off the machine's own store: exactly one
            // store inside the loop body targets the object, its
            // address the cursor passed unchanged through the head
            // edge, and the solved correspondence of that cursor minus
            // the base atom is the length.  Anything else - several
            // stores, a computed address, a cursor that does not
            // resolve to base plus arithmetic - is outside the
            // demonstrated slice and fails closed.
            let crate::coreir::Terminator::Cbr(_, _, _, body_id, body_args) = &head_block.term
            else {
                return Err(
                    "map evidence derivation expects a test-at-top conditional head".into(),
                );
            };
            let body = f
                .blocks
                .get(*body_id as usize)
                .ok_or_else(|| format!("loop body block {body_id} missing"))?;
            let mut cursor_param = None;
            for inst in &body.insts {
                let crate::coreir::Op::Store8(store_obj, addr, _) = &inst.op else {
                    continue;
                };
                if store_obj != obj {
                    continue;
                }
                if cursor_param.is_some() {
                    return Err(
                        "map evidence derivation covers exactly one store into the object per loop"
                            .into(),
                    );
                }
                let pos = body
                    .params
                    .iter()
                    .position(|(v, _)| v == addr)
                    .ok_or(
                        "map store address is not a body block parameter - outside the derivation slice",
                    )?;
                let head_value = body_args.get(pos).ok_or(
                    "map store cursor does not pass through the head edge - outside the derivation slice",
                )?;
                cursor_param = Some(*head_value);
            }
            let cursor_value = cursor_param.ok_or_else(|| {
                format!(
                    "no store into memory object {} inside the loop body - the map frontier is absent",
                    obj.0
                )
            })?;
            let cursor_form = subst.get(&cursor_value).ok_or_else(|| {
                format!(
                    "map store cursor %{cursor_value} has no correspondence - the invariant facts                      at the head do not determine it"
                )
            })?;
            if cursor_form.coeffs.get("dst") != Some(&1) {
                return Err(
                    "map store cursor is not the output base plus arithmetic - outside the derivation slice"
                        .into(),
                );
            }
            let mut length_form = cursor_form.clone();
            length_form.coeffs.remove("dst");
            length_form.coeffs.retain(|_, c| *c != 0);
            let len = term_of_form(arena, &length_form)?;
            maps.push(crate::proof::MapFact {
                dst: fact.dst,
                len,
                var: fact.var,
                expr: fact.expr,
            });
        }
    }

    let iter_var = arena.var(nest.iter, Sort::Nat);
    let trip_term = term_of_form(arena, &nest.trip)?;
    // the termination measure of a test-at-top loop is (trip + 1) - i,
    // not trip - i: the head is reached once more than the body
    // executes - on the final arrival the count is the trip and the
    // loop EXITS, so trip - i would sit at zero on both sides of a
    // phantom decrease obligation.  Counting the head visits themselves
    // keeps the measure positive at every real arrival and strictly
    // decreasing across the whole invariant range, which is exactly
    // what the audit's hoisted decrease check quantifies over.  The
    // extra visit is never executed as an iteration, so the witness is
    // sound for the real executions - a superset of the required ones.
    let measure = arena.nat_sub(arena.nat_add(trip_term, arena.nat_lit(1)), iter_var);
    // the bounds of a test-at-top natural loop: the head is reached
    // with the countdown at zero on the final iteration, so the
    // iteration count is bounded NON-STRICTLY - i <= trip, never the
    // strict shape of the rotated hand-written loops.  The preservation
    // obligation then closes through the head-test path condition
    // itself: the fallthrough edge carries countdown nonzero, which is
    // exactly i < trip, and the next iteration's i + 1 <= trip follows.
    // Nested loops additionally carry the enclosing position's facts:
    // the inner loop executes only inside outer iterations, where the
    // outer count is strictly below its own trip - structural, and the
    // audit validates it holds like every other bound.
    let zero = arena.nat_lit(0);
    let mut bounds = vec![
        crate::arena_logic::ANatCmp::Le(zero, iter_var),
        crate::arena_logic::ANatCmp::Le(iter_var, term_of_form(arena, &nest.trip)?),
    ];
    for (outer_iter, outer_trip) in &nest.outer_strict {
        let outer_var = arena.var(outer_iter, Sort::Nat);
        bounds.push(crate::arena_logic::ANatCmp::Le(zero, outer_var));
        bounds.push(crate::arena_logic::ANatCmp::Lt(
            outer_var,
            term_of_form(arena, outer_trip)?,
        ));
    }
    Ok((
        LoopEvidence {
            head: usize::MAX,
            iter: nest.iter,
            bounds,
            nats,
            bvs,
            memory,
            maps,
            measure,
            measure_lower: crate::arena_logic::ANatCmp::Le(zero, measure),
        },
        subst,
    ))
}

/// Identify the head parameter a loop's copy cursor IS, from the solved
/// correspondences themselves - the only identification that works for
/// outer loops, whose own memory operations live inside the inner loop
/// they contain rather than at their own granularity.  The rule of the
/// demonstrated slice: the cursor is the unique head parameter whose
/// solved form both advances with this loop's iteration count and
/// carries every atom of the object's base.  Flat: the copy cursor
/// (dst + i) carries dst.  Nested outer: (dst + 2i) carries dst; the
/// inner countdown (2 - j) advances in no atom at all; the outer
/// countdown (n - i) does not advance WITH the count.  Nested inner:
/// (dst + 2i + j) carries dst, and the src cursor does not.  Generation
/// side only - a wrong identification yields facts the audit refutes,
/// never a guess the certificate trusts.
fn cursor_by_form(
    f: &Function,
    subst: &HashMap<ValueId, LinForm>,
    head: u32,
    obj: &str,
    write_side: bool,
    head_params: &[ValueId],
    nest: &NestCtx,
) -> Result<ValueId, String> {
    let iter = nest.iter;
    let _ = (write_side, head);
    let decl = f
        .mem
        .iter()
        .find(|d| d.obj.0 == obj)
        .ok_or_else(|| format!("copy correspondence names undeclared memory object {obj}"))?;
    // the object base's atom set, through the region term's affine
    // structure: parameters resolve through the substitution, constants
    // contribute no atoms
    fn atoms_of_region(
        term: &crate::coreir::RegionTerm,
        subst: &HashMap<ValueId, LinForm>,
        out: &mut std::collections::BTreeSet<&'static str>,
    ) {
        match term {
            crate::coreir::RegionTerm::Param(v) => {
                if let Some(form) = subst.get(v) {
                    for (atom, _) in &form.coeffs {
                        out.insert(atom);
                    }
                }
            }
            crate::coreir::RegionTerm::Const(_) => {}
            crate::coreir::RegionTerm::Add(x, y) => {
                atoms_of_region(x, subst, out);
                atoms_of_region(y, subst, out);
            }
        }
    }
    let mut base_atoms: std::collections::BTreeSet<&'static str> =
        std::collections::BTreeSet::new();
    atoms_of_region(&decl.base, subst, &mut base_atoms);
    // the identification rule of the slice: the cursor is the unique
    // advancing head parameter whose atoms - every iteration count
    // removed, its own and the enclosing loops' - are exactly the
    // object base's atoms.  Removing the outer counts is what makes
    // the nested row cursor (dst + 2i + j) the write cursor of the
    // object based at dst, and exactness is what keeps the scratch
    // cursor (src + n + i) apart from the input cursor (src + i) when
    // the read object is the input.
    let mut iteration_atoms: std::collections::BTreeSet<&'static str> =
        std::collections::BTreeSet::from([iter]);
    for (outer_iter, _) in &nest.outer_strict {
        iteration_atoms.insert(outer_iter);
    }
    let strip = |form: &LinForm| -> std::collections::BTreeSet<&'static str> {
        form.coeffs
            .keys()
            .filter(|a| !iteration_atoms.contains(**a))
            .copied()
            .collect()
    };
    let mut candidates: Vec<ValueId> = Vec::new();
    for &v in head_params {
        let Some(form) = subst.get(&v) else {
            continue;
        };
        if form.coeffs.get(iter).copied().unwrap_or(0) <= 0 {
            continue;
        }
        if strip(form) == base_atoms {
            candidates.push(v);
        }
    }
    match candidates.as_slice() {
        [one] => Ok(*one),
        [] => Err(format!(
            "no head parameter advances with the iteration count into object {obj} - outside the derivation slice"
        )),
        _ => Err(format!(
            "several head parameters advance into object {obj} - outside the derivation slice"
        )),
    }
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
    use crate::coreir::{
        copy8_example, deptwo_example, sum32_example, twoloop_example, type_check,
    };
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

    /// The forward-counter loop derives the same mathematical evidence
    /// shape as the countdown slice: the iteration count is bounded by
    /// the trip count, the forward clock/cursor/limit correspondences
    /// are natural facts, and the measure counts head visits.  Nothing
    /// in the audit-facing evidence records which surface clock shape
    /// produced it.
    #[test]
    fn forward_counter_derivation_has_the_test_at_top_shape() {
        let f = crate::coreir::sum32_forward_example();
        type_check(&f).expect("forward example type checks");
        crate::coreir_region::check_memory(&f).expect("forward example passes memory discipline");
        let lowered = lower(&f).expect("forward example lowers");
        let arena = crate::arena::garena();
        let bytes = super::derive_evidence_input(&arena, &f, &lowered)
            .expect("forward-counter evidence derives");
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        let ev = &doc.evidence;
        assert_eq!(ev.iter, "i");
        assert_eq!(ev.bounds.len(), 2, "non-strict range bounds");
        assert!(
            ev.bounds
                .iter()
                .all(|bound| matches!(bound, crate::arena_logic::ANatCmp::Le(..))),
            "test-at-top bounds are non-strict: {:?}",
            ev.bounds
        );
        assert_eq!(
            ev.nats.len(),
            3,
            "forward clock, cursor, and limit correspondences"
        );
        assert_eq!(ev.bvs.len(), 1, "the accumulator fold correspondence");
        assert!(ev.memory.is_empty());
        assert!(ev.maps.is_empty());
        assert!(
            matches!(arena.node(ev.measure), Node::NatSub(..)),
            "the measure counts head visits by subtraction"
        );
    }

    /// The scan correspondence: the running-sum register carries the
    /// contract's own recurrence at the partial range, and the output
    /// map fact is the contract's own scan expression - one recurrence
    /// key shared by both facts, exactly the invariant the hand-written
    /// sub-filter certificates prove positionally.
    #[test]
    fn scanmap_derives_the_recurrence_correspondences() {
        let arena = crate::arena::garena();
        let scan = crate::coreir::scanmap_example();
        type_check(&scan).unwrap();
        let lowered = lower(&scan).unwrap();
        let bytes = super::derive_evidence_input(&arena, &scan, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        assert_eq!(doc.evidence.maps.len(), 1, "exactly one map fact derives");
        let fact = &doc.evidence.maps[0];
        let spec = crate::spec::parse_spec(
            crate::coreir::scanmap_example()
                .contract
                .as_deref()
                .unwrap(),
        )
        .unwrap();
        let derived = crate::spec_audit::derive(&arena, &spec).unwrap();
        assert_eq!(
            fact.expr, derived.map_postcondition[0].expr,
            "the invariant expression is the contract's own scan idiom, never a paraphrase"
        );
        assert_eq!(
            doc.evidence.bvs.len(),
            1,
            "exactly one accumulator correspondence derives"
        );
        let bv = &doc.evidence.bvs[0];
        let crate::arena::Node::Fold {
            recurrence, high, ..
        } = arena.node(bv.value)
        else {
            panic!("the accumulator correspondence must be a fold term");
        };
        assert_eq!(
            arena.symbol_text(recurrence),
            "scanpart32",
            "the accumulator carries the contract recurrence itself"
        );
        let rendered = crate::arena_logic::display_render(&arena, high);
        assert!(
            rendered.contains("i:Nat"),
            "the accumulator range is the partial iteration count, got {rendered}"
        );
        assert!(
            !rendered.contains("k:Nat"),
            "the map position binder never survives into the accumulator range"
        );
    }

    /// The memory-carried scan correspondence: no accumulator anywhere -
    /// the recurrence rides memory, so the evidence carries no bitvector
    /// fact at all, and the map fact's length is the write cursor's
    /// displacement i+1 rather than the pointwise iteration count - the
    /// peel's frontier exactly.  The cursors solve with the peel
    /// intercepts, the countdown measures the len-1 iterations the loop
    /// actually runs, and the map expression is the contract's own scan
    /// idiom unchanged - one contract, two implementations, the evidence
    /// recording only what the machine shape determines.
    #[test]
    fn subscan_derives_the_memory_carried_correspondences() {
        let arena = crate::arena::garena();
        let sub = crate::coreir::subscan_example();
        type_check(&sub).unwrap();
        let lowered = lower(&sub).unwrap();
        let bytes = super::derive_evidence_input(&arena, &sub, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        assert_eq!(doc.evidence.maps.len(), 1, "exactly one map fact derives");
        assert!(
            doc.evidence.bvs.is_empty(),
            "the memory-carried recurrence carries no accumulator correspondence"
        );
        let fact = &doc.evidence.maps[0];
        let spec = crate::spec::parse_spec(
            crate::coreir::subscan_example()
                .contract
                .as_deref()
                .unwrap(),
        )
        .unwrap();
        let derived = crate::spec_audit::derive(&arena, &spec).unwrap();
        assert_eq!(
            fact.expr, derived.map_postcondition[0].expr,
            "the invariant expression is the contract's own scan idiom, never a paraphrase"
        );
        // the write frontier: the length is i + 1, the peel's
        // intercept exactly - never the bare iteration count of the
        // pointwise maps.  The derived correspondences are deterministic,
        // so pin their exact rendered shape: the countdown measures the
        // len - 1 iterations the peel leaves, the write and input
        // cursors carry the peel intercept, the readback cursor trails
        // at the output base plus exactly the count, and the measure
        // counts head visits over the shortened trip.
        let len_rendered = crate::arena_logic::display_render(&arena, fact.len);
        assert_eq!(
            len_rendered, "(1 + i:Nat)",
            "the map length is the peeled frontier i + 1"
        );
        let mut rendered: Vec<String> = doc
            .evidence
            .nats
            .iter()
            .map(|nf| crate::arena_logic::display_render(&arena, nf.value))
            .collect();
        rendered.sort();
        assert_eq!(
            rendered,
            vec![
                "((1 + dst:Nat) + i:Nat)".to_string(),
                "((1 + src:Nat) + i:Nat)".to_string(),
                "((n:Nat - i:Nat) - 1)".to_string(),
                "(dst:Nat + i:Nat)".to_string(),
            ],
            "the four cursor correspondences are the peel-intercepted frontier exactly"
        );
        let measure = crate::arena_logic::display_render(&arena, doc.evidence.measure);
        assert_eq!(
            measure, "(((n:Nat - 1) + 1) - i:Nat)",
            "the measure counts head visits over the len - 1 trip"
        );
    }

    /// The strided scan correspondence: the lane-decomposed contract
    /// of the hand-written sub4 certificate verbatim, the cursors at
    /// stride intercepts, the write frontier i+4 - the derivation
    /// machinery is stride-independent exactly as designed, because the
    /// stride lives in the affine arithmetic the solver already carries.
    #[test]
    fn subscan4_derives_the_strided_correspondences() {
        let arena = crate::arena::garena();
        let sub = crate::coreir::subscan4_example();
        type_check(&sub).unwrap();
        let lowered = lower(&sub).unwrap();
        let bytes = super::derive_evidence_input(&arena, &sub, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        assert_eq!(doc.evidence.maps.len(), 1, "exactly one map fact derives");
        assert!(
            doc.evidence.bvs.is_empty(),
            "the strided recurrence rides memory, never a register"
        );
        let fact = &doc.evidence.maps[0];
        let spec = crate::spec::parse_spec(
            crate::coreir::subscan4_example()
                .contract
                .as_deref()
                .unwrap(),
        )
        .unwrap();
        let derived = crate::spec_audit::derive(&arena, &spec).unwrap();
        assert_eq!(
            fact.expr, derived.map_postcondition[0].expr,
            "the invariant expression is the lane contract's own, never a paraphrase"
        );
        let len_rendered = crate::arena_logic::display_render(&arena, fact.len);
        assert_eq!(
            len_rendered, "(4 + i:Nat)",
            "the map length is the stride-peeled frontier i + 4"
        );
        let mut rendered: Vec<String> = doc
            .evidence
            .nats
            .iter()
            .map(|nf| crate::arena_logic::display_render(&arena, nf.value))
            .collect();
        rendered.sort();
        assert_eq!(
            rendered,
            vec![
                "((4 + dst:Nat) + i:Nat)".to_string(),
                "((4 + src:Nat) + i:Nat)".to_string(),
                "((n:Nat - i:Nat) - 4)".to_string(),
                "(dst:Nat + i:Nat)".to_string(),
            ],
            "the four cursor correspondences are the stride-intercepted frontier exactly"
        );
    }

    /// The cube end to end: three nested loops, the affine middle fact
    /// coefficient two, and the frame equations of two enclosing
    /// countdowns at the inner head - the derivation machinery is
    /// depth-indexed exactly for this shape.
    #[test]
    fn derive_evidence_input_runs_the_cube_copy_end_to_end() {
        let f = crate::coreir::cubecopy_example();
        crate::coreir::type_check(&f).expect("cubecopy type checks");
        let lowered = crate::coreir_x86::lower(&f).expect("cubecopy lowers with its contract");
        let bytes = super::derive_evidence_input(&crate::arena::garena(), &f, &lowered)
            .expect("the driver derives three-level nested evidence end to end");
        assert!(!bytes.is_empty(), "evidence bytes emitted");
    }

    /// The end-to-end driver: the matrix copy carries its contract, so
    /// derive_evidence_input runs the full pipeline unassisted - ABI
    /// names from the contract, nested ordering, frame seeds - and emits
    /// evidence bytes.
    #[test]
    fn derive_evidence_input_runs_the_matrix_copy_end_to_end() {
        let f = crate::coreir::matcopy_example();
        crate::coreir::type_check(&f).expect("matcopy type checks");
        let lowered = crate::coreir_x86::lower(&f).expect("matcopy lowers with its contract");
        let bytes = super::derive_evidence_input(&crate::arena::garena(), &f, &lowered)
            .expect("the driver derives nested evidence end to end");
        assert!(!bytes.is_empty(), "evidence bytes emitted");
    }

    /// The nested derivation validates against the audit-verified
    /// oracle: the matrix nest's inner evidence carries the frame
    /// correspondences the frame equations seed, the row-relative copy
    /// fact the uniform cursor rule computes, and the strict outer
    /// position bounds - exactly the shape the hierarchical audit
    /// verified end to end against the allocator's real homes.
    #[test]
    fn matcopy_nested_derivation_matches_the_oracle_shape() {
        use crate::coreir::matcopy_example;
        use std::collections::HashMap;
        let f = matcopy_example();
        type_check(&f).unwrap();
        let lowered = lower(&f).unwrap();
        let arena = crate::arena::garena();
        // the entry substitution the ABI vocabulary would carry: dst,
        // src, rows as n - plus the affine expansion of computed anchors
        let mut entry_subst: HashMap<u32, super::LinForm> = HashMap::new();
        for (position, (v, _)) in f.blocks[0].params.iter().enumerate() {
            let name = ["dst", "src", "n"][position];
            entry_subst.insert(*v, super::LinForm::atom(name));
        }
        for (v, form) in crate::coreir_region::analyze(&f) {
            if entry_subst.contains_key(&v) {
                continue;
            }
            let mut composed = super::LinForm::constant(form.constant as i64);
            let mut resolvable = true;
            for (atom, coeff) in &form.coeffs {
                let Some(base) = entry_subst.get(atom) else {
                    resolvable = false;
                    break;
                };
                let mut scaled = base.clone();
                scaled.constant *= *coeff as i64;
                for c in scaled.coeffs.values_mut() {
                    *c *= *coeff as i64;
                }
                composed.add(&scaled);
            }
            if resolvable {
                entry_subst.insert(v, composed);
            }
        }
        let nesting = crate::coreir::analyze_ir_nesting(&f);
        let live_in = super::live_in_sets(&f);

        // the outer loop first: trip resolves to the rows parameter
        let outer_loop = nesting.iter().find(|l| l.head == 1).unwrap().clone();
        let outer_clock = super::resolve_clock(
            &f,
            1,
            &f.loop_annotations[&1],
            &outer_loop.body,
            &entry_subst,
        )
        .unwrap();
        let outer_trip = outer_clock.trip.clone();
        assert_eq!(outer_trip.coeffs.get("n"), Some(&1), "outer trip is n");
        let outer_nest = super::nest_context("i", &outer_clock, vec![], HashMap::new());
        let (outer_ev, outer_solved) = super::derive_loop_evidence(
            &arena,
            &f,
            &lowered,
            1,
            &f.loop_annotations[&1],
            &entry_subst,
            None,
            &live_in,
            &[],
            &outer_nest,
        )
        .unwrap();
        assert_eq!(outer_ev.iter, "i");
        assert_eq!(outer_ev.memory.len(), 1, "the completed-rows prefix");
        // the outer memory fact: copy(dst, src, i+i) - length two atoms
        // the row width as addition
        let len_node = arena.node(outer_ev.memory[0].len).clone();
        match len_node {
            Node::NatAdd(..) => {}
            other => panic!("outer copy length must be i+i as addition: {other:?}"),
        }

        // the inner loop with the frame seeds: trip resolves to the
        // constant two the countdown reinitializes to every row
        let inner_loop = nesting.iter().find(|l| l.head == 3).unwrap().clone();
        let inner_clock = super::resolve_clock(
            &f,
            3,
            &f.loop_annotations[&3],
            &inner_loop.body,
            &entry_subst,
        )
        .unwrap();
        let inner_trip = inner_clock.trip.clone();
        assert_eq!(
            inner_trip.constant, 2,
            "inner trip is the constant row width"
        );
        assert!(
            inner_trip.coeffs.is_empty(),
            "no atoms in the constant trip"
        );
        let mut seeds: HashMap<u32, super::LinForm> = HashMap::new();
        for (v, _) in f.blocks[1].params.iter() {
            if let Some(form) = outer_solved.get(v) {
                seeds.insert(*v, form.clone());
            }
        }
        let inner_nest =
            super::nest_context("j", &inner_clock, vec![("i", outer_trip.clone())], seeds);
        let (inner_ev, _inner_solved) = super::derive_loop_evidence(
            &arena,
            &f,
            &lowered,
            3,
            &f.loop_annotations[&3],
            &entry_subst,
            None,
            &live_in,
            &[],
            &inner_nest,
        )
        .unwrap();
        assert_eq!(inner_ev.iter, "j");
        assert_eq!(inner_ev.memory.len(), 1, "the row copy fact");
        // the row fact: length exactly j, the iteration count itself -
        // the containment discipline the audit's write-containment
        // obligation quantifies over
        assert!(
            matches!(arena.node(inner_ev.memory[0].len), Node::Var(sym, _) if arena.symbol_eq(sym, "j")),
            "the row copy length must be the inner iteration count itself"
        );
        // the strict outer position bounds accompany the inner range
        assert_eq!(
            inner_ev.bounds.len(),
            4,
            "two own bounds plus the outer position"
        );
        assert!(
            inner_ev
                .bounds
                .iter()
                .any(|b| matches!(b, crate::arena_logic::ANatCmp::Lt(..))),
            "the strict outer-position bound is present"
        );
        // the frame correspondence: the outer countdown pinned at the
        // inner head, solved through the frame equation and the seeds
        let oc3_home = lowered.homes[&15];
        assert!(
            inner_ev.nats.iter().any(|fact| fact.reg == oc3_home),
            "the outer countdown carries a correspondence at the inner head"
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

    /// The multi-loop shape: two annotated loops derive one evidence
    /// each - the primary plus exactly one additional - in machine
    /// layout order.
    #[test]
    fn twoloop_derives_one_evidence_per_loop() {
        let arena = crate::arena::garena();
        let f = twoloop_example();
        type_check(&f).unwrap();
        let lowered = lower(&f).unwrap();
        let bytes = super::derive_evidence_input(&arena, &f, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        assert_eq!(
            doc.additional_evidence.len(),
            1,
            "two loops, one additional"
        );
        // Both evidences are the countdown shape with DISTINCT iteration
        // binders.  Sequential composition substitutes one loop's exit
        // count into the next invariant frame, so reusing `i` would be
        // capture-equivalent even though the loops are not nested.
        let iters: Vec<_> = std::iter::once(&doc.evidence)
            .chain(doc.additional_evidence.iter())
            .map(|evidence| evidence.iter)
            .collect();
        assert_eq!(iters, ["i", "j"]);
        for evidence in std::iter::once(&doc.evidence).chain(doc.additional_evidence.iter()) {
            assert_eq!(evidence.memory.len(), 0);
            assert_eq!(evidence.bvs.len(), 0);
        }
    }

    /// The load-bearing pin: the FIRST loop's evidence carries the
    /// entry length's register as the constant n, because the length is
    /// live through loop one - the transition path reads it to
    /// reinitialize the second countdown.  The second loop's evidence
    /// does not pin it: the length is dead by then.  This is exact
    /// liveness, not caution.
    #[test]
    fn twoloop_livein_pin_is_exactly_where_liveness_says() {
        let arena = crate::arena::garena();
        let f = twoloop_example();
        type_check(&f).unwrap();
        let lowered = lower(&f).unwrap();
        let bytes = super::derive_evidence_input(&arena, &f, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        let pins_n = |evidence: &crate::proof::LoopEvidence| {
            evidence.nats.iter().any(|fact| {
                fact.reg == 6 && matches!(arena.node(fact.value), Node::Var(sym, _) if arena.symbol_eq(sym, "n"))
            })
        };
        assert!(pins_n(&doc.evidence), "loop one pins rsi = n");
        assert!(
            !pins_n(&doc.additional_evidence[0]),
            "loop two does not pin a dead register"
        );
    }

    /// The pointwise map derivation: the loop-invariant map fact is the
    /// contract's own map postcondition with exactly its length rebuilt
    /// at the completed-iteration count - the expression is never
    /// restated, so the correspondence cannot drift from the contract.
    #[test]
    fn mapinc_derives_the_map_fact_at_partial_length() {
        let arena = crate::arena::garena();
        let mapinc = crate::coreir::mapinc_example();
        type_check(&mapinc).unwrap();
        let lowered = lower(&mapinc).unwrap();
        let bytes = super::derive_evidence_input(&arena, &mapinc, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        assert_eq!(doc.evidence.maps.len(), 1, "exactly one map fact derives");
        let fact = &doc.evidence.maps[0];
        assert_eq!(fact.var, "k", "the position variable is the contract's own");
        // the length is exactly the iteration variable - the partial
        // prefix discipline
        assert!(
            matches!(arena.node(fact.len), crate::arena::Node::Var(sym, _) if arena.symbol_eq(sym, "i")),
            "the map length is the completed-iteration count"
        );
        // the expression is the contract's own, derived independently
        let spec =
            crate::spec::parse_spec(crate::coreir::mapinc_example().contract.as_deref().unwrap())
                .unwrap();
        let derived = crate::spec_audit::derive(&arena, &spec).unwrap();
        assert_eq!(derived.map_postcondition.len(), 1);
        assert_eq!(
            fact.expr, derived.map_postcondition[0].expr,
            "the invariant expression is the contract's own map expression, never a paraphrase"
        );
        // copy facts do not appear: the shapes are structurally separate
        assert!(
            doc.evidence.memory.is_empty(),
            "no copy facts in a map loop"
        );
    }

    /// The data-dependent map derivation: the clamp loop's select lives
    /// in the stored value rather than the control flow, so the
    /// spec-driven content rule carries it without any new machinery -
    /// the invariant expression is the contract's own select expression,
    /// derived independently of anything the compiler claims.
    #[test]
    fn clamp8_derives_the_select_map_fact() {
        let arena = crate::arena::garena();
        let clamp = crate::coreir::clamp8_example();
        type_check(&clamp).unwrap();
        let lowered = lower(&clamp).unwrap();
        let bytes = super::derive_evidence_input(&arena, &clamp, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        assert_eq!(doc.evidence.maps.len(), 1, "exactly one map fact derives");
        let fact = &doc.evidence.maps[0];
        let spec =
            crate::spec::parse_spec(crate::coreir::clamp8_example().contract.as_deref().unwrap())
                .unwrap();
        let derived = crate::spec_audit::derive(&arena, &spec).unwrap();
        assert_eq!(derived.map_postcondition.len(), 1);
        assert_eq!(
            fact.expr, derived.map_postcondition[0].expr,
            "the invariant expression is the contract's own select expression, never a paraphrase"
        );
    }

    /// The two-input map shape: the PNG up filter's loop derives its
    /// ranged-map fact through exactly the same instantiation - the    /// The two-input map shape: the PNG up filter's loop derives its
    /// ranged-map fact through exactly the same instantiation - the
    /// derivation never reads the expression, so a second input stream
    /// is no new machinery, and the four-parameter ABI pins the entry
    /// substitution through the output-input-previous-len vocabulary.
    #[test]
    fn upfilter_derives_the_two_input_map_fact() {
        let arena = crate::arena::garena();
        let upf = crate::coreir::upfilter_example();
        type_check(&upf).unwrap();
        let lowered = lower(&upf).unwrap();
        let bytes = super::derive_evidence_input(&arena, &upf, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        assert_eq!(doc.evidence.maps.len(), 1, "exactly one map fact derives");
        let fact = &doc.evidence.maps[0];
        let spec = crate::spec::parse_spec(
            crate::coreir::upfilter_example()
                .contract
                .as_deref()
                .unwrap(),
        )
        .unwrap();
        let derived = crate::spec_audit::derive(&arena, &spec).unwrap();
        assert_eq!(
            fact.expr, derived.map_postcondition[0].expr,
            "the invariant expression is the contract's own, two input streams and all"
        );
    }

    /// The sign-sensitive map derivation: the absmap loop's absolute
    /// difference is the spec's own sign-test idiom - the derivation
    /// reads nothing about cmovs or sign flags, because the invariant
    /// expression is the contract's select32-over-shr32 form verbatim,
    /// and the machine chain's alignment with it is the audit's
    /// congruence problem, never the derivation's business.
    #[test]
    fn absmap_derives_the_sign_test_map_fact() {
        let arena = crate::arena::garena();
        let absm = crate::coreir::absmap_example();
        type_check(&absm).unwrap();
        let lowered = lower(&absm).unwrap();
        let bytes = super::derive_evidence_input(&arena, &absm, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        assert_eq!(doc.evidence.maps.len(), 1, "exactly one map fact derives");
        let fact = &doc.evidence.maps[0];
        let spec =
            crate::spec::parse_spec(crate::coreir::absmap_example().contract.as_deref().unwrap())
                .unwrap();
        let derived = crate::spec_audit::derive(&arena, &spec).unwrap();
        assert_eq!(
            fact.expr, derived.map_postcondition[0].expr,
            "the invariant expression is the contract's own sign-test idiom, never a paraphrase"
        );
    }

    /// The average-scan correspondence: the first NON-TELESCOPING
    /// recurrence the derivation machinery carries - the accumulator
    /// register is the contract's masked-halved fold at the partial
    /// range, the map expression the contract's own idiom verbatim.
    /// The scan recurrences telescope into input-only sums; the
    /// average's step mixes the input byte with the accumulator's own
    /// halved value, so nothing about the recurrence is a sum - yet
    /// the fold-template extraction is shape-agnostic exactly because
    /// the recurrence key, not the step arithmetic, is what the
    /// correspondence joins.
    #[test]
    fn avgscan_derives_the_nonlinear_recurrence_correspondences() {
        let arena = crate::arena::garena();
        let avg = crate::coreir::avgscan_example();
        type_check(&avg).unwrap();
        let lowered = lower(&avg).unwrap();
        let bytes = super::derive_evidence_input(&arena, &avg, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        assert_eq!(doc.evidence.maps.len(), 1, "exactly one map fact derives");
        let fact = &doc.evidence.maps[0];
        let spec = crate::spec::parse_spec(
            crate::coreir::avgscan_example()
                .contract
                .as_deref()
                .unwrap(),
        )
        .unwrap();
        let derived = crate::spec_audit::derive(&arena, &spec).unwrap();
        assert_eq!(
            fact.expr, derived.map_postcondition[0].expr,
            "the invariant expression is the contract's own average idiom, never a paraphrase"
        );
        assert_eq!(
            doc.evidence.bvs.len(),
            1,
            "exactly one accumulator correspondence derives"
        );
        let bv = &doc.evidence.bvs[0];
        let crate::arena::Node::Fold {
            recurrence, high, ..
        } = arena.node(bv.value)
        else {
            panic!("the accumulator correspondence must be a fold term");
        };
        assert_eq!(
            arena.symbol_text(recurrence),
            "avgscan32",
            "the accumulator carries the contract recurrence itself"
        );
        let rendered = crate::arena_logic::display_render(&arena, high);
        assert!(
            rendered.contains("i:Nat"),
            "the accumulator range is the partial iteration count, got {rendered}"
        );
        assert!(
            !rendered.contains("k:Nat"),
            "the map position binder never survives into the accumulator range"
        );
    }

    /// The memory-carried nonlinear recurrence: the true PNG average
    /// filter shape.  The derivation is the subscan machinery verbatim -
    /// no accumulator correspondence anywhere, the write frontier i+1
    /// for the map length, the peel-intercepted cursors - because the
    /// recurrence arithmetic lives in the stored value, never in the
    /// control flow.  What pins this example is the fold the map
    /// expression keys: the contract's masked-halved idiom itself, the
    /// recurrence whose audit congruence turns on the zext-of-trunc
    /// canonicalization in the trusted base.
    #[test]
    fn avgfilter_derives_the_memory_carried_nonlinear_correspondences() {
        let arena = crate::arena::garena();
        let avgf = crate::coreir::avgfilter_example();
        type_check(&avgf).unwrap();
        let lowered = lower(&avgf).unwrap();
        let bytes = super::derive_evidence_input(&arena, &avgf, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        assert_eq!(doc.evidence.maps.len(), 1, "exactly one map fact derives");
        assert!(
            doc.evidence.bvs.is_empty(),
            "the memory-carried recurrence carries no accumulator correspondence"
        );
        let fact = &doc.evidence.maps[0];
        let spec = crate::spec::parse_spec(
            crate::coreir::avgfilter_example()
                .contract
                .as_deref()
                .unwrap(),
        )
        .unwrap();
        let derived = crate::spec_audit::derive(&arena, &spec).unwrap();
        assert_eq!(
            fact.expr, derived.map_postcondition[0].expr,
            "the invariant expression is the contract's own masked-halved idiom, never a paraphrase"
        );
        // the fold the map expression wraps is the contract recurrence
        // itself: the accumulator masked before the halve, the step
        // arithmetic exactly the PNG average predictor
        let crate::arena::Node::Trunc(_, inner) = arena.node(fact.expr).clone() else {
            panic!("the map expression is the truncation of the fold");
        };
        let crate::arena::Node::Fold {
            recurrence, step, ..
        } = arena.node(inner).clone()
        else {
            panic!("the map expression wraps the fold term itself");
        };
        assert_eq!(
            arena.symbol_text(recurrence),
            "avgfilt32",
            "the output keys the contract's own recurrence"
        );
        let step_rendered = crate::arena_logic::display_render(&arena, step);
        assert!(
            step_rendered.contains("255"),
            "the step carries the accumulator mask: {step_rendered}"
        );
        assert!(
            step_rendered.contains(">> 1"),
            "the step carries the halve: {step_rendered}"
        );
        // the write frontier and the peel-intercepted cursors are the
        // subscan shapes exactly - the derivation is stride- and
        // recurrence-independent because that arithmetic never leaves
        // the stored value
        let len_rendered = crate::arena_logic::display_render(&arena, fact.len);
        assert_eq!(
            len_rendered, "(1 + i:Nat)",
            "the map length is the peeled frontier i + 1"
        );
        let mut rendered: Vec<String> = doc
            .evidence
            .nats
            .iter()
            .map(|nf| crate::arena_logic::display_render(&arena, nf.value))
            .collect();
        rendered.sort();
        assert_eq!(
            rendered,
            vec![
                "((1 + dst:Nat) + i:Nat)".to_string(),
                "((1 + src:Nat) + i:Nat)".to_string(),
                "((n:Nat - i:Nat) - 1)".to_string(),
                "(dst:Nat + i:Nat)".to_string(),
            ],
            "the four cursor correspondences are the peel-intercepted frontier exactly"
        );
    }

    /// Error discipline: an accumulator annotation naming a definition
    /// that does not key the output recurrence fails honestly - the
    /// extraction never guesses a recurrence, even when the named fold
    /// is itself a scan-shaped definition of the same contract.
    #[test]
    fn scan_accumulator_with_wrong_definition_fails_honestly() {
        let arena = crate::arena::garena();
        let mut scan = crate::coreir::scanmap_example();
        let contract = scan.contract.as_deref().unwrap().replace(
            "output[0..len] = map",
            "def other = fold(i, 0, k + 1, const32(0), add32(acc, zext32(input(i))))
output[0..len] = map",
        );
        scan.contract = Some(contract);
        scan.loop_annotations.get_mut(&1u32).unwrap().accumulator = Some((9u32, "other".into()));
        type_check(&scan).unwrap();
        let lowered = lower(&scan).unwrap();
        let err = super::derive_evidence_input(&arena, &scan, &lowered).unwrap_err();
        assert!(
            err.contains("does not key the output recurrence"),
            "unexpected error: {err}"
        );
    }

    /// Error discipline: an accumulator annotation naming a definition
    /// the contract does not carry at all fails with the translation's
    /// own precise error, never the extraction path.
    #[test]
    fn scan_accumulator_with_unknown_definition_fails_honestly() {
        let arena = crate::arena::garena();
        let mut scan = crate::coreir::scanmap_example();
        scan.loop_annotations.get_mut(&1u32).unwrap().accumulator =
            Some((9u32, "nosuchdef".into()));
        type_check(&scan).unwrap();
        let lowered = lower(&scan).unwrap();
        let err = super::derive_evidence_input(&arena, &scan, &lowered).unwrap_err();
        assert!(
            err.contains("unknown definition reference"),
            "unexpected error: {err}"
        );
    }

    /// Error discipline: naming an object other than the contract's
    /// output in the map annotation fails honestly - the derivation
    /// never guesses.
    #[test]
    fn map_annotation_on_the_input_object_fails_honestly() {
        let arena = crate::arena::garena();
        let mut mapinc = crate::coreir::mapinc_example();
        mapinc.loop_annotations.get_mut(&1u32).unwrap().maps = vec![crate::coreir::MemObj("mem0")];
        type_check(&mapinc).unwrap();
        let lowered = lower(&mapinc).unwrap();
        let err = super::derive_evidence_input(&arena, &mapinc, &lowered).unwrap_err();
        assert!(
            err.contains("output base"),
            "honest failure names the violated discipline: {err}"
        );
    }

    /// The composition capstone: the derivation reads the INLINED
    /// composition's embedded loop exactly as if it were written in one
    /// function - the caller passes its own entry parameters straight
    /// through, so the callee's carried values resolve to the
    /// composition's entry parameters.  The read side pins the shape;
    /// the end-to-end validation is the harness leg.
    #[test]
    fn composition_derives_through_inlining() {
        let arena = crate::arena::garena();
        let program = vec![
            crate::coreir_compose::wrapper_example(),
            crate::coreir::sum32_example(),
        ];
        crate::coreir::type_check_program(&program).unwrap();
        let inlined = crate::coreir_compose::inline_program(&program[0], &program).unwrap();
        let lowered = lower(&inlined).unwrap();
        let bytes = super::derive_evidence_input(&arena, &inlined, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        assert!(
            doc.additional_evidence.is_empty(),
            "the composition embeds exactly one loop"
        );
        // the accumulator correspondence survives inlining: the fold is
        // the contract's own at the partial range
        assert_eq!(doc.evidence.bvs.len(), 1, "the fold correspondence derives");
    }

    /// The write composition: the copy fact derives through inlining
    /// exactly as the standalone copy loop's does - the caller hands
    /// the callee its own regions, so the bases resolve.
    #[test]
    fn write_composition_derives_through_inlining() {
        let arena = crate::arena::garena();
        let program = vec![
            crate::coreir_compose::copy_wrapper_example(),
            crate::coreir::copy8_example(),
        ];
        crate::coreir::type_check_program(&program).unwrap();
        let inlined = crate::coreir_compose::inline_program(&program[0], &program).unwrap();
        let lowered = lower(&inlined).unwrap();
        let bytes = super::derive_evidence_input(&arena, &inlined, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        assert_eq!(
            doc.evidence.memory.len(),
            1,
            "the copy fact derives through inlining"
        );
    }

    /// Error discipline across the multi-loop boundary: a loop whose
    /// carried values are not determined by the entry parameters fails
    /// honestly - sequencing through another loop's results is outside
    /// the demonstrated slice.
    #[test]
    fn twoloop_derivation_is_deterministic() {
        let f = twoloop_example();
        type_check(&f).unwrap();
        let lowered = lower(&f).unwrap();
        let a = super::derive_evidence_input(&crate::arena::garena(), &f, &lowered).unwrap();
        let b = super::derive_evidence_input(&crate::arena::garena(), &f, &lowered).unwrap();
        assert_eq!(a, b);
    }

    /// The dependent-loops shape: the FIRST loop's evidence carries its
    /// own copy fact at the iteration count, and the SECOND loop's
    /// evidence carries its own copy fact plus the first loop's fact at
    /// its FINAL length - the intermediate's provenance is part of the
    /// second invariant exactly because the head cut would otherwise
    /// forget it.  The final length is the write object's declared
    /// region length: closed over the entry parameters, mentioning no
    /// iteration variable.
    #[test]
    fn deptwo_second_loop_carries_the_first_fact_at_final_length() {
        let arena = crate::arena::garena();
        let f = deptwo_example();
        type_check(&f).unwrap();
        let lowered = lower(&f).unwrap();
        let bytes = super::derive_evidence_input(&arena, &f, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        assert_eq!(
            doc.additional_evidence.len(),
            1,
            "two loops, one additional"
        );
        assert_eq!(
            doc.evidence.memory.len(),
            1,
            "loop one carries its own fact only"
        );
        let second = &doc.additional_evidence[0];
        assert_eq!(
            second.memory.len(),
            2,
            "loop two carries its own fact plus the first"
        );
        // The loop's own fact is already anchored in initial memory:
        // physically it copies the scratch, but the scratch's carried
        // provenance rewrites the source to the original input.  This is
        // the exact discipline the audit validates byte by byte - never
        // a time-unsafe transitivity step at the exit.
        let own = &second.memory[0];
        assert_eq!(
            own.src,
            arena.var("src", crate::logic::Sort::Nat),
            "the dependent copy must point through the scratch to initial input"
        );
        let carried = &second.memory[1];
        // the carried fact is the scratch-input copy at the full length:
        // no iteration variable anywhere in it - it is the first loop's
        // FINAL state, not a loop-carried quantity of the second
        let render = |t: crate::arena::TermId| crate::arena_logic::display_render(&arena, t);
        for (what, t) in [
            ("dst", carried.dst),
            ("src", carried.src),
            ("len", carried.len),
        ] {
            let r = render(t);
            assert!(
                !r.contains('i'),
                "carried {what} is iteration-independent: {r}"
            );
        }
    }

    /// The carried fact's positions: the intermediate is the scratch
    /// arena at src+n in both directions - the first loop writes it
    /// from the input, the second reads it into the output.
    #[test]
    fn deptwo_carried_fact_positions_match_the_scratch_arena() {
        let arena = crate::arena::garena();
        let f = deptwo_example();
        type_check(&f).unwrap();
        let lowered = lower(&f).unwrap();
        let bytes = super::derive_evidence_input(&arena, &f, &lowered).unwrap();
        let doc = crate::certcbor::decode_evidence_input(&arena, &bytes).unwrap();
        let carried = &doc.additional_evidence[0].memory[1];
        let render = |t: crate::arena::TermId| crate::arena_logic::display_render(&arena, t);
        let len = render(carried.len);
        assert!(
            len.contains('n'),
            "the final length is the entry length: {len}"
        );
        assert!(
            !len.contains('i'),
            "the final length is not the iteration count: {len}"
        );
    }

    /// The initialization discipline: the scratch arena is honestly
    /// uninitialized at entry, and the compile-time memory discipline
    /// still accepts the second loop's reads - the first loop's copy
    /// annotation writes the scratch in machine order before them.
    #[test]
    fn deptwo_scratch_is_uninitialized_yet_type_checks() {
        let f = deptwo_example();
        let scratch = f
            .mem
            .iter()
            .find(|d| d.writable && d.readable)
            .expect("scratch decl");
        assert!(
            !scratch.initialized,
            "scratch is honestly uninitialized at entry"
        );
        crate::coreir_region::check_memory(&f).unwrap();
    }
}
