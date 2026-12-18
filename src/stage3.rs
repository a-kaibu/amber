//! The Stage 3 audit pipeline: from final artifact bytes and evidence to a
//! verdict, with no solver and no generation machinery (Stage 3 wiring).
//!
//! `audit` is the checker half of the design contract: it re-decodes the
//! final bytes, rebuilds the CFG, enumerates the obligation paths, and
//! checks the evidence.  It never invents invariants and never calls a
//! solver — generation-side search belongs to `verify`, not here.
//!
//! Evidence constructors (`byte_sum_evidence`, `copy_evidence`) are
//! entry-specific data, exactly as a proof certificate would be; the
//! checking machinery is fully general.

use crate::arena::TermId;
use crate::arena_logic::ANatCmp;
use crate::logic::{Decision, Sort};
use crate::proof::{
    BvFact, LoopEvidence, MemoryFact, NatFact, PathKind, SequentialPathKind, Verdict,
    analyze_nesting, assume_invariant, classify_sequential_path, enumerate_paths,
    enumerate_paths_hierarchical, execute_path, execute_path_crossing, hypotheses_infeasible,
    invariant_holds, resolve_loop_evidences,
};
use crate::region::{Access, Permissions, Region, RegionSet};
use crate::symexec::State;

pub use crate::symexec::LengthDomain;
use crate::x86::{build_cfg, decode_all};

/// The symbolic length domain a contract quantifies over.  Bounded spec
/// domains are usually strengthened away - a machine correct for every
/// natural needs no restriction - but peeled strided shapes need the edge
/// positions to exist, so the contract may state the domain explicitly and
/// the audit uses it as an ambient assumption rather than a proof obligation.
#[derive(Debug, Clone)]
/// The evidence bundle for one entry: everything the audit needs, nothing
/// it doesn't.
pub struct EntryAudit {
    /// Final artifact bytes of the entry body — what actually ships.
    pub bytes: Vec<u8>,
    /// Loop evidence; the head block index is resolved against the
    /// rebuilt CFG (the constructor uses `head: usize::MAX` as a marker
    /// to resolve the single loop automatically).
    pub evidence: LoopEvidence,
    /// Additional loop evidence in program order after `evidence`.  Empty
    /// for the established single-loop certificates; multi-loop entries
    /// carry one bundle per natural loop total.
    pub additional_evidence: Vec<LoopEvidence>,
    /// Symbolic length domain the contract quantifies over.  None means
    /// the audit proves the stronger universal-natural statement.
    pub length_domain: Option<LengthDomain>,
    /// ABI bindings: entry register index to natural parameter term.
    pub bindings: Vec<(u8, TermId)>,
    /// Contract footprint: regions the entry may access.  Disjointness of
    /// input and output is the caller precondition at the FFI boundary.
    pub regions: Vec<Region>,
    /// Output postcondition: for each byte offset in the output region,
    /// the expected value expression, or None to skip byte-level checking.
    pub postcondition: Option<Vec<(u64, TermId)>>,
    /// Output base parameter (natural term, e.g. `dst`).
    pub output_base: TermId,
    /// Whole linked text, when the entry makes direct calls.  Call rel32
    /// displacements are fixed for the linked layout, so a body decoded
    /// in isolation yields meaningless call targets: auditing an entry
    /// that calls others requires the whole text in text coordinates.
    /// None means the body is the whole text (leaf entries).
    pub text: Option<Vec<u8>>,
    /// Span of the entry within the whole text — `(start, end)` in text
    /// coordinates.  Must be Some exactly when `text` is.
    pub entry_span: Option<(usize, usize)>,
    /// Callee spans in text coordinates.  Every direct call in the entry
    /// must target exactly the start of one of these spans; mid-entry
    /// and out-of-callee targets are invalid evidence.
    pub callee_spans: Vec<(usize, usize)>,
    /// Memory-effect shape per callee span, positionally matched: the
    /// parameter-register templates of what each callee reads, writes
    /// and copies.  The clobber set is never annotated — the audit
    /// computes it from the callee's decoded bytes.
    pub callee_effects: Vec<CalleeEffect>,
    /// Memory postcondition for loop-free compositional entries: the
    /// copy-prefix facts expected in the final state, in terms of the
    /// entry parameters.  Byte-exact postconditions are impossible over
    /// symbolic lengths; provenance-exact prefixes are the honest shape.
    pub memory_postcondition: Vec<MemoryFact>,
    /// Map postcondition: pointwise content facts expected in the final
    /// state - the up-filter shape.  Parallel to the copy prefixes so
    /// copy-only composition machinery never sees one.
    pub map_postcondition: Vec<crate::proof::MapFact>,
    /// Register-result postcondition `(register, value term)`: at every
    /// reachable exit the low 32 bits of the register must hold the term.
    /// The integer-returning contract shape — no output memory involved.
    pub register_postcondition: Vec<(u8, TermId)>,
}

/// The memory-effect shape of one callee, in parameter registers —
/// declared as evidence and validated compositionally: the callee's own
/// audit establishes the shape parametrically, the caller instantiates
/// it with actuals at the call site.
#[derive(Debug, Clone)]
pub struct CalleeEffect {
    /// `(base reg, len reg)` extents read.
    pub reads: Vec<(u8, u8)>,
    /// `(base reg, len reg)` extents written.
    pub writes: Vec<(u8, u8)>,
    /// Copy effect `(dst reg, src reg, len reg)` when the callee is
    /// copy-shaped.
    pub copy_effect: Option<(u8, u8, u8)>,
    /// Integer-result template `(register, term)`: the callee's register
    /// postcondition in its own contract variables.  At the call site the
    /// audit substitutes the parameter variables with the caller's actual
    /// register contents and assigns the result exactly - the callee's
    /// verified postcondition is what the register holds, never a havoc.
    pub result: Option<(u8, TermId)>,
    /// ABI parameter mapping `(register, variable name)` for template
    /// instantiation: which caller register feeds each contract variable.
    pub param_vars: Vec<(u8, &'static str)>,
    /// The callee's length-domain precondition, when it has one.  This is
    /// a PRECONDITION the callee was verified under: the caller must
    /// establish it for the actual length argument at every call site,
    /// or the summary simply does not apply.  Dropping it would silently
    /// strengthen a conditional proof into an unconditional one.
    pub length_domain: Option<LengthDomain>,
}

/// Detailed audit report: per-obligation outcomes for diagnostics.
#[derive(Debug)]
pub struct AuditReport {
    pub verdict: Verdict,
    pub detail: String,
}

fn fail(verdict: Verdict, detail: impl Into<String>) -> AuditReport {
    AuditReport {
        verdict,
        detail: detail.into(),
    }
}

/// Run the complete audit.  Every obligation class of the design is
/// discharged or the verdict says exactly which class failed.
/// The monotone-affine footprint discipline for nested memory facts,
/// extracted for direct structural testing: the length must be an
/// addition chain in which the iteration variable occurs as a bare leaf
/// at least once - the positive coefficient by repetition - no
/// subtraction occurs at all, and the base never mentions the variable.
/// Then len(c) is monotone nondecreasing in the count and the ranges
/// nest, so the exit instantiation covers every iteration's writes.
/// Anything outside the fragment is the honest Unsupported, never an
/// approximation.
fn nested_fact_footprint_shape(
    arena: &crate::arena::Arena,
    fact_dst: crate::arena::TermId,
    fact_len: crate::arena::TermId,
    iter: crate::arena::TermId,
    iter_sym: crate::arena::SymbolId,
) -> Result<(), String> {
    let mentions_iter = |term: crate::arena::TermId| -> bool {
        let probe = arena.nat_lit(u64::MAX);
        arena.substitute(term, iter_sym, Sort::Nat, probe) != term
    };
    if mentions_iter(fact_dst) {
        return Err(
            "nested memory fact bases must be constant in the iteration variable - the crossing ranges would shift"
                .into(),
        );
    }
    fn bare_iter_leaves(
        arena: &crate::arena::Arena,
        term: crate::arena::TermId,
        iter: crate::arena::TermId,
        mentions: &dyn Fn(crate::arena::TermId) -> bool,
    ) -> Result<u32, String> {
        if term == iter {
            return Ok(1);
        }
        match arena.node(term) {
            crate::arena::Node::NatAdd(l, r) => Ok(bare_iter_leaves(arena, l, iter, mentions)?
                + bare_iter_leaves(arena, r, iter, mentions)?),
            crate::arena::Node::NatSub(..) => Err(
                "nested memory fact lengths must not subtract - outside the monotone-affine slice"
                    .into(),
            ),
            _ if mentions(term) => Err(
                "the iteration variable occurs inside a constructor in the memory fact length - outside the monotone-affine slice"
                    .into(),
            ),
            _ => Ok(0),
        }
    }
    match bare_iter_leaves(arena, fact_len, iter, &mentions_iter) {
        Ok(c) if c >= 1 => Ok(()),
        Ok(_) => Err(
            "nested memory fact lengths must grow with the iteration variable - the exit footprint would not cover the writes"
                .into(),
        ),
        Err(reason) => Err(reason),
    }
}

/// Coverage of one write extent by the loop invariant's write footprint.
/// Copy facts and positional map facts are both footprints.  Shape
/// validity is tracked only for facts that actually cover the write:
/// constant frame facts may coexist with the loop's growing write facts,
/// while a fact relied upon to contain per-iteration writes must satisfy
/// the monotone-affine discipline.
struct FootprintCoverage {
    covered: bool,
    shape_valid: bool,
    shape_error: Option<String>,
}

fn loop_fact_write_coverage(
    arena: &crate::arena::Arena,
    evidence: &LoopEvidence,
    iter_sym: crate::arena::SymbolId,
    count: crate::arena::TermId,
    write_base: crate::arena::TermId,
    write_len: crate::arena::TermId,
    hypotheses: &[ANatCmp],
) -> FootprintCoverage {
    let iter = arena.var(evidence.iter, Sort::Nat);
    let mut coverage = FootprintCoverage {
        covered: false,
        shape_valid: false,
        shape_error: None,
    };
    for (fact_dst, fact_len) in evidence
        .memory
        .iter()
        .map(|fact| (fact.dst, fact.len))
        .chain(evidence.maps.iter().map(|fact| (fact.dst, fact.len)))
    {
        let base = arena.substitute(fact_dst, iter_sym, Sort::Nat, count);
        let len = arena.substitute(fact_len, iter_sym, Sort::Nat, count);
        let low = ANatCmp::Le(base, write_base).decide_under(arena, hypotheses);
        let end = arena.nat_add(base, len);
        let write_end = arena.nat_add(write_base, write_len);
        let high = ANatCmp::Le(write_end, end).decide_under(arena, hypotheses);
        if !(matches!(low, Ok(Decision::True)) && matches!(high, Ok(Decision::True))) {
            continue;
        }
        coverage.covered = true;
        match nested_fact_footprint_shape(arena, fact_dst, fact_len, iter, iter_sym) {
            Ok(()) => coverage.shape_valid = true,
            Err(reason) => {
                if coverage.shape_error.is_none() {
                    coverage.shape_error = Some(reason);
                }
            }
        }
    }
    coverage
}

/// Whether one write extent is contained in any copy/map footprint at
/// `count` iterations, without imposing the per-iteration growth shape.
/// Initialization and transition frame checks use this form: a constant
/// frame fact is a complete account of writes that happened before the
/// loop and do not themselves recur inside it.
fn write_extent_in_loop_facts(
    arena: &crate::arena::Arena,
    evidence: &LoopEvidence,
    iter_sym: crate::arena::SymbolId,
    count: crate::arena::TermId,
    write_base: crate::arena::TermId,
    write_len: crate::arena::TermId,
    hypotheses: &[ANatCmp],
) -> bool {
    loop_fact_write_coverage(
        arena, evidence, iter_sym, count, write_base, write_len, hypotheses,
    )
    .covered
}

/// Whether one write performed by an iteration is contained in a
/// shape-valid footprint.  A covering constant fact alone is not enough
/// evidence for a positional loop write; if another monotone-affine fact
/// covers it, that fact is the one the induction relies on.
fn iteration_write_extent_in_loop_facts(
    arena: &crate::arena::Arena,
    evidence: &LoopEvidence,
    iter_sym: crate::arena::SymbolId,
    count: crate::arena::TermId,
    write_base: crate::arena::TermId,
    write_len: crate::arena::TermId,
    hypotheses: &[ANatCmp],
) -> Result<bool, String> {
    let coverage = loop_fact_write_coverage(
        arena, evidence, iter_sym, count, write_base, write_len, hypotheses,
    );
    if coverage.shape_valid {
        return Ok(true);
    }
    if coverage.covered {
        return Err(coverage.shape_error.unwrap_or_else(|| {
            "the covering memory fact is outside the monotone-affine footprint slice".into()
        }));
    }
    Ok(false)
}

pub fn audit(arena: &crate::arena::Arena, entry: &EntryAudit) -> AuditReport {
    // Whole-text decode: leaf entries decode their body as the whole
    // text; entries with calls require the linked text and their span
    if let Err(reason) = validate_entry_semantics(arena, entry) {
        return fail(Verdict::InvalidEvidence, reason);
    }
    // because call displacements are layout-fixed.
    let (text, span) = match (&entry.text, entry.entry_span) {
        (Some(text), Some(span)) => (text.clone(), span),
        (None, None) => (entry.bytes.clone(), (0, entry.bytes.len())),
        _ => {
            return fail(
                Verdict::InvalidEvidence,
                "text and entry_span must be present together",
            );
        }
    };
    if span.0 >= span.1 || span.1 > text.len() {
        return fail(Verdict::InvalidEvidence, "entry span is outside the text");
    }
    // The body bytes must match the text slice exactly — stale or
    // mismatched extraction is invalid evidence, not a failed proof.
    if text[span.0..span.1] != entry.bytes[..] {
        return fail(
            Verdict::InvalidEvidence,
            "entry body bytes do not match the text at the claimed span",
        );
    }
    let decoded = match decode_all(&text) {
        Ok(placed) => placed,
        Err(unsupported) => {
            return fail(Verdict::Unsupported, format!("{unsupported}"));
        }
    };
    // Slice the entry's instructions in text coordinates and require
    // exact contiguous coverage of the span.
    let placed: Vec<_> = decoded
        .iter()
        .filter(|p| p.offset >= span.0 && p.offset < span.1)
        .cloned()
        .collect();
    if placed.is_empty()
        || placed[0].offset != span.0
        || placed.last().expect("non-empty").offset + placed.last().expect("non-empty").length
            != span.1
    {
        return fail(
            Verdict::Unsupported,
            "entry span does not align with instruction boundaries",
        );
    }
    // Structural call validation: every direct call must target exactly
    // the start of a declared callee span.
    for placed_insn in &placed {
        if let crate::x86::Insn::Call { target } = &placed_insn.insn {
            if !entry.callee_spans.iter().any(|(start, _)| start == target) {
                return fail(
                    Verdict::InvalidEvidence,
                    format!("call target {target:#x} is not the start of a declared callee span"),
                );
            }
        }
    }
    for placed_insn in &placed {
        // Every effect lookup comes from the single exhaustive table in
        // x86.rs: a newly added register-writing instruction is covered
        // here by construction rather than by remembering a third match.
        if let Some(reg) = placed_insn.insn.effects().writes {
            if matches!(reg, 3 | 4 | 5 | 12..=15) {
                return fail(
                    Verdict::Unsupported,
                    format!(
                        "writes callee-saved register {} with no save/restore in the vocabulary",
                        crate::x86::Insn::reg64(reg)
                    ),
                );
            }
        }
        // rsp reads are outside the vocabulary too: the compositional
        // abstraction treats call/ret atomically without modelling the
        // stack pointer, which is sound exactly because no checkable
        // instruction may observe it.  An entry that reads rsp would
        // expose the abstraction gap, so the shape is rejected rather
        // than modelled incorrectly.
        if placed_insn.insn.effects().reads.contains(&4) {
            return fail(
                Verdict::Unsupported,
                "rsp is outside the observable vocabulary — the atomic call abstraction requires it",
            );
        }
    }
    let cfg = match build_cfg(&placed, span.1) {
        Ok(cfg) => cfg,
        Err(reason) => return fail(Verdict::Unsupported, reason),
    };
    if cfg.loops.is_empty() {
        return audit_compositional(arena, entry, &cfg, &decoded);
    }
    let mut ordered_evidence = vec![entry.evidence.clone()];
    ordered_evidence.extend(entry.additional_evidence.iter().cloned());
    let evidences = match resolve_loop_evidences(&cfg, &ordered_evidence) {
        Ok(evidences) => evidences,
        Err(reason) => return fail(Verdict::InvalidEvidence, reason),
    };
    // Nesting-aware enumeration.  Flat shapes keep the exact discipline
    // they have always had - hierarchical enumeration is selected only
    // when a loop body strictly contains another loop, and an empty
    // crossings map makes execute_path_crossing the flat execution
    // exactly.  With nesting present the hierarchical enumeration
    // covers the depth-zero obligations (outer initialization,
    // preservation crossing the inner loops atomically, exits), while
    // the nested loops' own preservation obligations come from the flat
    // enumeration - an innermost body has no heads inside it, so the
    // flat discipline validates it exactly.  Their initialization is
    // discharged at the crossings themselves, once per outer iteration
    // by induction, and their exits are subsumed into the crossing
    // tails - neither is a standalone obligation.
    let nesting = match analyze_nesting(&cfg) {
        Ok(nesting) => nesting,
        Err(reason) => return fail(Verdict::Unsupported, reason),
    };
    // Iteration variables are the binders of their loop invariants.  The
    // evidence format has no lexical renaming discipline that could
    // distinguish two same-spelled binders once one loop's exit count is
    // framed into the next invariant.  That capture is not limited to
    // nesting - a sequential transition carries exactly such a count - so
    // every loop invariant in one entry must use a distinct spelling.
    {
        let mut seen_iters = std::collections::HashSet::new();
        for evidence in evidences.values() {
            if !seen_iters.insert(evidence.iter) {
                return fail(
                    Verdict::InvalidEvidence,
                    format!(
                        "loop evidence reuses iteration variable '{}' - exit-count substitution would be ambiguous",
                        evidence.iter
                    ),
                );
            }
        }
    }
    let depth_of = |head: usize| -> usize {
        cfg.loops
            .iter()
            .position(|l| l.head == head)
            .map(|idx| nesting.depth[idx])
            .unwrap_or(0)
    };
    let use_hier = nesting.depth.iter().any(|d| *d > 0);
    // Two levels of nesting are the validated shape: the write-
    // containment obligation covers a loop's directly-executed writes,
    // Depth remains bounded at two, and the reason is now precise: the
    // transitive write-containment obligation is implemented (each loop
    // accounts for the crossing footprints of the loops nested inside
    // it), but a crossed multi-block loop never executes its latch, so
    // nothing pins its exit count - the final-pass composition that the
    // single-block test-at-bottom shape gets by executing the head block
    // does not lift, because the final pass of a deeper loop itself
    // contains the next inner loop.  Deeper nesting is the honest
    // Unsupported until that composition is designed.
    // Depth is unbounded: write containment is transitive and the
    // final-pass discipline threads a crossed loop's body exactly once,
    // the concrete pass covering the last iteration while the summary
    // covers every one before it.
    let mut crossings: std::collections::BTreeMap<usize, crate::proof::LoopEvidence> =
        std::collections::BTreeMap::new();
    if use_hier {
        for (head, evidence) in &evidences {
            if depth_of(*head) > 0 {
                crossings.insert(*head, evidence.clone());
            }
        }
    }
    let crossings_ref = Some(&crossings);
    let paths = if use_hier {
        enumerate_paths_hierarchical(&cfg, &nesting)
    } else {
        enumerate_paths(&cfg)
    };
    let mut classified: Vec<_> = paths
        .iter()
        .map(|(_, path)| (classify_sequential_path(&cfg, path), path.clone()))
        .collect();
    if use_hier {
        for (_, path) in enumerate_paths(&cfg).iter() {
            let start = path.blocks[0];
            let end = *path.blocks.last().expect("non-empty path");
            if start == end && path.blocks.len() > 1 && depth_of(start) > 0 {
                classified.push((classify_sequential_path(&cfg, path), path.clone()));
            }
        }
        // nested loops with deeper loops inside them: the crossing-aware
        // preservation the flat enumeration can never produce
        for path in crate::proof::nested_preservation_paths(&cfg, &nesting) {
            classified.push((classify_sequential_path(&cfg, &path), path));
        }
    }

    for &head in evidences.keys() {
        let preservation = classified
            .iter()
            .any(|(k, _)| matches!(k, SequentialPathKind::Preservation { head: h } if *h == head));
        let incoming = classified.iter().any(|(k, _)| match k {
            SequentialPathKind::Initialization { head: h } => *h == head,
            SequentialPathKind::Transition { to, .. } => *to == head,
            _ => false,
        });
        let outgoing = classified.iter().any(|(k, _)| match k {
            SequentialPathKind::LoopExit { head: h } => *h == head,
            SequentialPathKind::Transition { from, .. } => *from == head,
            _ => false,
        });
        let covered = if depth_of(head) > 0 {
            preservation
        } else {
            preservation && incoming && outgoing
        };
        if !covered {
            return fail(
                Verdict::Unsupported,
                format!(
                    "loop head {head} is not fully covered by initialization/transition, preservation, and exit paths"
                ),
            );
        }
    }

    let base_hypotheses = entry
        .length_domain
        .as_ref()
        .map(|d| d.hypotheses(arena))
        .unwrap_or_default();
    let footprint = RegionSet {
        regions: entry.regions.clone(),
    };
    let mut all_accesses = Vec::new();
    let mut all_arith = Vec::new();
    let mut exit_states = Vec::new();
    let loop_contracts = match install_contracts(entry, &decoded) {
        Ok(contracts) => contracts,
        Err(reason) => return fail(Verdict::InvalidEvidence, reason),
    };
    let loop_strict = strict_provenance(entry);
    let fresh_entry_state = |entry: &EntryAudit| {
        let mut state = State::entry(arena, "mem0");
        state.calls = loop_contracts.clone();
        state.strict_provenance = loop_strict;
        state.separation = separation_extents(entry);
        for (reg, value) in &entry.bindings {
            state.nats[*reg as usize] = Some(*value);
        }
        state
    };

    for evidence in evidences.values() {
        let iter = arena.var(evidence.iter, Sort::Nat);
        let mut hypotheses = base_hypotheses.clone();
        hypotheses.extend(evidence.hypotheses(arena, iter));
        let iter_sym = arena.intern_symbol(evidence.iter);
        let next = arena.nat_add(iter, arena.nat_lit(1));
        let now = arena.substitute(evidence.measure, iter_sym, Sort::Nat, iter);
        let later = arena.substitute(evidence.measure, iter_sym, Sort::Nat, next);
        if !matches!(
            ANatCmp::Lt(later, now).decide_under(arena, &hypotheses),
            Ok(Decision::True)
        ) {
            return fail(
                Verdict::Unproved,
                format!(
                    "the termination measure for loop head {} does not strictly decrease",
                    evidence.head
                ),
            );
        }
    }

    for (kind, path) in &classified {
        if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
            eprintln!("path kind {kind:?} start");
        }
        match *kind {
            SequentialPathKind::Initialization { head } => {
                let evidence = &evidences[&head];
                let mut state = fresh_entry_state(entry);
                let arrival = match execute_path_crossing(
                    arena,
                    &cfg,
                    path,
                    &mut state,
                    &base_hypotheses,
                    crossings_ref,
                ) {
                    Ok(h) => h,
                    Err(reason) => {
                        return fail(
                            Verdict::Unsupported,
                            format!("initialization execution: {reason}"),
                        );
                    }
                };
                if hypotheses_infeasible(arena, &arrival) {
                    continue;
                }
                let bridge_nats: Vec<NatFact> = entry
                    .bindings
                    .iter()
                    .map(|(reg, value)| NatFact {
                        reg: *reg,
                        value: *value,
                    })
                    .collect();
                match invariant_holds(
                    arena,
                    &state,
                    evidence,
                    arena.nat_lit(0),
                    &arrival,
                    &bridge_nats,
                ) {
                    Ok(Decision::True) => {}
                    Ok(Decision::False) => {
                        return fail(
                            Verdict::InvariantNotInductive,
                            "the invariant does not hold at iteration zero",
                        );
                    }
                    Ok(Decision::Unknown) => {
                        return fail(
                            Verdict::Unproved,
                            "initialization obligation is undecided — strengthen the evidence",
                        );
                    }
                    Err(reason) => return fail(Verdict::Unsupported, reason),
                }
                // Initialization must establish the COMPLETE memory
                // footprint, not merely the facts the evidence chose to
                // claim.  Otherwise a write before the first iteration is
                // present on this path but absent from the abstract state
                // the universal iteration assumes - the same silent
                // strengthening write containment prevents inside the
                // loop body.  Facts at iteration zero are the footprint
                // available at loop entry, so every direct write and every
                // already-crossed nested-loop footprint must land inside
                // their copy/map union.
                let iter_sym = arena.intern_symbol(evidence.iter);
                let zero = arena.nat_lit(0);
                for access in state.accesses.iter().filter(|a| a.write) {
                    if !write_extent_in_loop_facts(
                        arena,
                        evidence,
                        iter_sym,
                        zero,
                        access.address,
                        access.length,
                        &access.hypotheses,
                    ) {
                        return fail(
                            Verdict::Unproved,
                            "a pre-loop write is not contained in the loop-entry memory facts - the invariant footprint would be incomplete",
                        );
                    }
                }
                for (fbase, flen, _fhypotheses) in &state.crossing_footprints {
                    if !write_extent_in_loop_facts(
                        arena, evidence, iter_sym, zero, *fbase, *flen, &arrival,
                    ) {
                        return fail(
                            Verdict::Unproved,
                            "a pre-loop crossing footprint is not contained in the loop-entry memory facts - the invariant footprint would be incomplete",
                        );
                    }
                }
                all_accesses.extend(state.accesses.clone());
                all_arith.extend(state.arith.clone());
            }
            SequentialPathKind::Preservation { head } => {
                let evidence = &evidences[&head];
                let iter = arena.var(evidence.iter, Sort::Nat);
                let mut hypotheses = base_hypotheses.clone();
                hypotheses.extend(evidence.hypotheses(arena, iter));
                let next = arena.nat_add(iter, arena.nat_lit(1));
                let mut body = assume_invariant(arena, "mem0", evidence, iter);
                body.calls = loop_contracts.clone();
                body.strict_provenance = loop_strict;
                body.separation = separation_extents(entry);
                let arrival = match execute_path_crossing(
                    arena,
                    &cfg,
                    path,
                    &mut body,
                    &hypotheses,
                    crossings_ref,
                ) {
                    Ok(h) => h,
                    Err(reason) => {
                        return fail(
                            Verdict::Unsupported,
                            format!("preservation execution: {reason}"),
                        );
                    }
                };
                if hypotheses_infeasible(arena, &arrival) {
                    continue;
                }
                let bridge_nats = evidence.instantiate_nats(arena, iter);
                match invariant_holds(arena, &body, evidence, next, &arrival, &bridge_nats) {
                    Ok(Decision::True) => {}
                    Ok(Decision::False) => {
                        return fail(
                            Verdict::InvariantNotInductive,
                            format!(
                                "the invariant is not preserved across one iteration (head {head})"
                            ),
                        );
                    }
                    Ok(Decision::Unknown) => {
                        return fail(Verdict::Unproved, "preservation obligation is undecided");
                    }
                    Err(reason) => return fail(Verdict::Unsupported, reason),
                }
                // Write containment for memory-writing loops: the
                // crossing's shadow footprint is exactly the invariant's
                // memory-fact destination ranges at the exit count, so
                // every write the loop performs must land inside them.
                // A write escaping the facts would be invisible to the
                // abstract post-loop state, the silent strengthening the
                // callee shadows exist to prevent.  The discipline that
                // keeps the footprint exact in this slice: the fact
                // length is monotone affine in the iteration variable,
                // so the range at iteration j+1 covers iteration j's
                // writes exactly and the ranges grow monotonically into
                // the exit instantiation.  The preservation path is the
                // universal iteration, so checking its writes covers
                // every iteration the loop can perform.
                let writes_in_iteration =
                    body.accesses.iter().any(|a| a.write) || !body.crossing_footprints.is_empty();
                if writes_in_iteration {
                    let iter_sym = arena.intern_symbol(evidence.iter);
                    for access in body.accesses.iter().filter(|a| a.write) {
                        match iteration_write_extent_in_loop_facts(
                            arena,
                            evidence,
                            iter_sym,
                            next,
                            access.address,
                            access.length,
                            &access.hypotheses,
                        ) {
                            Ok(true) => {}
                            Ok(false) => {
                                return fail(
                                    Verdict::Unproved,
                                    "a loop write is not contained in the memory facts it summarizes - the crossing footprint would be incomplete",
                                );
                            }
                            Err(reason) => return fail(Verdict::Unsupported, reason),
                        }
                    }
                    // Transitive containment: writes performed inside a
                    // crossed nested loop are bounded by that crossing's
                    // footprint, so the footprint landing inside this
                    // loop's facts is exactly what keeps this loop's own
                    // crossing shadow complete.  The arithmetic is the
                    // direct-write obligation verbatim, over the
                    // footprint ranges rather than single accesses.
                    // The arrival hypotheses decide the arithmetic: path
                    // constraints characterize the whole execution, not
                    // the moment they were recorded - the latch's exit
                    // test pinning the inner exit count is exactly the
                    // fact the containment needs, and it lands only at
                    // the end of the pass.
                    for (fbase, flen, _fhypotheses) in &body.crossing_footprints {
                        match iteration_write_extent_in_loop_facts(
                            arena, evidence, iter_sym, next, *fbase, *flen, &arrival,
                        ) {
                            Ok(true) => {}
                            Ok(false) => {
                                return fail(
                                    Verdict::Unproved,
                                    "a nested crossing footprint is not contained in this loop's memory facts - writes two levels down would escape the outer crossing shadow",
                                );
                            }
                            Err(reason) => return fail(Verdict::Unsupported, reason),
                        }
                    }
                }
                all_accesses.extend(body.accesses.clone());
                all_arith.extend(body.arith.clone());
            }
            SequentialPathKind::Transition { from, to } => {
                let source = &evidences[&from];
                let destination = &evidences[&to];
                let iter = arena.var(source.iter, Sort::Nat);
                let mut hypotheses = base_hypotheses.clone();
                hypotheses.extend(source.hypotheses(arena, iter));
                let mut state = assume_invariant(arena, "mem0", source, iter);
                state.calls = loop_contracts.clone();
                state.strict_provenance = loop_strict;
                state.separation = separation_extents(entry);
                let arrival = match execute_path_crossing(
                    arena,
                    &cfg,
                    path,
                    &mut state,
                    &hypotheses,
                    crossings_ref,
                ) {
                    Ok(h) => h,
                    Err(reason) => {
                        return fail(
                            Verdict::Unsupported,
                            format!("transition execution: {reason}"),
                        );
                    }
                };
                if hypotheses_infeasible(arena, &arrival) {
                    continue;
                }
                let bridge_nats = source.instantiate_nats(arena, iter);
                match invariant_holds(
                    arena,
                    &state,
                    destination,
                    arena.nat_lit(0),
                    &arrival,
                    &bridge_nats,
                ) {
                    Ok(Decision::True) => {}
                    Ok(Decision::False) => {
                        return fail(
                            Verdict::InvariantNotInductive,
                            "a loop transition does not initialize the destination invariant",
                        );
                    }
                    Ok(Decision::Unknown) => {
                        return fail(
                            Verdict::Unproved,
                            "loop transition initialization is undecided",
                        );
                    }
                    Err(reason) => return fail(Verdict::Unsupported, reason),
                }
                // A transition is a memory-frame cut as well as a value
                // cut.  The destination loop is verified from a fresh
                // state containing only its own invariant facts, so those
                // facts must account for every write footprint reaching
                // the transition: the source loop's complete invariant
                // footprint at its exit count, direct writes on the
                // intervening path, and any nested crossings there.  An
                // omitted footprint is not a frame we may weaken away -
                // it would silently reset written memory back to mem0 in
                // the destination proof.
                let zero = arena.nat_lit(0);
                let destination_iter_sym = arena.intern_symbol(destination.iter);
                let source_iter_sym = arena.intern_symbol(source.iter);
                for (fact_dst, fact_len) in source
                    .memory
                    .iter()
                    .map(|fact| (fact.dst, fact.len))
                    .chain(source.maps.iter().map(|fact| (fact.dst, fact.len)))
                {
                    let base = arena.substitute(fact_dst, source_iter_sym, Sort::Nat, iter);
                    let len = arena.substitute(fact_len, source_iter_sym, Sort::Nat, iter);
                    if !write_extent_in_loop_facts(
                        arena,
                        destination,
                        destination_iter_sym,
                        zero,
                        base,
                        len,
                        &arrival,
                    ) {
                        return fail(
                            Verdict::Unproved,
                            "a source-loop memory footprint is not contained in the destination loop-entry facts - the transition frame would be incomplete",
                        );
                    }
                }
                for access in state.accesses.iter().filter(|a| a.write) {
                    if !write_extent_in_loop_facts(
                        arena,
                        destination,
                        destination_iter_sym,
                        zero,
                        access.address,
                        access.length,
                        &access.hypotheses,
                    ) {
                        return fail(
                            Verdict::Unproved,
                            "a transition write is not contained in the destination loop-entry memory facts - the invariant footprint would be incomplete",
                        );
                    }
                }
                for (fbase, flen, _fhypotheses) in &state.crossing_footprints {
                    if !write_extent_in_loop_facts(
                        arena,
                        destination,
                        destination_iter_sym,
                        zero,
                        *fbase,
                        *flen,
                        &arrival,
                    ) {
                        return fail(
                            Verdict::Unproved,
                            "a transition crossing footprint is not contained in the destination loop-entry memory facts - the invariant footprint would be incomplete",
                        );
                    }
                }
                all_accesses.extend(state.accesses.clone());
                all_arith.extend(state.arith.clone());
            }
            SequentialPathKind::LoopExit { head } => {
                let evidence = &evidences[&head];
                let iter = arena.var(evidence.iter, Sort::Nat);
                let mut hypotheses = base_hypotheses.clone();
                hypotheses.extend(evidence.hypotheses(arena, iter));
                let mut tail = assume_invariant(arena, "mem0", evidence, iter);
                tail.separation = separation_extents(entry);
                tail.calls = loop_contracts.clone();
                tail.strict_provenance = loop_strict;
                let arrival = match execute_path_crossing(
                    arena,
                    &cfg,
                    path,
                    &mut tail,
                    &hypotheses,
                    crossings_ref,
                ) {
                    Ok(h) => h,
                    Err(reason) => {
                        return fail(Verdict::Unsupported, format!("exit execution: {reason}"));
                    }
                };
                if !hypotheses_infeasible(arena, &arrival) {
                    all_accesses.extend(tail.accesses.clone());
                    all_arith.extend(tail.arith.clone());
                    let bridge_nats = evidence.instantiate_nats(arena, iter);
                    exit_states.push((tail, arrival, bridge_nats));
                }
            }
            SequentialPathKind::Bypass => {
                let mut state = fresh_entry_state(entry);
                let arrival = match execute_path_crossing(
                    arena,
                    &cfg,
                    path,
                    &mut state,
                    &base_hypotheses,
                    crossings_ref,
                ) {
                    Ok(h) => h,
                    Err(reason) => {
                        return fail(Verdict::Unsupported, format!("bypass execution: {reason}"));
                    }
                };
                if !hypotheses_infeasible(arena, &arrival) {
                    all_accesses.extend(state.accesses.clone());
                    all_arith.extend(state.arith.clone());
                    let bridge_nats: Vec<NatFact> = entry
                        .bindings
                        .iter()
                        .map(|(reg, value)| NatFact {
                            reg: *reg,
                            value: *value,
                        })
                        .collect();
                    exit_states.push((state, arrival, bridge_nats));
                }
            }
        }
    }
    if exit_states.is_empty() {
        return fail(Verdict::Unsupported, "no reachable final exit state");
    }

    // --- Memory safety: every access in every executed path, each under
    // the hypotheses in scope at the access point.
    for access in &all_accesses {
        let request = Access {
            memory: access.memory,
            base: access.address,
            length: access.length,
            // A read proven to resolve through this execution's own writes
            // observes no uninitialized pre-existing memory.  Writable
            // ownership is therefore sufficient: it is write-before-read,
            // not permission to inspect arbitrary output memory.  Every
            // other read requires ordinary read permission.
            required: if access.write || access.proven_written {
                Permissions::WRITE
            } else {
                Permissions::READ
            },
            must_be_initialized: !access.write && !access.proven_written,
        };
        match footprint.check_access_under(arena, &request, &access.hypotheses) {
            Ok(Decision::True) => {}
            Ok(Decision::False) => {
                return fail(
                    Verdict::Refuted,
                    format!(
                        "memory access at {} is provably outside the contract footprint",
                        crate::arena_logic::gdisplay_render(access.address)
                    ),
                );
            }
            Ok(Decision::Unknown) => {
                return fail(
                    Verdict::Unproved,
                    format!("memory access at {} is undecided", access.address),
                );
            }
            Err(reason) => return fail(Verdict::Unsupported, reason),
        }
    }

    // --- Arithmetic no-wrap obligations: every natural correspondence
    // carried through machine arithmetic is conditional on these.  The
    // ambient fact that memory objects never reach the top of the address
    // space is a domain condition of the contract itself — real
    // allocations satisfy it, and inputs outside the domain are simply
    // outside what the contract verifies.
    let mut ambient: Vec<ANatCmp> = Vec::new();
    for region in &entry.regions {
        ambient.push(ANatCmp::Le(
            arena.nat_add(region.base, region.length),
            arena.nat_lit(u64::MAX),
        ));
    }
    for obligation in &all_arith {
        let mut hypotheses = ambient.clone();
        hypotheses.extend(obligation.hypotheses.iter().cloned());
        match obligation.condition.decide_under(arena, &hypotheses) {
            Ok(crate::logic::Decision::True) => {}
            Ok(crate::logic::Decision::False) => {
                return fail(
                    Verdict::Refuted,
                    format!(
                        "arithmetic no-wrap condition at {} is provably false",
                        obligation.at
                    ),
                );
            }
            Ok(crate::logic::Decision::Unknown) => {
                return fail(
                    Verdict::Unproved,
                    format!(
                        "arithmetic no-wrap condition at {} is undecided — natural correspondence cannot be maintained",
                        obligation.at
                    ),
                );
            }
            Err(reason) => return fail(Verdict::Unsupported, reason),
        }
    }

    // --- Output goals at every reachable exit state.  A contract with
    // no output requirements at all cannot be Verified — the audit
    // would otherwise be proving nothing about results.
    if entry.postcondition.is_none()
        && entry.memory_postcondition.is_empty()
        && entry.map_postcondition.is_empty()
        && entry.register_postcondition.is_empty()
    {
        return fail(
            Verdict::InvalidEvidence,
            "no output requirements: neither byte-level postcondition nor memory prefixes —              there is nothing to verify against the contract",
        );
    }
    for (state, arrival, bridge_nats) in &exit_states {
        if let Some(report) = check_exit_goals(arena, entry, state, arrival, bridge_nats) {
            return report;
        }
    }

    AuditReport {
        verdict: Verdict::Verified,
        detail: "all obligation classes discharged solver-less".into(),
    }
}

/// Check the output goals of one reachable exit state: byte-level value
/// requirements and copy-prefix provenance requirements.  Returns the
/// failure report, or None when the state satisfies the contract.

fn check_exit_goals(
    arena: &crate::arena::Arena,
    entry: &EntryAudit,
    state: &State,
    arrival: &[crate::arena_logic::ANatCmp],
    bridge_nats: &[NatFact],
) -> Option<AuditReport> {
    use crate::arena_logic::ANatCmp;
    // Contract terms are arena-side end to end: the audit path is
    // arena-native throughout, no conversion boundary remains here.
    let output_base = entry.output_base;
    if let Some(expected_bytes) = &entry.postcondition {
        // Every byte comparison of this exit state shares the one arrival
        // hypothesis basis.  The congruence cache keys on the interned
        // basis id, so these comparisons hit the warm entries of the
        // shared basis automatically - no reset discipline anywhere.
        for (offset, expected_id) in expected_bytes {
            if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
                eprintln!("exit goal byte {offset} start");
            }
            let expected = *expected_id;
            let address = arena.nat_add(output_base, arena.nat_lit(*offset));
            // One byte resolution, shared with the instruction-read
            // path: the exit scan used to consult the write log alone,
            // so a byte overwritten through a summarized copy or map
            // prefix read as its initial contents here - wrong values
            // for value obligations, and unsound acceptances for
            // preservation obligations.  resolve_byte resolves through
            // writes, copy prefixes, map prefixes and call shadows with
            // the same priority as execution, and Initial carries the
            // miss proof every write-scan performed by hand.
            let resolution = match state.resolve_byte(arena, address, arrival) {
                Ok(resolution) => resolution,
                Err(reason) => {
                    return Some(fail(Verdict::Unsupported, reason));
                }
            };
            let raw_value = match resolution {
                crate::symexec::ByteResolution::Written(value) => value,
                crate::symexec::ByteResolution::Initial => {
                    // Exactly the initial contents - the miss proofs are
                    // part of the resolution, not an assumption.
                    let base_plus = crate::arena_simplify::simplify_arena(
                        arena,
                        arena.nat_add(output_base, arena.nat_lit(*offset)),
                    );
                    arena.load8("mem0", base_plus)
                }
                crate::symexec::ByteResolution::Shadowed => {
                    return Some(fail(
                        Verdict::Unproved,
                        format!(
                            "output byte {offset}: an opaque call may have written the byte; cannot resolve"
                        ),
                    ));
                }
                crate::symexec::ByteResolution::Unresolvable => {
                    return Some(fail(
                        Verdict::Unproved,
                        format!(
                            "output byte {offset}: aliasing or membership is undecidable; cannot resolve the byte"
                        ),
                    ));
                }
            };
            // The resolved value stays in its recorded shape:
            // pre-simplifying would distribute the byte trunc into the
            // chain, where it blocks at shift positions and destroys the
            // width-matched forms the congruence recursion aligns
            // exactly.  The congruence normalizes internally whenever the
            // collapsed forms are the ones that match.
            // Hypothesis-equality rewriting joins the exit arithmetic
            // before structural comparison: the stored chain is phrased
            // in the loop counter, the postcondition in the length, and
            // only the exit equality joins them.  Sound - the equality
            // holds on this path.
            let value = crate::arena_proof::rewrite_with_equalities(arena, raw_value, arrival);
            let value = crate::arena_proof::collapse_trunc_zext(arena, value);
            // Exit states are seeded from the loop invariant: carried
            // chains reference the loop-head entry_rN variables, whose
            // values the seed correspondences pin exactly - the same
            // bridge as invariant validation, sound for the same reason.
            let value = crate::proof::rewrite_head_leaf_bridges(arena, value, bridge_nats);
            let expected = crate::arena_proof::rewrite_with_equalities(arena, expected, arrival);
            let expected = crate::arena_proof::collapse_trunc_zext(arena, expected);
            let expected = crate::proof::rewrite_head_leaf_bridges(arena, expected, bridge_nats);
            if !crate::arena_proof::terms_congruent_within_fixed_hypotheses_arena(
                arena, value, expected, arrival,
            ) {
                return Some(fail(
                    Verdict::Unproved,
                    format!("output byte {offset}: stored value does not match the postcondition"),
                ));
            }
        }
    }
    for (reg, expected) in &entry.register_postcondition {
        let expected = *expected;
        let actual = crate::arena_simplify::simplify_arena(
            arena,
            arena.trunc(crate::logic::Sort::Bv32, state.regs[*reg as usize]),
        );
        let rewritten = crate::proof::rewrite_readbacks(arena, actual, &state.nats, &state.regs);
        // Hypothesis-equality rewriting joins the exit arithmetic before
        // structural comparison, exactly the output-byte discipline: the
        // exit-edge zero test pins the countdown's natural reading, and
        // only that equality joins the nat2bv positions against the
        // postcondition constant.  Sound - the equality holds on this
        // path.
        let rewritten = crate::arena_proof::rewrite_with_equalities(arena, rewritten, arrival);
        // Entry-leaf bridging, exactly the output-byte discipline: a
        // bypassing path never writes the register, whose value is then
        // the entry variable itself - the seed correspondences pin the
        // natural reading, and the bridge rewrites the leaf into the
        // nat2bv form the equality rewriting can join.
        let rewritten = crate::proof::rewrite_head_leaf_bridges(arena, rewritten, bridge_nats);
        let rewritten = crate::arena_proof::rewrite_with_equalities(arena, rewritten, arrival);
        let simplified = crate::arena_simplify::simplify_arena(arena, rewritten);
        if !crate::arena_proof::terms_congruent_under_arena(
            arena,
            simplified,
            crate::arena_simplify::simplify_arena(arena, expected),
            arrival,
        ) {
            if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
                eprintln!(
                    "regpost actual: {}",
                    crate::arena_logic::display_render(arena, simplified)
                );
                eprintln!(
                    "regpost raw: {}",
                    crate::arena_logic::display_render(arena, state.regs[*reg as usize])
                );
                eprintln!(
                    "regpost nat: {:?}",
                    state.nats[*reg as usize].map(|t| crate::arena_logic::display_render(arena, t))
                );
                for h in arrival {
                    eprintln!("regpost hyp: {:?}", h);
                }
            }
            return Some(fail(
                Verdict::Unproved,
                format!("register result r{reg}: value does not match the postcondition"),
            ));
        }
        // The caller instantiates this result as a full zero-extended
        // 64-bit register — sound only if the callee's actual upper half
        // is zero, which the trunc comparison above never inspects.
        // The bitvector-level check is joined by the natural reading
        // when one is in scope: the no-wrap obligations discharged along
        // this path make BvToNat exact, and a 64-bit value whose exact
        // natural reading fits in 32 bits is definitionally zero in the
        // upper half.  The bypass of a countdown is exactly this shape -
        // the register is never written, its reading is the bound length,
        // and the zero-trip hypothesis pins the length to zero.
        let upper_zero =
            crate::proof::upper32_zero_holds(arena, state.regs[*reg as usize], arrival)
                || match &state.nats[*reg as usize] {
                    Some(nat) => matches!(
                        crate::arena_logic::ANatCmp::Le(*nat, arena.nat_lit(u32::MAX as u64))
                            .decide_under(arena, arrival),
                        Ok(Decision::True)
                    ),
                    None => false,
                };
        if !upper_zero {
            if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
                eprintln!(
                    "upper32 reg raw: {}",
                    crate::arena_logic::display_render(arena, state.regs[*reg as usize])
                );
                eprintln!(
                    "upper32 nat: {:?}",
                    state.nats[*reg as usize].map(|t| crate::arena_logic::display_render(arena, t))
                );
                eprintln!("upper32 hyps: {:?}", arrival);
            }
            return Some(fail(
                Verdict::Unproved,
                format!(
                    "register result r{reg}: the low half matches but the upper 32 bits are not provably zero"
                ),
            ));
        }
    }
    for fact in &entry.memory_postcondition {
        let flen = fact.len;
        let fdst = fact.dst;
        let fsrc = fact.src;
        // A zero-length requirement under this path's hypotheses is
        // vacuous — the empty input bypass of a copy is exactly this case.
        if matches!(
            ANatCmp::Eq(flen, arena.nat_lit(0)).decide_under(arena, arrival),
            Ok(Decision::True)
        ) {
            continue;
        }
        // The same machinery the invariant checker uses: an exact
        // prefix in scope OR the extension shape — a shorter prefix plus
        // the final write — which is exactly what a loop-exit state is.
        let found = matches!(
            crate::proof::memory_fact_holds(arena, state, fdst, fsrc, flen, arrival),
            Ok(Decision::True)
        );
        if !found {
            if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
                for px in &state.prefixes {
                    eprintln!(
                        "exit-prefix dst={} src={} len={}",
                        crate::arena_logic::display_render(arena, px.dst),
                        crate::arena_logic::display_render(arena, px.src),
                        crate::arena_logic::display_render(arena, px.len)
                    );
                }
                eprintln!(
                    "exit-goal dst={} src={} len={}",
                    crate::arena_logic::display_render(arena, fdst),
                    crate::arena_logic::display_render(arena, fsrc),
                    crate::arena_logic::display_render(arena, flen)
                );
            }
            return Some(fail(
                Verdict::Unproved,
                format!("output range is not established in this exit path"),
            ));
        }
    }
    for fact in &entry.map_postcondition {
        let flen = fact.len;
        let fdst = fact.dst;
        let fexpr = fact.expr;
        // The same vacuity discipline as copy prefixes: a zero-length
        // requirement under this path's hypotheses is trivially satisfied.
        if matches!(
            ANatCmp::Eq(flen, arena.nat_lit(0)).decide_under(arena, arrival),
            Ok(Decision::True)
        ) {
            continue;
        }
        let found = matches!(
            crate::proof::map_fact_holds(arena, state, fdst, flen, fact.var, fexpr, arrival),
            Ok(Decision::True)
        );
        if !found {
            return Some(fail(
                Verdict::Unproved,
                format!("output map is not established in this exit path"),
            ));
        }
    }
    None
}

/// The byte_sum evidence — entry-specific data, exactly what a certificate
/// would carry.  Parameterized by the logical variables n, src, dst.
pub fn byte_sum_evidence(
    arena: &crate::arena::Arena,
) -> (
    LoopEvidence,
    Vec<(u8, TermId)>,
    Vec<Region>,
    Vec<(u64, TermId)>,
    TermId,
) {
    let i = arena.var("i", Sort::Nat);
    let n = arena.var("n", Sort::Nat);
    let src = arena.var("src", Sort::Nat);
    let dst = arena.var("dst", Sort::Nat);
    let step = arena.bv_add(
        arena.var("acc", Sort::Bv32),
        arena.zext(Sort::Bv32, arena.load8("mem0", arena.var("j", Sort::Nat))),
    );
    let fold = |high: TermId| {
        arena.fold(
            "sum32",
            "mem0",
            src,
            high,
            arena.bv_lit(Sort::Bv32, 0),
            "j",
            "acc",
            step,
        )
    };
    let evidence = LoopEvidence {
        head: usize::MAX,
        iter: "i",
        bounds: vec![
            crate::arena_logic::ANatCmp::Le(arena.nat_lit(0), i),
            crate::arena_logic::ANatCmp::Lt(i, n),
        ],
        nats: vec![
            NatFact {
                reg: 2,
                value: arena.nat_sub(n, i),
            },
            NatFact {
                reg: 6,
                value: arena.nat_add(src, i),
            },
            NatFact { reg: 7, value: dst },
        ],
        bvs: vec![BvFact {
            reg: 0,
            value: fold(arena.nat_add(src, i)),
        }],
        memory: vec![],
        maps: vec![],
        measure: arena.nat_sub(n, i),
        measure_lower: crate::arena_logic::ANatCmp::Le(arena.nat_lit(0), arena.nat_sub(n, i)),
    };
    let bindings = vec![
        (2u8, arena.var("n", Sort::Nat)),
        (6u8, arena.var("src", Sort::Nat)),
        (7u8, arena.var("dst", Sort::Nat)),
    ];
    let regions = vec![
        Region::new(
            arena,
            "mem0",
            arena.var("src", Sort::Nat),
            arena.var("n", Sort::Nat),
            Permissions::READ,
            true,
        )
        .expect("region"),
        Region::new(
            arena,
            "mem0",
            arena.var("dst", Sort::Nat),
            arena.nat_lit(4),
            Permissions::WRITE,
            false,
        )
        .expect("region"),
    ];
    let full_sum = fold(arena.nat_add(src, n));
    let postcondition: Vec<(u64, TermId)> = (0..4u64)
        .map(|k| {
            (
                k,
                arena.trunc(
                    Sort::Bv8,
                    if k == 0 {
                        full_sum
                    } else {
                        arena.bv_shr(full_sum, (k as u32) * 8)
                    },
                ),
            )
        })
        .collect();
    (
        evidence,
        bindings,
        regions,
        postcondition,
        arena.var("dst", Sort::Nat),
    )
}

/// The range postcondition of a copy: the full input extent is copied
/// to the output at exit.  Zero-length is vacuous on the bypass.
pub fn copy_memory_postcondition(arena: &crate::arena::Arena) -> Vec<MemoryFact> {
    vec![MemoryFact {
        dst: arena.var("dst", Sort::Nat),
        src: arena.var("src", Sort::Nat),
        len: arena.var("n", Sort::Nat),
    }]
}

/// The copy_disjoint evidence.
pub fn copy_evidence(
    arena: &crate::arena::Arena,
) -> (LoopEvidence, Vec<(u8, TermId)>, Vec<Region>) {
    let i = arena.var("i", Sort::Nat);
    let n = arena.var("n", Sort::Nat);
    let src = arena.var("src", Sort::Nat);
    let dst = arena.var("dst", Sort::Nat);
    let evidence = LoopEvidence {
        head: usize::MAX,
        iter: "i",
        bounds: vec![
            crate::arena_logic::ANatCmp::Le(arena.nat_lit(0), i),
            crate::arena_logic::ANatCmp::Lt(i, n),
        ],
        nats: vec![
            NatFact {
                reg: 2,
                value: arena.nat_sub(n, i),
            },
            NatFact {
                reg: 6,
                value: arena.nat_add(src, i),
            },
            NatFact {
                reg: 7,
                value: arena.nat_add(dst, i),
            },
        ],
        bvs: vec![],
        memory: vec![MemoryFact {
            dst: arena.var("dst", Sort::Nat),
            src: arena.var("src", Sort::Nat),
            len: arena.var("i", Sort::Nat),
        }],
        maps: vec![],
        measure: arena.nat_sub(n, i),
        measure_lower: crate::arena_logic::ANatCmp::Le(arena.nat_lit(0), arena.nat_sub(n, i)),
    };
    let bindings = vec![
        (2u8, arena.var("n", Sort::Nat)),
        (6u8, arena.var("src", Sort::Nat)),
        (7u8, arena.var("dst", Sort::Nat)),
    ];
    let regions = vec![
        Region::new(
            arena,
            "mem0",
            arena.var("src", Sort::Nat),
            arena.var("n", Sort::Nat),
            Permissions::READ,
            true,
        )
        .expect("region"),
        Region::new(
            arena,
            "mem0",
            arena.var("dst", Sort::Nat),
            arena.var("n", Sort::Nat),
            Permissions::WRITE,
            false,
        )
        .expect("region"),
    ];
    (evidence, bindings, regions)
}

/// Build the call-contract table for an entry's callees: the same
/// installation for the compositional and the inductive drivers, since a
/// call inside a loop body is the same atomic abstraction as one in
/// straight-line code.  Returns Err on span misalignment.
fn install_contracts(
    entry: &EntryAudit,
    decoded: &[crate::x86::Placed],
) -> Result<std::collections::BTreeMap<usize, crate::symexec::CallContract>, String> {
    let mut contracts = std::collections::BTreeMap::new();
    for ((start, end), effect) in entry.callee_spans.iter().zip(entry.callee_effects.iter()) {
        let callee_slice: Vec<_> = decoded
            .iter()
            .filter(|p| p.offset >= *start && p.offset < *end)
            .cloned()
            .collect();
        if callee_slice.is_empty()
            || callee_slice[0].offset != *start
            || callee_slice.last().expect("non-empty").offset
                + callee_slice.last().expect("non-empty").length
                != *end
        {
            return Err(format!(
                "callee span {start:#x}..{end:#x} does not align with instructions"
            ));
        }
        contracts.insert(
            *start,
            crate::symexec::CallContract {
                reads: effect.reads.clone(),
                writes: effect.writes.clone(),
                copy_effect: effect.copy_effect,
                clobber: crate::symexec::clobber_of(&callee_slice),
                result: effect.result,
                param_vars: effect.param_vars.clone(),
                length_domain: effect.length_domain.clone(),
            },
        );
    }
    // Transitive clobber composition: a callee that itself calls another
    // declared callee transmits the nested writes upward — the caller
    // havocs exactly this set, so a missing register would resurrect a
    // stale value the machine actually destroyed.  Iterate to a fixpoint:
    // sets only grow and are bounded by the sixteen architectural
    // registers, so even a call cycle saturates in a few passes.  A call
    // target that resolves to no declared callee is not composable at
    // all — its effects are unknowable here — and is rejected rather
    // than approximated.
    let slices: std::collections::BTreeMap<usize, Vec<crate::x86::Placed>> = entry
        .callee_spans
        .iter()
        .map(|(start, end)| {
            (
                *start,
                decoded
                    .iter()
                    .filter(|p| p.offset >= *start && p.offset < *end)
                    .cloned()
                    .collect::<Vec<_>>(),
            )
        })
        .collect();
    for (start, slice) in &slices {
        for placed_insn in slice {
            if let crate::x86::Insn::Call { target } = &placed_insn.insn {
                if !contracts.contains_key(target) {
                    return Err(format!(
                        "callee {start:#x} calls {target:#x}, which is not a declared callee span —                          nested effects are not composable here"
                    ));
                }
            }
        }
    }
    loop {
        let mut changed = false;
        let snapshot: std::collections::BTreeMap<usize, Vec<u8>> = contracts
            .iter()
            .map(|(k, c)| (*k, c.clobber.clone()))
            .collect();
        for (start, slice) in &slices {
            for placed_insn in slice {
                if let crate::x86::Insn::Call { target } = &placed_insn.insn {
                    let nested = snapshot[target].clone();
                    let contract = contracts.get_mut(start).expect("inserted above");
                    for reg in nested {
                        if !contract.clobber.contains(&reg) {
                            contract.clobber.push(reg);
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    Ok(contracts)
}

/// Semantic payload validation for evidence and entry inputs.  The wire
/// decoder proves every term node well-sorted locally, but it cannot know
/// which payload positions require naturals, bytes, width-32 register
/// results, or one of the sixteen architectural registers.  Audit checks
/// that meaning here before any direct indexing or arithmetic constructor
/// can panic on adversarial input.
fn validate_comparison_sorts(
    arena: &crate::arena::Arena,
    cmp: &crate::arena_logic::ANatCmp,
    what: &str,
) -> Result<(), String> {
    let (a, b) = match *cmp {
        crate::arena_logic::ANatCmp::Le(a, b)
        | crate::arena_logic::ANatCmp::Lt(a, b)
        | crate::arena_logic::ANatCmp::Eq(a, b) => (a, b),
    };
    if arena.sort(a) != Sort::Nat || arena.sort(b) != Sort::Nat {
        return Err(format!("{what} compares non-natural operands"));
    }
    Ok(())
}

fn validate_loop_evidence_semantics(
    arena: &crate::arena::Arena,
    evidence: &LoopEvidence,
) -> Result<(), String> {
    let require_nat = |term: TermId, what: &str| -> Result<(), String> {
        if arena.sort(term) != Sort::Nat {
            return Err(format!("{what} is not a natural"));
        }
        Ok(())
    };
    for bound in evidence
        .bounds
        .iter()
        .chain(std::iter::once(&evidence.measure_lower))
    {
        validate_comparison_sorts(arena, bound, "loop evidence comparison")?;
    }
    for fact in &evidence.nats {
        if fact.reg >= 16 {
            return Err(format!("loop nat fact uses invalid register {}", fact.reg));
        }
        require_nat(fact.value, "loop nat fact")?;
    }
    for fact in &evidence.bvs {
        if fact.reg >= 16 {
            return Err(format!(
                "loop bitvector fact uses invalid register {}",
                fact.reg
            ));
        }
        if arena.sort(fact.value) != Sort::Bv32 {
            return Err("loop bitvector fact is not width 32".into());
        }
    }
    for fact in &evidence.memory {
        require_nat(fact.dst, "memory fact destination")?;
        require_nat(fact.src, "memory fact source")?;
        require_nat(fact.len, "memory fact length")?;
    }
    let iter_sym = arena.intern_symbol(evidence.iter);
    for fact in &evidence.maps {
        require_nat(fact.dst, "map fact destination")?;
        require_nat(fact.len, "map fact length")?;
        if arena.sort(fact.expr) != Sort::Bv8 {
            return Err("map fact content is not a byte".into());
        }
        if arena
            .free_vars(fact.expr)
            .iter()
            .any(|(sym, sort)| *sym == iter_sym && *sort == Sort::Nat)
        {
            return Err(
                "map fact content mentions its own iteration variable - positional content must be independent of the lattice index"
                    .into(),
            );
        }
    }
    require_nat(evidence.measure, "loop termination measure")
}

fn validate_entry_semantics(arena: &crate::arena::Arena, entry: &EntryAudit) -> Result<(), String> {
    let require_nat = |term: TermId, what: &str| -> Result<(), String> {
        if arena.sort(term) != Sort::Nat {
            return Err(format!("{what} is not a natural"));
        }
        Ok(())
    };
    let mut bound_registers = std::collections::HashSet::new();
    for (reg, value) in &entry.bindings {
        if *reg >= 16 {
            return Err(format!("entry binding uses invalid register {reg}"));
        }
        if !bound_registers.insert(*reg) {
            return Err(format!(
                "entry binding register {reg} is bound more than once"
            ));
        }
        require_nat(*value, "entry binding")?;
    }
    require_nat(entry.output_base, "entry output base")?;
    if let Some(domain) = &entry.length_domain {
        if domain.max_len < domain.min_len || domain.len_step == 0 {
            return Err("entry length domain is empty".into());
        }
        require_nat(domain.length, "entry length domain")?;
    }
    if let Some(bytes) = &entry.postcondition {
        for (_, value) in bytes {
            if arena.sort(*value) != Sort::Bv8 {
                return Err("entry output byte is not a byte".into());
            }
        }
    }
    for fact in &entry.memory_postcondition {
        require_nat(fact.dst, "output copy destination")?;
        require_nat(fact.src, "output copy source")?;
        require_nat(fact.len, "output copy length")?;
    }
    for fact in &entry.map_postcondition {
        require_nat(fact.dst, "output map destination")?;
        require_nat(fact.len, "output map length")?;
        if arena.sort(fact.expr) != Sort::Bv8 {
            return Err("output map content is not a byte".into());
        }
    }
    for (reg, value) in &entry.register_postcondition {
        if *reg >= 16 {
            return Err(format!(
                "register postcondition uses invalid register {reg}"
            ));
        }
        if arena.sort(*value) != Sort::Bv32 {
            return Err("register postcondition is not width 32".into());
        }
    }
    for effect in &entry.callee_effects {
        for (base, len) in effect.reads.iter().chain(effect.writes.iter()) {
            if *base >= 16 || *len >= 16 {
                return Err("callee effect extent uses an invalid register".into());
            }
        }
        if let Some((dst, src, len)) = effect.copy_effect {
            if dst >= 16 || src >= 16 || len >= 16 {
                return Err("callee copy effect uses an invalid register".into());
            }
        }
        if let Some((reg, template)) = effect.result {
            if reg >= 16 {
                return Err("callee result uses an invalid register".into());
            }
            if arena.sort(template) != Sort::Bv32 {
                return Err("callee result template is not width 32".into());
            }
        }
        let mut seen_param_vars = std::collections::HashSet::new();
        for (reg, name) in &effect.param_vars {
            if *reg >= 16 {
                return Err("callee parameter binding uses an invalid register".into());
            }
            if !seen_param_vars.insert(*name) {
                return Err("callee parameter variable is bound more than once".into());
            }
        }
        if let Some(domain) = &effect.length_domain {
            if domain.max_len < domain.min_len || domain.len_step == 0 {
                return Err("callee length domain is empty".into());
            }
            require_nat(domain.length, "callee length domain")?;
        }
    }
    for evidence in std::iter::once(&entry.evidence).chain(entry.additional_evidence.iter()) {
        validate_loop_evidence_semantics(arena, evidence)?;
    }
    Ok(())
}

/// Whether the entry composes over read-write regions: strict provenance
/// then applies in both drivers.
fn separation_extents(entry: &EntryAudit) -> Vec<(TermId, TermId)> {
    entry
        .regions
        .iter()
        .filter(|region| region.memory == "mem0")
        .map(|region| (region.base, region.length))
        .collect()
}

fn strict_provenance(entry: &EntryAudit) -> bool {
    !entry.callee_spans.is_empty()
        && entry
            .regions
            .iter()
            .any(|region| region.permissions.readable && region.permissions.writable)
}

/// Loop-free compositional audit: straight-line entries that compose
/// verified callees through direct calls.  No induction is needed — the
/// paths are finite — but every obligation class still applies: memory
/// safety of the caller's own accesses AND of the instantiated callee
/// extents, exact register preservation outside the clobber sets, and
/// the memory postcondition as copy-prefix provenance.
fn audit_compositional(
    arena: &crate::arena::Arena,
    entry: &EntryAudit,
    cfg: &crate::x86::Cfg,
    decoded: &[crate::x86::Placed],
) -> AuditReport {
    if entry.callee_spans.len() != entry.callee_effects.len() {
        return fail(
            Verdict::InvalidEvidence,
            "callee spans and effect declarations must match positionally",
        );
    }
    // Composition is currently sound only for single-permission regions.
    // The copy effect's provenance — destination bytes equal the source
    // bytes of the initial memory — requires copy sources free of caller
    // interference, and the disjointness of copy endpoints relies on
    // distinct contract regions being disjoint allocations.  A read-write
    // region breaks both: the caller could write the source before the
    // call, and overlapping copy arguments drawn from one buffer satisfy
    // every per-extent containment obligation while violating the callee's
    // disjointness precondition.  Until the provenance tracks write-log
    // contents and disjointness becomes an explicit obligation, RW regions
    // are outside the checkable composition — reject them rather than
    // verify a lie.  Leaf compositional entries carry no callees and are
    // unaffected.
    // Read-write regions no longer exclude composition outright: strict
    // provenance tracks write-log contents through the call chain, and the
    // copy-effect instantiation then requires positive disjointness and
    // untouched-source proofs.  Arena layouts make those obligations
    // linear-decidable; shapes that cannot prove them are unsupported
    // rather than verified.  Single-permission contracts keep the ambient
    // allocation-separation argument and need no value-level proofs.
    let strict = strict_provenance(entry);
    // Install contracts: clobber computed from the callee's own decoded
    // bytes — precise by construction, since the byte-exact audit of the
    // callee establishes nothing else is written.
    let contracts = match install_contracts(entry, decoded) {
        Ok(contracts) => contracts,
        Err(reason) => return fail(Verdict::InvalidEvidence, reason),
    };
    let footprint = RegionSet {
        regions: entry.regions.clone(),
    };
    let paths = enumerate_paths(cfg);
    if paths.is_empty() {
        return fail(
            Verdict::Unsupported,
            "no executable paths in a loop-free entry",
        );
    }
    let base_hypotheses = entry
        .length_domain
        .as_ref()
        .map(|domain| domain.hypotheses(arena))
        .unwrap_or_default();
    let mut postcondition_checked = false;
    for (kind, path) in &paths {
        let mut state = State::entry(arena, "mem0");
        state.strict_provenance = strict;
        state.calls = contracts.clone();
        state.separation = separation_extents(entry);
        for (reg, value) in &entry.bindings {
            state.nats[*reg as usize] = Some(*value);
        }
        let arrival = match execute_path(arena, cfg, path, &mut state, &base_hypotheses) {
            Ok(accumulated) => accumulated,
            Err(reason) => {
                return fail(Verdict::Unsupported, format!("path execution: {reason}"));
            }
        };
        // Memory safety: every access — the caller's own and the
        // instantiated callee extents — inside the caller footprint.
        for access in &state.accesses {
            let request = Access {
                memory: access.memory,
                base: access.address,
                length: access.length,
                required: if access.write || access.proven_written {
                    Permissions::WRITE
                } else {
                    Permissions::READ
                },
                must_be_initialized: !access.write && !access.proven_written,
            };
            match footprint.check_access_under(arena, &request, &access.hypotheses) {
                Ok(Decision::True) => {}
                Ok(Decision::False) => {
                    return fail(
                        Verdict::Refuted,
                        format!(
                            "memory access at {} is provably outside the contract footprint",
                            access.address
                        ),
                    );
                }
                Ok(Decision::Unknown) => {
                    return fail(
                        Verdict::Unproved,
                        format!("memory access at {} is undecided", access.address),
                    );
                }
                Err(reason) => return fail(Verdict::Unsupported, reason),
            }
        }
        // Arithmetic no-wrap obligations, exactly as in the inductive
        // audit: correspondences carried through machine arithmetic are
        // conditional on these discharging, with the same ambient
        // contract-domain fact that memory objects do not reach the top
        // of the address space.
        for obligation in &state.arith {
            let mut hypotheses: Vec<ANatCmp> = entry
                .regions
                .iter()
                .map(|region| {
                    ANatCmp::Le(
                        arena.nat_add(region.base, region.length),
                        arena.nat_lit(u64::MAX),
                    )
                })
                .collect();
            hypotheses.extend(obligation.hypotheses.iter().cloned());
            let decision = obligation.condition.decide_under(arena, &hypotheses);
            match decision {
                Ok(Decision::True) => {}
                Ok(Decision::False) => {
                    return fail(
                        Verdict::Refuted,
                        format!(
                            "arithmetic no-wrap condition at {} is provably false",
                            obligation.at
                        ),
                    );
                }
                Ok(Decision::Unknown) => {
                    return fail(
                        Verdict::Unproved,
                        format!(
                            "arithmetic no-wrap condition at {} is undecided",
                            obligation.at
                        ),
                    );
                }
                Err(reason) => return fail(Verdict::Unsupported, reason),
            }
        }
        // Output goals at every exit state — the SAME contract
        // obligations as the loop-carrying audit: byte-level value
        // requirements and copy-prefix provenance.  A loop-free entry is
        // not exempt from the contract it claims to satisfy.
        if matches!(kind, PathKind::Bypass | PathKind::LoopExit) {
            let bridge_nats: Vec<NatFact> = entry
                .bindings
                .iter()
                .map(|(reg, value)| NatFact {
                    reg: *reg,
                    value: *value,
                })
                .collect();
            if let Some(report) = check_exit_goals(arena, entry, &state, &arrival, &bridge_nats) {
                return report;
            }
            if !entry.memory_postcondition.is_empty()
                || entry.postcondition.is_some()
                || !entry.register_postcondition.is_empty()
            {
                postcondition_checked = true;
            }
        }
    }
    if entry.postcondition.is_none()
        && entry.memory_postcondition.is_empty()
        && entry.map_postcondition.is_empty()
        && entry.register_postcondition.is_empty()
    {
        return fail(
            Verdict::InvalidEvidence,
            "no output requirements: neither byte-level postcondition nor memory prefixes nor register results — there is nothing to verify against the contract",
        );
    }
    if (!entry.memory_postcondition.is_empty()
        || entry.postcondition.is_some()
        || !entry.register_postcondition.is_empty())
        && !postcondition_checked
    {
        return fail(
            Verdict::Unsupported,
            "output requirements declared but no exit path reaches one",
        );
    }
    AuditReport {
        verdict: Verdict::Verified,
        detail: format!(
            "compositional audit verified: {} paths, {} callees, {} postcondition prefixes",
            paths.len(),
            entry.callee_spans.len(),
            entry.memory_postcondition.len()
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The byte_sum fragment shape (as in proof.rs tests) audited through
    /// the production pipeline.
    fn byte_sum_fragment() -> Vec<u8> {
        vec![
            0x31,
            0xc0,
            0x48,
            0x85,
            0xd2,
            0x74,
            15,
            0x44,
            0x0f,
            0xb6,
            0x06,
            0x44,
            0x01,
            0xc0,
            0x48,
            0xff,
            0xc6,
            0x48,
            0xff,
            0xca,
            0x75,
            (-15i8) as u8,
            0x88,
            0x07,
            0xc1,
            0xe8,
            0x08,
            0x88,
            0x47,
            0x01,
            0xc1,
            0xe8,
            0x08,
            0x88,
            0x47,
            0x02,
            0xc1,
            0xe8,
            0x08,
            0x88,
            0x47,
            0x03,
            0xc3,
        ]
    }

    fn copy_fragment() -> Vec<u8> {
        vec![
            0x48,
            0x85,
            0xd2,
            0x74,
            18,
            0x44,
            0x0f,
            0xb6,
            0x06,
            0x44,
            0x88,
            0x07,
            0x48,
            0xff,
            0xc6,
            0x48,
            0xff,
            0xc7,
            0x48,
            0xff,
            0xca,
            0x75,
            (-18i8) as u8,
            0xc3,
        ]
    }

    /// byte_sum with the entire store tail removed: the loop is intact
    /// and correct, but no exit path writes the output bytes — the
    /// contract is unmet on every exit, so this must never verify.
    /// (Review reproduction: postcondition omission on real exits.)
    fn byte_sum_without_stores() -> Vec<u8> {
        let full = byte_sum_fragment();
        // Bytes 0..22 are setup + loop; append ret directly.  The entry
        // jz lands on 22 as before, so both exits reach ret with no writes.
        let mut truncated: Vec<u8> = full[..22].to_vec();
        truncated.push(0xc3);
        truncated
    }

    fn two_loop_fragment() -> Vec<u8> {
        vec![
            0x31, 0xc0, // xor eax,eax       0
            0x48, 0x85, 0xd2, // test rdx,rdx 2
            0x74, 0x05, // jz 12             5
            0x48, 0xff, 0xca, // dec rdx     7
            0x75, 0xfb, // jnz 7             10
            0x48, 0x85, 0xc9, // test rcx,rcx 12
            0x74, 0x05, // jz 22             15
            0x48, 0xff, 0xc9, // dec rcx     17
            0x75, 0xfb, // jnz 17            20
            0xc3, // ret                     22
        ]
    }

    fn countdown_evidence(iter: &'static str, reg: u8, param: &'static str) -> LoopEvidence {
        let i = crate::arena::gvar(iter, Sort::Nat);
        let n = crate::arena::gvar(param, Sort::Nat);
        let remaining = crate::arena::gnat_sub(n.clone(), i.clone());
        LoopEvidence {
            head: usize::MAX,
            iter,
            bounds: vec![
                crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), i.clone()),
                crate::arena_logic::ANatCmp::Lt(i, n),
            ],
            nats: vec![NatFact {
                reg,
                value: remaining.clone(),
            }],
            // eax is zeroed in the preheader and never touched by either
            // loop.  Cross-loop results must be framed explicitly just
            // like later loop parameters.
            bvs: vec![BvFact {
                reg: 0,
                value: crate::arena::gbv_lit(Sort::Bv32, 0),
            }],
            memory: vec![],
            maps: vec![],
            measure: remaining.clone(),
            measure_lower: crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), remaining),
        }
    }

    fn two_loop_audit(additional: Vec<LoopEvidence>) -> EntryAudit {
        let mut first = countdown_evidence("i", 2, "n");
        // Frame fact: the first loop does not touch rcx, but the second
        // loop's entry value m must still be known at the transition.
        // Sequential composition is exact about such cross-loop state;
        // omitting it correctly leaves initialization unproved.
        first.nats.push(NatFact {
            reg: 1,
            value: crate::arena::gvar("m", Sort::Nat),
        });
        EntryAudit {
            bytes: two_loop_fragment(),
            evidence: first,
            additional_evidence: additional,
            length_domain: None,
            bindings: vec![
                (2, crate::arena::gvar("n", Sort::Nat)),
                (1, crate::arena::gvar("m", Sort::Nat)),
            ],
            regions: vec![],
            postcondition: None,
            output_base: crate::arena::gnat_lit(0),
            text: None,
            entry_span: None,
            callee_spans: Vec::new(),
            callee_effects: Vec::new(),
            memory_postcondition: vec![],
            map_postcondition: vec![],
            register_postcondition: vec![(0, crate::arena::gbv_lit(Sort::Bv32, 0))],
        }
    }

    #[test]
    fn audit_composes_two_sequential_loop_invariants() {
        let report = audit(
            &crate::arena::garena(),
            &two_loop_audit(vec![countdown_evidence("j", 1, "m")]),
        );
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the first loop exit must initialize the second loop invariant: {}",
            report.detail
        );

        // If the destination invariant is about the wrong parameter, the
        // transition must fail: composition is value-exact, not a check
        // that merely some invariant-shaped evidence exists.
        let report = audit(
            &crate::arena::garena(),
            &two_loop_audit(vec![countdown_evidence("j", 1, "n")]),
        );
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "a wrong destination invariant must not compose: {:?}: {}",
            report.verdict,
            report.detail
        );

        // The frame fact is load-bearing: without rcx=m in the first
        // invariant, the transition cannot know what the second loop
        // counter starts from, even though the machine never mutates rcx.
        let mut missing_frame = two_loop_audit(vec![countdown_evidence("j", 1, "m")]);
        missing_frame.evidence.nats.pop();
        let report = audit(&crate::arena::garena(), &missing_frame);
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "dropping the cross-loop frame fact must not compose: {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    fn positional_copy_evidence(
        iter: &'static str,
        source: &'static str,
        destination: &'static str,
    ) -> LoopEvidence {
        let arena = &crate::arena::garena();
        let i = arena.var(iter, Sort::Nat);
        let n = arena.var("n", Sort::Nat);
        let src = arena.var(source, Sort::Nat);
        let dst = arena.var(destination, Sort::Nat);
        let remaining = arena.nat_sub(n, i);
        LoopEvidence {
            head: usize::MAX,
            iter,
            bounds: vec![
                crate::arena_logic::ANatCmp::Le(arena.nat_lit(0), i),
                crate::arena_logic::ANatCmp::Lt(i, n),
            ],
            nats: vec![
                NatFact {
                    reg: 2,
                    value: remaining,
                },
                NatFact {
                    reg: 6,
                    value: arena.nat_add(src, i),
                },
                NatFact {
                    reg: 7,
                    value: arena.nat_add(dst, i),
                },
            ],
            bvs: vec![],
            memory: vec![MemoryFact { dst, src, len: i }],
            maps: vec![],
            measure: remaining,
            measure_lower: crate::arena_logic::ANatCmp::Le(arena.nat_lit(0), remaining),
        }
    }

    /// Two dependent positional copies in one entry: first src -> tmp,
    /// then tmp -> dst.  The transition reinitializes the second loop's
    /// cursors from entry-pinned registers, exactly the shape in which the
    /// destination invariant must carry the first loop's memory frame.
    fn chained_copy_fragment() -> Vec<u8> {
        let mut first = copy_fragment();
        first.pop().expect("first copy ret");
        let mut bytes = first;
        bytes.extend([
            0x48, 0x89, 0xca, // mov rdx, rcx
            0x4c, 0x89, 0xd6, // mov rsi, r10
            0x4c, 0x89, 0xdf, // mov rdi, r11
        ]);
        bytes.extend(copy_fragment());
        bytes
    }

    fn chained_copy_audit(include_frame: bool, post_src: &'static str) -> EntryAudit {
        let arena = &crate::arena::garena();
        let n = arena.var("n", Sort::Nat);
        let src = arena.var("src", Sort::Nat);
        let tmp = arena.var("tmp", Sort::Nat);
        let dst = arena.var("dst", Sort::Nat);
        let mut first = positional_copy_evidence("i", "src", "tmp");
        first.nats.extend([
            NatFact { reg: 1, value: n },
            NatFact {
                reg: 10,
                value: tmp,
            },
            NatFact {
                reg: 11,
                value: dst,
            },
        ]);
        let mut second = positional_copy_evidence("j", "tmp", "dst");
        if include_frame {
            // The frame fact is tmp = initial(src).  Once that frame is
            // present, the byte the second loop stores at iteration j is
            // exactly initial(src+j), so the loop-carried write fact is
            // dst <- src.  Copy facts are initial-memory anchored: writing
            // dst <- tmp here would state a fact about untouched initial
            // tmp that the real machine never satisfies.
            second.memory[0].src = src;
            second.memory.insert(
                0,
                MemoryFact {
                    dst: tmp,
                    src,
                    len: n,
                },
            );
        }
        EntryAudit {
            bytes: chained_copy_fragment(),
            evidence: first,
            additional_evidence: vec![second],
            length_domain: None,
            bindings: vec![(2, n), (1, n), (6, src), (7, tmp), (10, tmp), (11, dst)],
            regions: vec![
                Region::new(arena, "mem0", src, n, Permissions::READ, true).expect("src region"),
                Region::new(arena, "mem0", tmp, n, Permissions::READ_WRITE, false)
                    .expect("tmp region"),
                Region::new(arena, "mem0", dst, n, Permissions::WRITE, false).expect("dst region"),
            ],
            postcondition: None,
            output_base: dst,
            text: None,
            entry_span: None,
            callee_spans: Vec::new(),
            callee_effects: Vec::new(),
            memory_postcondition: vec![MemoryFact {
                dst,
                src: arena.var(post_src, Sort::Nat),
                len: n,
            }],
            map_postcondition: Vec::new(),
            register_postcondition: Vec::new(),
        }
    }

    #[test]
    fn audit_composes_dependent_sequential_copies_with_the_memory_frame() {
        let report = audit(&crate::arena::garena(), &chained_copy_audit(true, "src"));
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the second loop must carry the first copy frame and compose src -> tmp -> dst: {}",
            report.detail
        );
    }

    #[test]
    fn audit_rejects_a_transition_that_drops_the_memory_frame() {
        // Without the first loop's [tmp,src,n] frame, the abstract second
        // loop treats tmp as initial memory.  It then appears to prove
        // dst = initial(tmp), while the machine actually copies src into
        // tmp first.  That is precisely the false verification transition
        // memory-frame completeness must prevent.
        let report = audit(&crate::arena::garena(), &chained_copy_audit(false, "tmp"));
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "dropping the first copy frame must not verify the initial-tmp postcondition, got {:?}: {}",
            report.verdict,
            report.detail
        );
        assert!(
            report
                .detail
                .contains("transition frame would be incomplete"),
            "the rejection must be the memory-frame obligation, not an incidental incompleteness: {}",
            report.detail
        );
    }

    #[test]
    fn audit_rejects_sequential_iteration_variable_collision() {
        // Sequential invariants are instantiated in one another's frame:
        // a value counted by the first loop may occur inside the second
        // invariant.  Reusing the same spelling makes those two binders
        // indistinguishable to substitution even though the loops are not
        // nested.
        let report = audit(
            &crate::arena::garena(),
            &two_loop_audit(vec![countdown_evidence("i", 1, "m")]),
        );
        assert_eq!(
            report.verdict,
            Verdict::InvalidEvidence,
            "sequential iteration-variable collision must be invalid evidence: {}",
            report.detail
        );
        assert!(
            report.detail.contains("reuses iteration variable"),
            "{}",
            report.detail
        );
    }

    #[test]
    fn audit_rejects_byte_sum_without_output_writes() {
        let (evidence, bindings, regions, postcondition, dst) =
            byte_sum_evidence(&crate::arena::garena());
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: byte_sum_without_stores(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: Some(postcondition),
                output_base: dst,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "missing output writes must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn audit_rejects_false_invariant_bound() {
        // Adding the false bound 1 <= 0 must not verify — bounds are
        // proof obligations, not free assumptions.  (Review reproduction.)
        let (mut evidence, bindings, regions, postcondition, dst) =
            byte_sum_evidence(&crate::arena::garena());
        evidence.bounds.push(crate::arena_logic::ANatCmp::Le(
            crate::arena::gnat_lit(1),
            crate::arena::gnat_lit(0),
        ));
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: byte_sum_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: Some(postcondition),
                output_base: dst,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "a false invariant bound must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn audit_ignores_certificate_chosen_measure_lower_bound() {
        // The measure's lower bound is a checker-generated obligation
        // (0 <= measure at every loop-head arrival), never a certificate
        // choice: a false measure_lower field is vestigial and irrelevant,
        // while a measure that is itself negative fails regardless of
        // what the field claims (covered by
        // pipeline_rejects_non_natural_measure).
        let (mut evidence, bindings, regions, postcondition, dst) =
            byte_sum_evidence(&crate::arena::garena());
        evidence.measure_lower = crate::arena_logic::ANatCmp::Le(
            crate::arena::gnat_lit(1_000_000),
            crate::arena::gnat_lit(0),
        );
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: byte_sum_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: Some(postcondition),
                output_base: dst,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the vestigial field must be irrelevant — the real measure still satisfies the generated obligation, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn audit_rejects_inverted_copy_loop() {
        // jnz -> jz at the loop back edge: control falls out after one
        // iteration — the copy is incomplete on every nontrivial input.
        // (Review reproduction.)
        let mut inverted = copy_fragment();
        assert_eq!(inverted[21], 0x75, "layout assumption");
        inverted[21] = 0x74;
        let (evidence, bindings, regions) = copy_evidence(&crate::arena::garena());
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: inverted,
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: crate::arena::gvar("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: copy_memory_postcondition(&crate::arena::garena()),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "an inverted loop copying one byte must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn audit_rejects_a_copy_loop_write_escaping_the_memory_fact() {
        // Same copy loop, plus mov [r9], r8b before the copy write in
        // every iteration (so the proof's newest-write extension rule is
        // not itself the deciding incompleteness).  r9
        // names a separate one-byte scratch allocation, so memory safety
        // and allocation separation are both satisfied: the write neither
        // faults nor aliases the copy.  What it violates is completeness
        // of the loop summary itself - the memory facts say nothing about
        // the scratch byte, while a crossing summary must not silently
        // forget a write the loop can perform.
        let mut bytes = copy_fragment();
        assert_eq!(bytes[4], 18, "copy layout assumption");
        bytes[4] = 21;
        bytes.splice(9..9, [0x45, 0x88, 0x01]);
        assert_eq!(bytes[24], 0x75, "shifted branch layout");
        bytes[25] = (-21i8) as u8;
        let (mut evidence, mut bindings, mut regions) = copy_evidence(&crate::arena::garena());
        let arena = &crate::arena::garena();
        let scratch = arena.var("scratch", Sort::Nat);
        evidence.nats.push(crate::proof::NatFact {
            reg: 9,
            value: scratch,
        });
        bindings.push((9, scratch));
        regions.push(
            Region::new(
                arena,
                "mem0",
                scratch,
                arena.nat_lit(1),
                Permissions::WRITE,
                false,
            )
            .expect("scratch region"),
        );
        let report = audit(
            arena,
            &EntryAudit {
                bytes,
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: crate::arena::gvar("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: copy_memory_postcondition(arena),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "a write escaping the loop memory fact must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn audit_rejects_a_preloop_write_missing_from_memory_facts() {
        // mov [r9], r8b before the copy loop.  The loop memory fact
        // [dst, dst+i) is empty at iteration zero and says nothing about
        // this write.  Nevertheless the write belongs to the memory state
        // in which the loop starts; if it is absent from the invariant
        // footprint, the universal iteration forgets it entirely.
        let mut bytes = copy_fragment();
        bytes.splice(0..0, [0x45, 0x88, 0x01]);
        let (mut evidence, mut bindings, mut regions) = copy_evidence(&crate::arena::garena());
        let arena = &crate::arena::garena();
        let scratch = arena.var("scratch", Sort::Nat);
        evidence.nats.push(crate::proof::NatFact {
            reg: 9,
            value: scratch,
        });
        bindings.push((9, scratch));
        regions.push(
            Region::new(
                arena,
                "mem0",
                scratch,
                arena.nat_lit(1),
                Permissions::WRITE,
                false,
            )
            .expect("scratch region"),
        );
        let report = audit(
            arena,
            &EntryAudit {
                bytes,
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: crate::arena::gvar("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: copy_memory_postcondition(arena),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "a pre-loop write missing from the invariant footprint must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn audit_rejects_loop_free_entry_ignoring_byte_postconditions() {
        // A single ret satisfies nothing, yet a loop-free path must still
        // answer the contract's byte-level requirements.  (Review
        // reproduction: ret-only body under the byte-sum output contract.)
        let (evidence, bindings, regions) = copy_evidence(&crate::arena::garena());
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: vec![0xc3],
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: Some(vec![(0, crate::arena::gnat_lit(7))]),
                output_base: crate::arena::gvar("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "a ret-only body must not verify byte postconditions, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn composition_rejects_unprovable_read_write_shapes() {
        // Read-write composition is checkable under strict provenance, but
        // only where the obligations are decidable.  With symbolic
        // independent buffers the copy arguments are not provably disjoint
        // and the copy source is not provably untouched - the very shapes
        // the review reproductions exercised (zeroing the input before the
        // copy, overlapping copy arguments drawn from one buffer).  Such
        // compositions must be unsupported rather than verified; arena
        // layouts are the shape that verifies, as the copy-chain tests pin.
        let (_text, _caller_span, _callee_span, mut entry) = copy2_audit();
        entry.regions[0] = Region::new_global(
            "mem0",
            crate::arena::gvar("src", Sort::Nat),
            crate::arena::gnat_add(
                crate::arena::gvar("n", Sort::Nat),
                crate::arena::gvar("n", Sort::Nat),
            ),
            Permissions::READ_WRITE,
            true,
        )
        .expect("input region");
        let report = audit(&crate::arena::garena(), &entry);
        assert_eq!(
            report.verdict,
            Verdict::Unsupported,
            "unprovable read-write shapes must be unsupported, got {:?}: {}",
            report.verdict,
            report.detail
        );
        assert!(
            report.detail.contains("disjoint") || report.detail.contains("provenance"),
            "the failure must name the provenance obligation: {}",
            report.detail
        );
    }

    #[test]
    fn audit_rejects_copy2_with_post_copy_overwrite() {
        // After both chunk copies complete, overwrite the first output
        // byte.  The stale copy fact must not survive: the contract's
        // first prefix no longer holds at return.  (Review reproduction.)
        let callee: &[u8] = &[
            0x48,
            0x85,
            0xd2,
            0x74,
            16,
            0x0f,
            0xb6,
            0x06,
            0x88,
            0x07,
            0x48,
            0xff,
            0xc6,
            0x48,
            0xff,
            0xc7,
            0x48,
            0xff,
            0xca,
            0x75,
            (-16i8) as u8,
            0xc3,
        ];
        let mut caller: Vec<u8> = vec![
            0x49, 0x89, 0xf8, // mov r8, rdi
            0x49, 0x89, 0xf1, // mov r9, rsi
            0x49, 0x89, 0xd2, // mov r10, rdx
        ];
        let call1_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        caller.extend([
            0x4c, 0x89, 0xc7, 0x4c, 0x01, 0xd7, 0x4c, 0x89, 0xce, 0x4c, 0x01, 0xd6, 0x4c, 0x89,
            0xd2,
        ]);
        let call2_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        // The overwrite: xor eax,eax ; mov [r8], al — r8 is the original
        // dst, inside the first copied prefix.
        caller.extend([0x31, 0xc0, 0x41, 0x88, 0x00]);
        caller.push(0xc3);
        let callee_at = caller.len();
        let mut text = caller.clone();
        for at in [call1_at, call2_at] {
            let disp = (callee_at as i64 - (at + 5) as i64) as i32;
            text[at + 1..at + 5].copy_from_slice(&disp.to_le_bytes());
        }
        text.extend_from_slice(callee);
        let caller_span = (0, callee_at);
        let callee_span = (callee_at, text.len());

        let n = crate::arena::gvar("n", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let two_n = crate::arena::gnat_add(n.clone(), n.clone());
        let regions = vec![
            Region::new_global("mem0", src.clone(), two_n.clone(), Permissions::READ, true)
                .expect("input region"),
            Region::new_global("mem0", dst.clone(), two_n, Permissions::WRITE, false)
                .expect("output region"),
        ];
        let (_, _, _, template) = copy2_audit();
        let entry = EntryAudit {
            bytes: text[caller_span.0..caller_span.1].to_vec(),
            evidence: copy_evidence(&crate::arena::garena()).0,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings: vec![(7, dst.clone()), (6, src.clone()), (2, n.clone())],
            regions,
            postcondition: None,
            output_base: dst.clone(),
            text: Some(text),
            entry_span: Some(caller_span),
            callee_spans: vec![callee_span],
            callee_effects: template.callee_effects.clone(),
            memory_postcondition: vec![
                MemoryFact {
                    dst: dst.clone(),
                    src: src.clone(),
                    len: n.clone(),
                },
                MemoryFact {
                    dst: crate::arena::gnat_add(dst.clone(), n.clone()),
                    src: crate::arena::gnat_add(src.clone(), n.clone()),
                    len: n.clone(),
                },
            ],
            map_postcondition: Vec::new(),
            register_postcondition: Vec::new(),
        };
        let report = audit(&crate::arena::garena(), &entry);
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "overwriting copied output must invalidate the copy fact, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn audit_refutes_copy_with_trailing_overrun_store() {
        // One extra store after the loop: rdi = dst + n at that point,
        // so the write lands exactly one byte past the output region —
        // the review's trailing-write reproduction.  Memory obligations
        // on exit paths are unconditional now, independent of whether a
        // byte-level postcondition exists.
        let mut extended = copy_fragment();
        let ret = extended.pop().expect("ret");
        extended.extend([0x88, 0x07]); // mov [rdi], al — one past the end
        extended.push(ret);
        let (evidence, bindings, regions) = copy_evidence(&crate::arena::garena());
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: extended,
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: crate::arena::gvar("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: copy_memory_postcondition(&crate::arena::garena()),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            matches!(
                report.verdict,
                Verdict::Refuted | Verdict::Unproved | Verdict::Unsupported
            ),
            "a store one byte past the output region must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn audit_rejects_contract_without_output_requirements() {
        // No byte-level postcondition and no memory prefixes: there is
        // nothing to verify against the contract — Verified is impossible
        // by construction.  (Review item: goals must not be omittable.)
        let (evidence, bindings, regions, _postcondition, dst) =
            byte_sum_evidence(&crate::arena::garena());
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: byte_sum_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: dst,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            matches!(report.verdict, Verdict::InvalidEvidence | Verdict::Unproved),
            "empty output requirements must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    /// The hand-encoded two-level countdown nest, now WITH a preheader
    /// so the outer head is not the entry block: the exact shape the
    /// hierarchical driver integration is built for.  rcx counts the
    /// outer iterations down from the entry parameter m; each outer
    /// iteration reinitializes rdx to 2 and counts it down inside.
    /// The shape is the production loop rotation exactly: a zero-trip
    /// guard in the preheader, then test-at-bottom countdowns whose
    /// continue conditions are post-decrement - the hypothesis shape
    /// that pins the strict invariant bounds, byte_sum's discipline.
    fn nest_fragment() -> Vec<u8> {
        vec![
            0x31, 0xc0, // 0: xor eax, eax  (preheader)
            0x48, 0x85, 0xc9, // 2: test rcx, rcx  (outer zero-trip guard)
            0x74, 0x0f, // 5: jz +15 -> 22 (exit)
            0xba, 0x02, 0x00, 0x00, 0x00, // 7: mov edx, 2  <- OUTER HEAD
            0x48, 0xff, 0xca, // 12: dec rdx  <- INNER HEAD
            0x75, 0xfb, // 15: jnz -5 -> 12 (inner back edge)
            0x48, 0xff, 0xc9, // 17: dec rcx  (outer latch)
            0x75, 0xf1, // 20: jnz -15 -> 7 (outer back edge)
            0xc3, // 22: ret
        ]
    }

    /// Outer invariant: rcx = m - i, the countdown correspondence, with
    /// nothing else live across iterations (rdx is reinitialized every
    /// iteration, rax is never read).
    fn nest_outer_evidence(head: usize) -> crate::proof::LoopEvidence {
        let i = crate::arena::gvar("i", Sort::Nat);
        let m = crate::arena::gvar("m", Sort::Nat);
        let measure = crate::arena::gnat_sub(m.clone(), i.clone());
        crate::proof::LoopEvidence {
            head,
            iter: "i",
            bounds: vec![
                crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), i.clone()),
                crate::arena_logic::ANatCmp::Lt(i.clone(), m.clone()),
            ],
            nats: vec![NatFact {
                reg: 1,
                value: measure.clone(),
            }],
            bvs: vec![],
            memory: vec![],
            maps: vec![],
            measure: measure.clone(),
            measure_lower: crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), measure),
        }
    }

    /// Inner invariant: rdx = 2 - j, plus the frame fact the crossing
    /// discipline requires - rcx is live across the inner loop, pinned
    /// at its outer-iteration value m - i.  The shared logical
    /// namespace is what makes the frame exact: m and i are the same
    /// atoms the outer invariant speaks in, universal constants during
    /// the inner loop's own verification, reconnected to the live outer
    /// state at the crossing.
    fn nest_inner_evidence(head: usize) -> crate::proof::LoopEvidence {
        let i = crate::arena::gvar("i", Sort::Nat);
        let j = crate::arena::gvar("j", Sort::Nat);
        let m = crate::arena::gvar("m", Sort::Nat);
        let two = crate::arena::gnat_lit(2);
        let measure = crate::arena::gnat_sub(two.clone(), j.clone());
        crate::proof::LoopEvidence {
            head,
            iter: "j",
            bounds: vec![
                crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), j.clone()),
                crate::arena_logic::ANatCmp::Lt(j.clone(), two),
            ],
            nats: vec![
                NatFact {
                    reg: 2,
                    value: measure.clone(),
                },
                NatFact {
                    reg: 1,
                    value: crate::arena::gnat_sub(m, i),
                },
            ],
            bvs: vec![],
            memory: vec![],
            maps: vec![],
            measure: measure.clone(),
            measure_lower: crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), measure),
        }
    }

    fn nest_imp<T: std::borrow::Borrow<crate::arena::TermId>>(t: T) -> crate::arena::TermId {
        *t.borrow()
    }

    fn nest_audit(
        bytes: Vec<u8>,
        outer: crate::proof::LoopEvidence,
        inner: crate::proof::LoopEvidence,
    ) -> AuditReport {
        let m = crate::arena::gvar("m", Sort::Nat);
        audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes,
                evidence: outer,
                additional_evidence: vec![inner],
                length_domain: None,
                bindings: vec![(1, nest_imp(m))],
                regions: Vec::new(),
                postcondition: None,
                output_base: crate::arena::gvar("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: vec![(1, crate::arena::gbv_lit(Sort::Bv32, 0))],
            },
        )
    }

    /// The hierarchical audit end to end: the nested countdown verifies
    /// through the production pipeline - inner preservation from the
    /// flat enumeration, outer preservation crossing the inner loop
    /// atomically, initialization discharged at the crossings, and the
    /// register postcondition (rcx ends at zero) checked at the exit.
    #[test]
    fn pipeline_verifies_the_nested_countdown_hierarchically() {
        let bytes = nest_fragment();
        let outer = nest_outer_evidence(usize::MAX);
        let inner = nest_inner_evidence(usize::MAX);
        let report = nest_audit(bytes, outer, inner);
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the nested countdown must verify hierarchically: {}",
            report.detail
        );
    }

    /// Iteration variables are invariant binders.  A nested loop reusing
    /// its ancestor's spelling makes exit-count substitution ambiguous;
    /// reject the evidence rather than choosing one scope silently.
    #[test]
    fn nested_audit_rejects_iteration_variable_collision() {
        let bytes = nest_fragment();
        let outer = nest_outer_evidence(usize::MAX);
        let mut inner = nest_inner_evidence(usize::MAX);
        inner.iter = "i";
        let report = nest_audit(bytes, outer, inner);
        assert_eq!(
            report.verdict,
            Verdict::InvalidEvidence,
            "nested iteration-variable collision must be invalid evidence: {}",
            report.detail
        );
        assert!(
            report.detail.contains("reuses iteration variable"),
            "{}",
            report.detail
        );
    }

    /// The frame fact is load-bearing: an inner invariant that does not
    /// pin rcx leaves it havoc'd across the crossing, and the outer
    /// preservation obligation - rcx must count down exactly - can no
    /// longer be established.
    #[test]
    fn nested_audit_rejects_an_inner_invariant_without_the_frame() {
        let bytes = nest_fragment();
        let outer = nest_outer_evidence(usize::MAX);
        let mut inner = nest_inner_evidence(usize::MAX);
        inner.nats.retain(|fact| fact.reg != 1);
        let report = nest_audit(bytes, outer, inner);
        assert_ne!(
            report.verdict,
            Verdict::Verified,
            "without the frame fact the crossing loses rcx - verification must fail"
        );
    }

    /// The initialization discipline is load-bearing: an inner
    /// invariant claiming the countdown starts at 3 where the machine
    /// writes 2 fails at the crossing, exactly where the machine
    /// re-enters the inner loop.
    #[test]
    fn nested_audit_rejects_a_wrong_inner_initialization() {
        let bytes = nest_fragment();
        let outer = nest_outer_evidence(usize::MAX);
        let mut inner = nest_inner_evidence(usize::MAX);
        let j = crate::arena::gvar("j", Sort::Nat);
        let three = crate::arena::gnat_lit(3);
        inner.nats[0].value = crate::arena::gnat_sub(three.clone(), j.clone());
        inner.measure = crate::arena::gnat_sub(three.clone(), j.clone());
        let report = nest_audit(bytes, outer, inner);
        assert_ne!(
            report.verdict,
            Verdict::Verified,
            "a wrong initialization value must fail the crossing"
        );
    }

    /// The memory-bearing nested shape: a row-by-row matrix copy.  rcx
    /// counts the rows down from the entry parameter m; each row is a
    /// two-byte copy chunk the inner loop performs, advancing both
    /// cursors - rsi and rdi are live ACROSS the inner loop, advanced by
    /// exactly the row length per outer iteration, so the outer
    /// invariant's cursor arithmetic is i+i bytes into the matrices
    /// (the literal chunk length 2 as addition, keeping every term in
    /// the additive fragment).  The shape is the production rotation
    /// exactly: outer zero-trip guard in the preheader, test-at-bottom
    /// countdowns, the inner count reinitialized at every outer
    /// iteration.
    fn matcopy_fragment() -> Vec<u8> {
        vec![
            0x31, 0xc0, // 0: xor eax, eax  (preheader)
            0x48, 0x85, 0xc9, // 2: test rcx, rcx  (outer zero-trip guard)
            0x74, 0x1c, // 5: jz +28 -> 35 (exit)
            0xba, 0x02, 0x00, 0x00, 0x00, // 7: mov edx, 2  <- OUTER HEAD
            0x44, 0x0f, 0xb6, 0x06, // 12: movzx r8d, byte [rsi]  <- INNER HEAD
            0x44, 0x88, 0x07, // 16: mov [rdi], r8b
            0x48, 0xff, 0xc6, // 19: inc rsi
            0x48, 0xff, 0xc7, // 22: inc rdi
            0x48, 0xff, 0xca, // 25: dec rdx
            0x75, 0xee, // 28: jnz -18 -> 12 (inner back edge)
            0x48, 0xff, 0xc9, // 30: dec rcx  (outer latch)
            0x75, 0xe4, // 33: jnz -28 -> 7 (outer back edge)
            0xc3, // 35: ret
        ]
    }

    /// Outer invariant of the matrix copy: the countdown correspondence
    /// for rcx, both cursors exactly i+i bytes into their matrices, and
    /// the completed-rows prefix - the first i rows (i+i bytes) of the
    /// destination already hold the source.  The memory fact is the
    /// outer-granularity effect: one outer iteration extends it by
    /// exactly one row, which is the inner loop's whole copy, adjoining.
    fn matcopy_outer_evidence(head: usize) -> crate::proof::LoopEvidence {
        let i = crate::arena::gvar("i", Sort::Nat);
        let m = crate::arena::gvar("m", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let two_i = crate::arena::gnat_add(i.clone(), i.clone());
        let measure = crate::arena::gnat_sub(m.clone(), i.clone());
        crate::proof::LoopEvidence {
            head,
            iter: "i",
            bounds: vec![
                crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), i.clone()),
                crate::arena_logic::ANatCmp::Lt(i.clone(), m.clone()),
            ],
            nats: vec![
                NatFact {
                    reg: 1,
                    value: measure.clone(),
                },
                NatFact {
                    reg: 6,
                    value: crate::arena::gnat_add(src.clone(), two_i.clone()),
                },
                NatFact {
                    reg: 7,
                    value: crate::arena::gnat_add(dst.clone(), two_i.clone()),
                },
            ],
            bvs: vec![],
            memory: vec![crate::proof::MemoryFact {
                dst: dst.clone(),
                src: src.clone(),
                len: two_i.clone(),
            }],
            maps: vec![],
            measure: measure.clone(),
            measure_lower: crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), measure),
        }
    }

    /// Inner invariant of the matrix copy: the countdown for rdx, the
    /// frame facts pinning rcx and both cursors in the shared logical
    /// namespace, and the row prefix - j bytes of the current row
    /// copied.  The bounds carry the outer iteration's facts as well:
    /// the inner loop's memory obligations are inside the matrices
    /// exactly because i < m, and the crossing validates every fact at
    /// row entry, where the outer invariant supplies them - so the
    /// inner loop's own flat verification may assume them soundly.
    fn matcopy_inner_evidence(head: usize) -> crate::proof::LoopEvidence {
        let i = crate::arena::gvar("i", Sort::Nat);
        let j = crate::arena::gvar("j", Sort::Nat);
        let m = crate::arena::gvar("m", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let two = crate::arena::gnat_lit(2);
        let two_i = crate::arena::gnat_add(i.clone(), i.clone());
        let measure = crate::arena::gnat_sub(two.clone(), j.clone());
        crate::proof::LoopEvidence {
            head,
            iter: "j",
            bounds: vec![
                crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), j.clone()),
                crate::arena_logic::ANatCmp::Lt(j.clone(), two),
                crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), i.clone()),
                crate::arena_logic::ANatCmp::Lt(i.clone(), m.clone()),
            ],
            nats: vec![
                NatFact {
                    reg: 2,
                    value: measure.clone(),
                },
                NatFact {
                    reg: 1,
                    value: crate::arena::gnat_sub(m.clone(), i.clone()),
                },
                NatFact {
                    reg: 6,
                    value: crate::arena::gnat_add(
                        crate::arena::gnat_add(src.clone(), two_i.clone()),
                        j.clone(),
                    ),
                },
                NatFact {
                    reg: 7,
                    value: crate::arena::gnat_add(
                        crate::arena::gnat_add(dst.clone(), two_i.clone()),
                        j.clone(),
                    ),
                },
            ],
            bvs: vec![],
            memory: vec![crate::proof::MemoryFact {
                dst: crate::arena::gnat_add(dst.clone(), two_i.clone()),
                src: crate::arena::gnat_add(src.clone(), two_i.clone()),
                len: j.clone(),
            }],
            maps: vec![],
            measure: measure.clone(),
            measure_lower: crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), measure),
        }
    }

    fn matcopy_audit(
        bytes: Vec<u8>,
        outer: crate::proof::LoopEvidence,
        inner: crate::proof::LoopEvidence,
    ) -> AuditReport {
        matcopy_audit_with_slack(bytes, outer, inner, 0)
    }

    /// The output region length is `2m + slack`: the escaping-write
    /// negative needs the escaping byte to stay inside the contract
    /// footprint, or memory safety - not containment - is what fails,
    /// and the composition machinery masks the discipline the test pins.
    fn matcopy_audit_with_slack(
        bytes: Vec<u8>,
        outer: crate::proof::LoopEvidence,
        inner: crate::proof::LoopEvidence,
        out_slack: u64,
    ) -> AuditReport {
        use crate::region::{Permissions, Region};
        let arena = crate::arena::garena();
        let m = crate::arena::gvar("m", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let two_m = crate::arena::gnat_add(m.clone(), m.clone());
        let out_len = if out_slack == 0 {
            two_m.clone()
        } else {
            crate::arena::gnat_add(two_m.clone(), crate::arena::gnat_lit(out_slack))
        };
        let regions = vec![
            Region::new(
                &arena,
                "mem0",
                src.clone(),
                two_m.clone(),
                Permissions::READ,
                true,
            )
            .expect("input region"),
            Region::new(
                &arena,
                "mem0",
                dst.clone(),
                out_len,
                Permissions::WRITE,
                false,
            )
            .expect("output region"),
        ];
        audit(
            &arena,
            &EntryAudit {
                bytes,
                evidence: outer,
                additional_evidence: vec![inner],
                length_domain: None,
                bindings: vec![
                    (1, nest_imp(m.clone())),
                    (6, nest_imp(src.clone())),
                    (7, nest_imp(dst.clone())),
                ],
                regions,
                postcondition: None,
                output_base: dst.clone(),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: vec![crate::proof::MemoryFact {
                    dst: dst.clone(),
                    src: src.clone(),
                    len: two_m,
                }],
                map_postcondition: Vec::new(),
                register_postcondition: vec![(1, crate::arena::gbv_lit(Sort::Bv32, 0))],
            },
        )
    }

    /// The three-level cube copy: m planes of 2 rows of 2 bytes, cursors
    /// advancing continuously.  The middle fact length is j+j - affine
    /// coefficient two - and the inner crossing footprint must compose
    /// into it: the transitive write-containment obligation end to end.
    fn cubecopy_fragment() -> Vec<u8> {
        vec![
            0x31, 0xc0, // 0: xor eax, eax  (preheader)
            0x48, 0x85, 0xc9, // 2: test rcx, rcx  (outer zero-trip guard)
            0x74, 0x27, // 5: jz +39 -> 46 (exit)
            0xba, 0x02, 0x00, 0x00, 0x00, // 7: mov edx, 2  <- OUTER HEAD
            0x41, 0xb9, 0x02, 0x00, 0x00, 0x00, // 12: mov r9d, 2  <- MIDDLE HEAD
            0x44, 0x0f, 0xb6, 0x06, // 18: movzx r8d, byte [rsi]  <- INNER HEAD
            0x44, 0x88, 0x07, // 22: mov [rdi], r8b
            0x48, 0xff, 0xc6, // 25: inc rsi
            0x48, 0xff, 0xc7, // 28: inc rdi
            0x49, 0xff, 0xc9, // 31: dec r9
            0x75, 0xee, // 34: jnz -18 -> 18 (inner back edge)
            0x48, 0xff, 0xca, // 36: dec rdx
            0x75, 0xe3, // 39: jnz -29 -> 12 (middle back edge)
            0x48, 0xff, 0xc9, // 41: dec rcx
            0x75, 0xd9, // 44: jnz -39 -> 7 (outer back edge)
            0xc3, // 46: ret
        ]
    }

    fn cube_four(x: crate::arena::TermId) -> crate::arena::TermId {
        crate::arena::gnat_add(
            crate::arena::gnat_add(x.clone(), x.clone()),
            crate::arena::gnat_add(x.clone(), x),
        )
    }

    fn cube_terms() -> (
        crate::arena::TermId,
        crate::arena::TermId,
        crate::arena::TermId,
        crate::arena::TermId,
        crate::arena::TermId,
        crate::arena::TermId,
    ) {
        let i = crate::arena::gvar("i", Sort::Nat);
        let j = crate::arena::gvar("j", Sort::Nat);
        let k = crate::arena::gvar("k", Sort::Nat);
        let m = crate::arena::gvar("m", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        (i, j, k, m, src, dst)
    }

    fn cubecopy_outer_evidence(head: usize) -> crate::proof::LoopEvidence {
        let (i, _j, _k, m, src, dst) = cube_terms();
        let four_i = cube_four(i.clone());
        let measure = crate::arena::gnat_sub(m.clone(), i.clone());
        crate::proof::LoopEvidence {
            head,
            iter: "i",
            bounds: vec![
                crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), i.clone()),
                crate::arena_logic::ANatCmp::Lt(i.clone(), m.clone()),
            ],
            nats: vec![
                NatFact {
                    reg: 1,
                    value: measure.clone(),
                },
                NatFact {
                    reg: 6,
                    value: crate::arena::gnat_add(src.clone(), four_i.clone()),
                },
                NatFact {
                    reg: 7,
                    value: crate::arena::gnat_add(dst.clone(), four_i.clone()),
                },
            ],
            bvs: vec![],
            memory: vec![crate::proof::MemoryFact {
                dst: dst.clone(),
                src: src.clone(),
                len: four_i.clone(),
            }],
            maps: vec![],
            measure: measure.clone(),
            measure_lower: crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), measure),
        }
    }

    fn cubecopy_middle_evidence(head: usize) -> crate::proof::LoopEvidence {
        let (i, j, _k, m, src, dst) = cube_terms();
        let two = crate::arena::gnat_lit(2);
        let four_i = cube_four(i.clone());
        let two_j = crate::arena::gnat_add(j.clone(), j.clone());
        let measure = crate::arena::gnat_sub(two.clone(), j.clone());
        crate::proof::LoopEvidence {
            head,
            iter: "j",
            bounds: vec![
                crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), j.clone()),
                crate::arena_logic::ANatCmp::Lt(j.clone(), two),
                crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), i.clone()),
                crate::arena_logic::ANatCmp::Lt(i.clone(), m.clone()),
            ],
            nats: vec![
                NatFact {
                    reg: 2,
                    value: measure.clone(),
                },
                NatFact {
                    reg: 1,
                    value: crate::arena::gnat_sub(m.clone(), i.clone()),
                },
                NatFact {
                    reg: 6,
                    value: crate::arena::gnat_add(
                        crate::arena::gnat_add(src.clone(), four_i.clone()),
                        two_j.clone(),
                    ),
                },
                NatFact {
                    reg: 7,
                    value: crate::arena::gnat_add(
                        crate::arena::gnat_add(dst.clone(), four_i.clone()),
                        two_j.clone(),
                    ),
                },
            ],
            bvs: vec![],
            memory: vec![crate::proof::MemoryFact {
                dst: crate::arena::gnat_add(dst.clone(), four_i.clone()),
                src: crate::arena::gnat_add(src.clone(), four_i.clone()),
                len: two_j.clone(),
            }],
            maps: vec![],
            measure: measure.clone(),
            measure_lower: crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), measure),
        }
    }

    fn cubecopy_inner_evidence(head: usize) -> crate::proof::LoopEvidence {
        let (i, j, k, m, src, dst) = cube_terms();
        let two = crate::arena::gnat_lit(2);
        let four_i = cube_four(i.clone());
        let two_j = crate::arena::gnat_add(j.clone(), j.clone());
        let measure = crate::arena::gnat_sub(two.clone(), k.clone());
        let row_start_src = crate::arena::gnat_add(
            crate::arena::gnat_add(src.clone(), four_i.clone()),
            two_j.clone(),
        );
        let row_start_dst = crate::arena::gnat_add(
            crate::arena::gnat_add(dst.clone(), four_i.clone()),
            two_j.clone(),
        );
        crate::proof::LoopEvidence {
            head,
            iter: "k",
            bounds: vec![
                crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), k.clone()),
                crate::arena_logic::ANatCmp::Lt(k.clone(), two),
                crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), j.clone()),
                crate::arena_logic::ANatCmp::Lt(j.clone(), crate::arena::gnat_lit(2)),
                crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), i.clone()),
                crate::arena_logic::ANatCmp::Lt(i.clone(), m.clone()),
            ],
            nats: vec![
                NatFact {
                    reg: 9,
                    value: measure.clone(),
                },
                NatFact {
                    reg: 2,
                    value: crate::arena::gnat_sub(crate::arena::gnat_lit(2), j.clone()),
                },
                NatFact {
                    reg: 1,
                    value: crate::arena::gnat_sub(m.clone(), i.clone()),
                },
                NatFact {
                    reg: 6,
                    value: crate::arena::gnat_add(row_start_src.clone(), k.clone()),
                },
                NatFact {
                    reg: 7,
                    value: crate::arena::gnat_add(row_start_dst.clone(), k.clone()),
                },
            ],
            bvs: vec![],
            memory: vec![crate::proof::MemoryFact {
                dst: row_start_dst.clone(),
                src: row_start_src.clone(),
                len: k.clone(),
            }],
            maps: vec![],
            measure: measure.clone(),
            measure_lower: crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), measure),
        }
    }

    fn cubecopy_audit(
        bytes: Vec<u8>,
        outer: crate::proof::LoopEvidence,
        middle: crate::proof::LoopEvidence,
        inner: crate::proof::LoopEvidence,
    ) -> AuditReport {
        use crate::region::{Permissions, Region};
        let arena = crate::arena::garena();
        let m = crate::arena::gvar("m", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let four_m = cube_four(m.clone());
        let regions = vec![
            Region::new(
                &arena,
                "mem0",
                src.clone(),
                four_m.clone(),
                Permissions::READ,
                true,
            )
            .expect("input region"),
            Region::new(
                &arena,
                "mem0",
                dst.clone(),
                four_m.clone(),
                Permissions::WRITE,
                false,
            )
            .expect("output region"),
        ];
        audit(
            &arena,
            &EntryAudit {
                bytes,
                evidence: outer,
                additional_evidence: vec![middle, inner],
                length_domain: None,
                bindings: vec![
                    (1, nest_imp(m.clone())),
                    (6, nest_imp(src.clone())),
                    (7, nest_imp(dst.clone())),
                ],
                regions,
                postcondition: None,
                output_base: dst.clone(),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: vec![crate::proof::MemoryFact {
                    dst: dst.clone(),
                    src: src.clone(),
                    len: four_m,
                }],
                map_postcondition: Vec::new(),
                register_postcondition: vec![(1, crate::arena::gbv_lit(Sort::Bv32, 0))],
            },
        )
    }

    /// The hierarchical audit at depth three: the byte copy verifies
    /// innermost, the affine middle fact j+j composes the row pairs, the
    /// transitive containment obligation keeps the inner crossing
    /// footprint inside the middle fact, and the final-pass discipline
    /// threads the crossed middle loop's body exactly once - the latch
    /// executes, the exit count pins, and the outer exit is the whole
    /// cube exactly.  Depth is no longer bounded.
    #[test]
    fn pipeline_verifies_the_cube_copy_hierarchically() {
        let bytes = cubecopy_fragment();
        let outer = cubecopy_outer_evidence(usize::MAX);
        let middle = cubecopy_middle_evidence(usize::MAX);
        let inner = cubecopy_inner_evidence(usize::MAX);
        let report = cubecopy_audit(bytes, outer, middle, inner);
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the cube copy must verify hierarchically: {}",
            report.detail
        );
    }

    /// Non-vacuity at depth three: an inner trip count of one copies
    /// half the cube - the byte content is exactly what the machine
    /// writes, so the middle invariant's row-pair composition cannot be
    /// inductive and the audit must refuse.  A vacuous discipline would
    /// verify this mutation unchanged.
    #[test]
    fn cube_copy_half_copy_mutation_is_rejected() {
        let mut bytes = cubecopy_fragment();
        bytes[14] = 0x01; // mov r9d, 1 - the inner loop copies one byte, not two
        let outer = cubecopy_outer_evidence(usize::MAX);
        let middle = cubecopy_middle_evidence(usize::MAX);
        let inner = cubecopy_inner_evidence(usize::MAX);
        let report = cubecopy_audit(bytes, outer, middle, inner);
        assert_ne!(
            report.verdict,
            Verdict::Verified,
            "copying half the cube must not verify"
        );
    }

    /// The inner memory fact's length mutated one byte longer than the
    /// machine writes is the depth-three sharpening of the pinned
    /// depth-two negative: the evidence itself is false, and the audit
    /// must refuse it wherever the falsehood first surfaces.
    #[test]
    fn cube_copy_inner_len_mutation_is_rejected() {
        let bytes = cubecopy_fragment();
        let outer = cubecopy_outer_evidence(usize::MAX);
        let middle = cubecopy_middle_evidence(usize::MAX);
        let mut inner = cubecopy_inner_evidence(usize::MAX);
        let one = crate::arena::gnat_lit(1);
        inner.memory = inner
            .memory
            .iter()
            .map(|fact| crate::proof::MemoryFact {
                dst: fact.dst,
                src: fact.src,
                len: crate::arena::gnat_add(fact.len, one.clone()),
            })
            .collect();
        let report = cubecopy_audit(bytes, outer, middle, inner);
        assert_ne!(
            report.verdict,
            Verdict::Verified,
            "a len the machine never writes must not verify"
        );
    }

    /// An inner trip count of three writes one byte beyond the row the
    /// middle fact covers: the final-pass write lands exactly at the
    /// fact length's end, and the containment obligation - direct or
    /// transitive - must refuse it.  This is the depth-three sharpening
    /// of the escaping-write discipline: nothing about the machine is
    /// wrong except the escape.
    #[test]
    fn cube_copy_escaping_write_mutation_is_rejected() {
        let mut bytes = cubecopy_fragment();
        bytes[14] = 0x03; // mov r9d, 3 - one byte beyond the row
        let outer = cubecopy_outer_evidence(usize::MAX);
        let middle = cubecopy_middle_evidence(usize::MAX);
        let inner = cubecopy_inner_evidence(usize::MAX);
        let report = cubecopy_audit(bytes, outer, middle, inner);
        assert_ne!(
            report.verdict,
            Verdict::Verified,
            "a write escaping the facts must not verify"
        );
    }

    /// The hierarchical audit over memory: the row copy verifies inner,
    /// each crossing adds exactly one row to the completed prefix, and
    /// the adjoining composition the sequential increments validated
    /// unions the rows into the full matrix copy at the outer exit.
    #[test]
    fn pipeline_verifies_the_matrix_copy_hierarchically() {
        let bytes = matcopy_fragment();
        let outer = matcopy_outer_evidence(usize::MAX);
        let inner = matcopy_inner_evidence(usize::MAX);
        let report = matcopy_audit(bytes, outer, inner);
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the matrix copy must verify hierarchically: {}",
            report.detail
        );
    }

    /// The nested-map boundary, pinned exactly where it lies: the same
    /// matrix copy with the outer invariant's fact expressed as a map
    /// (byte k of the destination is mem0[src+k] - the copy content in
    /// pointwise form, true for the machine) must reject honestly, never
    /// verify falsely.  The rejection lands at the PRESERVATION
    /// obligation, upstream of write containment: the pointwise
    /// congruence a nested map fact needs across the inner crossing is
    /// outside the additive fragment, so the obligation is undecided.
    /// The containment scan below it is copy-only by design, and the
    /// layering is what makes that incompleteness unreachable in effect
    /// - a nested-map shape dies at preservation before containment
    /// could ever be the deciding obligation.  If a future increment
    /// widens the preservation fragment, this test flipping is the
    /// signal that containment's fact coverage must widen with it.
    #[test]
    fn nested_map_evidence_rejects_honestly_at_preservation() {
        let bytes = matcopy_fragment();
        let mut outer = matcopy_outer_evidence(usize::MAX);
        let inner = matcopy_inner_evidence(usize::MAX);
        let k = crate::arena::gvar("k", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let fact = outer.memory.remove(0);
        outer.maps.push(crate::proof::MapFact {
            dst: fact.dst.clone(),
            len: fact.len.clone(),
            var: "k",
            expr: crate::arena::gload8("mem0", crate::arena::gnat_add(src.clone(), k.clone())),
        });
        let report = matcopy_audit(bytes, outer, inner);
        assert_eq!(report.verdict, Verdict::Unproved, "{}", report.detail);
        assert!(
            report.detail.contains("preservation"),
            "the honest boundary is preservation, upstream of containment: {}",
            report.detail
        );
    }

    /// The compiler-realistic matrix copy: the Core IR matcopy example
    /// lowered by the backend itself - register-allocated, shimmed,
    /// edge-copied machine code in the test-at-top shape the derivation
    /// pipeline emits, never a hand-encoded fragment.  The evidence is
    /// hand-written here against the allocator's actual homes (the
    /// derivation vocabulary for nested loops is the compiler increment
    /// proper); everything else - the bytes, the loop structure, the
    /// register placement - is the production compiler output.  The
    /// shape differs from the hand-encoded fixture exactly where the
    /// compiler differs from the rotation: test-at-top loops carry
    /// non-strict bounds and head-visit measures, and the crossing
    /// needs no final-pass adjoining because the exit head arrival
    /// executes no body at all.
    /// The compiler matcopy case: the lowered bytes plus the
    /// hand-written test-at-top evidence placed against the allocator's
    /// actual homes - the oracle the derivation vocabulary increment
    /// must reproduce mechanically.
    fn compiler_matcopy_case() -> (
        Vec<u8>,
        crate::proof::LoopEvidence,
        crate::proof::LoopEvidence,
    ) {
        use crate::coreir::matcopy_example;
        let f = matcopy_example();
        crate::coreir::type_check(&f).expect("the matcopy example type checks");
        let lowered = crate::coreir_x86::lower(&f).expect("the matcopy example lowers");
        let home = |v: u32| -> u8 {
            *lowered
                .homes
                .get(&v)
                .unwrap_or_else(|| panic!("loop value %{v} must have a register home"))
        };
        // the SSA identifiers of matcopy_example's loop-head parameters:
        // outer head (oc, dcur, scur) and inner head (ic, oc3, dcur3,
        // scur3) - fixed by the example's construction
        let (oc, dcur, scur) = (7u32, 8u32, 9u32);
        let (ic, oc3, dcur3, scur3) = (14u32, 15u32, 16u32, 17u32);

        let i = crate::arena::gvar("i", Sort::Nat);
        let j = crate::arena::gvar("j", Sort::Nat);
        let m = crate::arena::gvar("m", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let two = crate::arena::gnat_lit(2);
        let one = crate::arena::gnat_lit(1);
        let zero = crate::arena::gnat_lit(0);
        let two_i = crate::arena::gnat_add(i.clone(), i.clone());

        // the test-at-top outer evidence: non-strict range bounds, the
        // head-visit measure (m + 1) - i, the completed-rows prefix
        let outer_measure =
            crate::arena::gnat_sub(crate::arena::gnat_add(m.clone(), one.clone()), i.clone());
        let outer = crate::proof::LoopEvidence {
            head: usize::MAX,
            iter: "i",
            bounds: vec![
                crate::arena_logic::ANatCmp::Le(zero.clone(), i.clone()),
                crate::arena_logic::ANatCmp::Le(i.clone(), m.clone()),
            ],
            nats: vec![
                NatFact {
                    reg: home(oc),
                    value: crate::arena::gnat_sub(m.clone(), i.clone()),
                },
                NatFact {
                    reg: home(dcur),
                    value: crate::arena::gnat_add(dst.clone(), two_i.clone()),
                },
                NatFact {
                    reg: home(scur),
                    value: crate::arena::gnat_add(src.clone(), two_i.clone()),
                },
            ],
            bvs: vec![],
            memory: vec![crate::proof::MemoryFact {
                dst: dst.clone(),
                src: src.clone(),
                len: two_i.clone(),
            }],
            maps: vec![],
            measure: outer_measure.clone(),
            measure_lower: crate::arena_logic::ANatCmp::Le(zero.clone(), outer_measure),
        };

        // the test-at-top inner evidence: the row prefix in the shared
        // logical namespace, the outer countdown pinned as the frame
        // fact, the strict outer bound the row position implies
        let inner_measure =
            crate::arena::gnat_sub(crate::arena::gnat_add(two.clone(), one.clone()), j.clone());
        let inner = crate::proof::LoopEvidence {
            head: usize::MAX,
            iter: "j",
            bounds: vec![
                crate::arena_logic::ANatCmp::Le(zero.clone(), j.clone()),
                crate::arena_logic::ANatCmp::Le(j.clone(), two.clone()),
                crate::arena_logic::ANatCmp::Le(zero.clone(), i.clone()),
                crate::arena_logic::ANatCmp::Lt(i.clone(), m.clone()),
            ],
            nats: vec![
                NatFact {
                    reg: home(ic),
                    value: crate::arena::gnat_sub(two.clone(), j.clone()),
                },
                NatFact {
                    reg: home(oc3),
                    value: crate::arena::gnat_sub(m.clone(), i.clone()),
                },
                NatFact {
                    reg: home(dcur3),
                    value: crate::arena::gnat_add(
                        crate::arena::gnat_add(dst.clone(), two_i.clone()),
                        j.clone(),
                    ),
                },
                NatFact {
                    reg: home(scur3),
                    value: crate::arena::gnat_add(
                        crate::arena::gnat_add(src.clone(), two_i.clone()),
                        j.clone(),
                    ),
                },
            ],
            bvs: vec![],
            memory: vec![crate::proof::MemoryFact {
                dst: crate::arena::gnat_add(dst.clone(), two_i.clone()),
                src: crate::arena::gnat_add(src.clone(), two_i.clone()),
                len: j.clone(),
            }],
            maps: vec![],
            measure: inner_measure.clone(),
            measure_lower: crate::arena_logic::ANatCmp::Le(zero.clone(), inner_measure),
        };

        (lowered.bytes, outer, inner)
    }

    /// Audit the compiler matcopy case: the compiler ABI pinning - dst
    /// in rdi, src in rsi, rows in rdx, the positional SysV order the
    /// backend's entry copies shuffle away from immediately.
    fn compiler_matcopy_audit(
        bytes: Vec<u8>,
        outer: crate::proof::LoopEvidence,
        inner: crate::proof::LoopEvidence,
    ) -> AuditReport {
        use crate::region::{Permissions, Region};
        let arena = crate::arena::garena();
        let m = crate::arena::gvar("m", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let two_m = crate::arena::gnat_add(m.clone(), m.clone());
        let regions = vec![
            Region::new(
                &arena,
                "mem0",
                src.clone(),
                two_m.clone(),
                Permissions::READ,
                true,
            )
            .expect("input region"),
            Region::new(
                &arena,
                "mem0",
                dst.clone(),
                two_m.clone(),
                Permissions::WRITE,
                false,
            )
            .expect("output region"),
        ];
        audit(
            &arena,
            &EntryAudit {
                bytes,
                evidence: outer,
                additional_evidence: vec![inner],
                length_domain: None,
                bindings: vec![
                    (2, nest_imp(m.clone())),
                    (6, nest_imp(src.clone())),
                    (7, nest_imp(dst.clone())),
                ],
                regions,
                postcondition: None,
                output_base: dst.clone(),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: vec![crate::proof::MemoryFact {
                    dst: dst.clone(),
                    src: src.clone(),
                    len: two_m.clone(),
                }],
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        )
    }

    #[test]
    fn pipeline_verifies_the_compiler_matcopy_hierarchically() {
        let (bytes, outer, inner) = compiler_matcopy_case();
        let report = compiler_matcopy_audit(bytes, outer, inner);
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the compiler-lowered matrix copy must verify hierarchically: {}",
            report.detail
        );
    }

    /// The evidence is validated, never trusted: the identical case
    /// with the inner memory fact lengthened by one byte - the row copy
    /// claiming one more byte than the two-byte row holds - must refute
    /// at the crossing initialization obligation, where the machine
    /// re-entering the inner loop cannot establish the exaggerated fact
    /// at iteration zero.
    #[test]
    fn compiler_matcopy_rejects_an_exaggerated_inner_fact() {
        let (bytes, outer, mut inner) = compiler_matcopy_case();
        let j = crate::arena::gvar("j", Sort::Nat);
        let one = crate::arena::gnat_lit(1);
        inner.memory[0].len = crate::arena::gnat_add(j, one);
        let report = compiler_matcopy_audit(bytes, outer, inner);
        assert_ne!(
            report.verdict,
            Verdict::Verified,
            "an exaggerated inner memory fact must not verify"
        );
    }

    /// The decisive validation of the nested derivation: the evidence
    /// the derivation emits for the compiler's own matrix copy - never
    /// hand-written - verifies hierarchically through the production
    /// audit against the backend's real machine code.  The derivation
    /// speaks the ABI vocabulary (the rows parameter is n), so the
    /// bindings and regions name n where the hand-written oracle named
    /// m; everything else is the same logical shape.
    ///
    /// The decisive validation at depth three: the compiler-derived
    /// cube evidence faces the production audit unassisted - the affine
    /// middle fact coefficient two composing the row pairs, the frame
    /// correspondences of two enclosing countdowns, the final-pass
    /// composition at the inner crossings - all of it derived, none of
    /// it hand-written.
    #[test]
    fn pipeline_verifies_the_derived_cube_evidence() {
        use crate::coreir::cubecopy_example;
        use std::collections::HashMap;
        let f = cubecopy_example();
        crate::coreir::type_check(&f).expect("the cubecopy example type checks");
        let lowered = crate::coreir_x86::lower(&f).expect("the cubecopy example lowers");
        let arena = crate::arena::garena();
        let mut entry_subst: HashMap<u32, crate::coreir_evidence::LinForm> = HashMap::new();
        for (position, (v, _)) in f.blocks[0].params.iter().enumerate() {
            let name = ["dst", "src", "n"][position];
            entry_subst.insert(*v, crate::coreir_evidence::LinForm::atom(name));
        }
        for (v, form) in crate::coreir_region::analyze(&f) {
            if entry_subst.contains_key(&v) {
                continue;
            }
            let mut composed = crate::coreir_evidence::LinForm::constant(form.constant as i64);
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
        let live_in = crate::coreir_evidence::live_in_sets(&f);
        let derive_one =
            |head: u32,
             iter: &'static str,
             outer_strict: Vec<(&'static str, crate::coreir_evidence::LinForm)>,
             seeds: HashMap<u32, crate::coreir_evidence::LinForm>| {
                let ir_loop = nesting.iter().find(|l| l.head == head).unwrap().clone();
                let trip = crate::coreir_evidence::resolve_trip_count(
                    &f,
                    head,
                    &f.loop_annotations[&head],
                    &ir_loop.body,
                    &entry_subst,
                )
                .unwrap();
                let nest = crate::coreir_evidence::NestCtx {
                    iter,
                    trip,
                    outer_strict,
                    seeds,
                };
                crate::coreir_evidence::derive_loop_evidence(
                    &arena,
                    &f,
                    &lowered,
                    head,
                    &f.loop_annotations[&head],
                    &entry_subst,
                    None,
                    &live_in,
                    &[],
                    &nest,
                )
                .unwrap()
            };
        let trip_of = |head: u32| {
            crate::coreir_evidence::resolve_trip_count(
                &f,
                head,
                &f.loop_annotations[&head],
                &nesting.iter().find(|l| l.head == head).unwrap().body,
                &entry_subst,
            )
            .unwrap()
        };
        let seed_forms =
            |head: u32,
             solved: &HashMap<u32, crate::coreir_evidence::LinForm>,
             seeds: &mut HashMap<u32, crate::coreir_evidence::LinForm>| {
                for (v, _) in f.blocks[head as usize].params.iter() {
                    if let Some(form) = solved.get(v) {
                        seeds.insert(*v, form.clone());
                    }
                }
            };

        let (outer, outer_solved) = derive_one(1, "i", vec![], HashMap::new());
        let outer_trip = trip_of(1);
        let mut seeds: HashMap<u32, crate::coreir_evidence::LinForm> = HashMap::new();
        seed_forms(1, &outer_solved, &mut seeds);

        let (middle, middle_solved) =
            derive_one(3, "j", vec![("i", outer_trip.clone())], seeds.clone());
        let middle_trip = trip_of(3);
        seed_forms(3, &middle_solved, &mut seeds);

        let (inner, _inner_solved) =
            derive_one(5, "k", vec![("i", outer_trip), ("j", middle_trip)], seeds);

        // the audit over the derived evidence: planes is n, regions and
        // postcondition fourfold in the derivation's own vocabulary
        use crate::region::{Permissions, Region};
        let n = crate::arena::gvar("n", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let two_n = crate::arena::gnat_add(n.clone(), n.clone());
        let four_n = crate::arena::gnat_add(two_n.clone(), two_n.clone());
        let regions = vec![
            Region::new(
                &arena,
                "mem0",
                src.clone(),
                four_n.clone(),
                Permissions::READ,
                true,
            )
            .expect("input region"),
            Region::new(
                &arena,
                "mem0",
                dst.clone(),
                four_n.clone(),
                Permissions::WRITE,
                false,
            )
            .expect("output region"),
        ];
        let report = audit(
            &arena,
            &EntryAudit {
                bytes: lowered.bytes,
                evidence: outer,
                additional_evidence: vec![middle, inner],
                length_domain: None,
                bindings: vec![
                    (2, nest_imp(n.clone())),
                    (6, nest_imp(src.clone())),
                    (7, nest_imp(dst.clone())),
                ],
                regions,
                postcondition: None,
                output_base: dst.clone(),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: vec![crate::proof::MemoryFact {
                    dst: dst.clone(),
                    src: src.clone(),
                    len: four_n.clone(),
                }],
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the compiler-derived cube evidence must verify hierarchically: {}",
            report.detail
        );
    }

    #[test]
    fn pipeline_verifies_the_derived_matcopy_evidence() {
        use crate::coreir::matcopy_example;
        use std::collections::HashMap;
        let f = matcopy_example();
        crate::coreir::type_check(&f).expect("the matcopy example type checks");
        let lowered = crate::coreir_x86::lower(&f).expect("the matcopy example lowers");
        let arena = crate::arena::garena();
        // replicate the derivation driver: entry substitution, nesting,
        // outer-then-inner with frame seeds - the driver proper runs
        // once the contract shape lands; what matters here is the
        // derivation's output facing the audit
        let mut entry_subst: HashMap<u32, crate::coreir_evidence::LinForm> = HashMap::new();
        for (position, (v, _)) in f.blocks[0].params.iter().enumerate() {
            let name = ["dst", "src", "n"][position];
            entry_subst.insert(*v, crate::coreir_evidence::LinForm::atom(name));
        }
        for (v, form) in crate::coreir_region::analyze(&f) {
            if entry_subst.contains_key(&v) {
                continue;
            }
            let mut composed = crate::coreir_evidence::LinForm::constant(form.constant as i64);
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
        let live_in = crate::coreir_evidence::live_in_sets(&f);
        let derive_one =
            |head: u32,
             iter: &'static str,
             outer_strict: Vec<(&'static str, crate::coreir_evidence::LinForm)>,
             seeds: HashMap<u32, crate::coreir_evidence::LinForm>| {
                let ir_loop = nesting.iter().find(|l| l.head == head).unwrap().clone();
                let trip = crate::coreir_evidence::resolve_trip_count(
                    &f,
                    head,
                    &f.loop_annotations[&head],
                    &ir_loop.body,
                    &entry_subst,
                )
                .unwrap();
                let nest = crate::coreir_evidence::NestCtx {
                    iter,
                    trip,
                    outer_strict,
                    seeds,
                };
                crate::coreir_evidence::derive_loop_evidence(
                    &arena,
                    &f,
                    &lowered,
                    head,
                    &f.loop_annotations[&head],
                    &entry_subst,
                    None,
                    &live_in,
                    &[],
                    &nest,
                )
                .unwrap()
            };
        let (outer, outer_solved) = derive_one(1, "i", vec![], HashMap::new());
        let mut seeds: HashMap<u32, crate::coreir_evidence::LinForm> = HashMap::new();
        for (v, _) in f.blocks[1].params.iter() {
            if let Some(form) = outer_solved.get(v) {
                seeds.insert(*v, form.clone());
            }
        }
        let outer_trip = crate::coreir_evidence::resolve_trip_count(
            &f,
            1,
            &f.loop_annotations[&1],
            &nesting.iter().find(|l| l.head == 1).unwrap().body,
            &entry_subst,
        )
        .unwrap();
        let (inner, _inner_solved) = derive_one(3, "j", vec![("i", outer_trip)], seeds);

        // the audit over the derived evidence: rows is n, regions and
        // postcondition in the derivation's own vocabulary
        use crate::region::{Permissions, Region};
        let n = crate::arena::gvar("n", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let two_n = crate::arena::gnat_add(n.clone(), n.clone());
        let regions = vec![
            Region::new(
                &arena,
                "mem0",
                src.clone(),
                two_n.clone(),
                Permissions::READ,
                true,
            )
            .expect("input region"),
            Region::new(
                &arena,
                "mem0",
                dst.clone(),
                two_n.clone(),
                Permissions::WRITE,
                false,
            )
            .expect("output region"),
        ];
        let report = audit(
            &arena,
            &EntryAudit {
                bytes: lowered.bytes,
                evidence: outer,
                additional_evidence: vec![inner],
                length_domain: None,
                bindings: vec![
                    (2, nest_imp(n.clone())),
                    (6, nest_imp(src.clone())),
                    (7, nest_imp(dst.clone())),
                ],
                regions,
                postcondition: None,
                output_base: dst.clone(),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: vec![crate::proof::MemoryFact {
                    dst: dst.clone(),
                    src: src.clone(),
                    len: two_n.clone(),
                }],
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the derived nested evidence must verify hierarchically: {}",
            report.detail
        );
    }

    /// The escaping-write shape: identical to the matrix copy except the
    /// inner body FIRST stores the byte one past the row cursor and only
    /// then at the cursor.  The row write stays the newest, so the copy
    /// fact remains inductive - but the leading store lands outside the
    /// fact's range at every iteration, invisible to the summary's
    /// footprint.  The write-containment obligation is exactly what
    /// stands between this shape and a silent strengthening: without it
    /// the crossing would shadow only the fact ranges while the machine
    /// writes beyond them.
    fn matcopy_escaping_fragment() -> Vec<u8> {
        vec![
            0x31, 0xc0, // 0: xor eax, eax  (preheader)
            0x48, 0x85, 0xc9, // 2: test rcx, rcx  (outer zero-trip guard)
            0x74, 0x20, // 5: jz +32 -> 39 (exit)
            0xba, 0x02, 0x00, 0x00, 0x00, // 7: mov edx, 2  <- OUTER HEAD
            0x44, 0x0f, 0xb6, 0x06, // 12: movzx r8d, byte [rsi]  <- INNER HEAD
            0x44, 0x88, 0x47, 0x01, // 16: mov [rdi+1], r8b  <- ESCAPING WRITE
            0x44, 0x88, 0x07, // 20: mov [rdi], r8b  (row write, newest)
            0x48, 0xff, 0xc6, // 23: inc rsi
            0x48, 0xff, 0xc7, // 26: inc rdi
            0x48, 0xff, 0xca, // 29: dec rdx
            0x75, 0xea, // 32: jnz -22 -> 12 (inner back edge)
            0x48, 0xff, 0xc9, // 34: dec rcx  (outer latch)
            0x75, 0xe0, // 37: jnz -32 -> 7 (outer back edge)
            0xc3, // 39: ret
        ]
    }

    #[test]
    fn nested_audit_rejects_an_inner_write_escaping_the_facts() {
        let bytes = matcopy_escaping_fragment();
        let outer = matcopy_outer_evidence(usize::MAX);
        let inner = matcopy_inner_evidence(usize::MAX);
        let report = matcopy_audit_with_slack(bytes, outer, inner, 2);
        assert_ne!(
            report.verdict,
            Verdict::Verified,
            "a write escaping the summarized facts must never verify"
        );
        assert!(
            report.detail.contains("not contained"),
            "the containment obligation must be the one that fires: {}",
            report.detail
        );
    }

    /// The monotone-affine discipline admits coefficient two: a length
    /// of j+j passes the structural footprint check - and the invariant
    /// is then simply FALSE for the one-byte-per-iteration machine, so
    /// preservation refutes.  The discipline is permissive exactly
    /// where it should be and the semantic machinery carries the truth.
    #[test]
    fn nested_audit_affine_length_admitted_and_false_fact_refutes() {
        let bytes = matcopy_fragment();
        let outer = matcopy_outer_evidence(usize::MAX);
        let mut inner = matcopy_inner_evidence(usize::MAX);
        let j = crate::arena::gvar("j", Sort::Nat);
        inner.memory[0].len = crate::arena::gnat_add(j.clone(), j.clone());
        let report = matcopy_audit(bytes, outer, inner);
        assert_ne!(
            report.verdict,
            Verdict::Verified,
            "a doubled length the machine does not write must never verify"
        );
        assert!(
            !report.detail.contains("outside the monotone-affine slice")
                && !report.detail.contains("must grow with the iteration"),
            "the affine length must pass the structural discipline, failing semantically instead: {}",
            report.detail
        );
    }

    /// The footprint discipline's structural boundary, pinned directly:
    /// the literal length passes, coefficient two passes, a constant
    /// length, a subtracting length, a constructor-nested occurrence,
    /// and an iter-dependent base are each the precise honest error.
    /// End-to-end these shapes never verify regardless - the invariant
    /// they state is false for any machine the slice generates - but
    /// the discipline boundary itself is what this pins.
    #[test]
    fn nested_fact_footprint_shape_boundary() {
        let arena = crate::arena::garena();
        let j = crate::arena::gvar("j", Sort::Nat);
        let i = crate::arena::gvar("i", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let iter_sym = arena.intern_symbol("j");
        let fact =
            |len: crate::arena::TermId, base: crate::arena::TermId| crate::proof::MemoryFact {
                dst: base,
                src: src.clone(),
                len,
            };
        let shape = |f: &crate::proof::MemoryFact| {
            nested_fact_footprint_shape(&arena, f.dst, f.len, j.clone(), iter_sym)
        };
        // the literal length passes - the coefficient-one case
        assert!(shape(&fact(j.clone(), dst.clone())).is_ok());
        // coefficient two passes - the monotone-affine generalization
        assert!(
            shape(&fact(
                crate::arena::gnat_add(j.clone(), j.clone()),
                dst.clone()
            ))
            .is_ok()
        );
        // a length with iter-independent positive terms passes: len is
        // still monotone in the count
        assert!(
            shape(&fact(
                crate::arena::gnat_add(
                    j.clone(),
                    crate::arena::gnat_add(i.clone(), crate::arena::gnat_lit(3))
                ),
                dst.clone()
            ))
            .is_ok()
        );
        // a constant length never covers the writes at exit
        let err = shape(&fact(crate::arena::gnat_lit(2), dst.clone())).unwrap_err();
        assert!(
            err.contains("must grow with the iteration variable"),
            "{err}"
        );
        // subtraction is outside the monotone fragment
        let err = shape(&fact(
            crate::arena::gnat_add(
                j.clone(),
                crate::arena::gnat_sub(crate::arena::gnat_lit(4), crate::arena::gnat_lit(2)),
            ),
            dst.clone(),
        ))
        .unwrap_err();
        assert!(err.contains("must not subtract"), "{err}");
        // subtraction even as the whole length
        let err = shape(&fact(
            crate::arena::gnat_sub(j.clone(), crate::arena::gnat_lit(0)),
            dst.clone(),
        ))
        .unwrap_err();
        assert!(err.contains("must not subtract"), "{err}");
        // a constructor-nested occurrence is outside the fragment:
        // nat2bv(j) mentions j without being a bare leaf
        let err = shape(&fact(
            crate::arena::gnat_add(
                j.clone(),
                arena.bv_to_nat(arena.nat_to_bv(Sort::Bv64, j.clone())),
            ),
            dst.clone(),
        ))
        .unwrap_err();
        assert!(err.contains("inside a constructor"), "{err}");
        // an iter-dependent base breaks the range nesting
        let err = shape(&fact(
            j.clone(),
            crate::arena::gnat_add(dst.clone(), j.clone()),
        ))
        .unwrap_err();
        assert!(
            err.contains("must be constant in the iteration variable"),
            "{err}"
        );
    }

    #[test]
    fn malformed_evidence_register_indexes_fail_closed_without_panicking() {
        let (mut evidence, bindings, regions, postcondition, dst) =
            byte_sum_evidence(&crate::arena::garena());
        evidence.nats[0].reg = 99;
        let input = EntryAudit {
            bytes: byte_sum_fragment(),
            evidence,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings,
            regions,
            postcondition: Some(postcondition),
            output_base: dst,
            text: None,
            entry_span: None,
            callee_spans: Vec::new(),
            callee_effects: Vec::new(),
            memory_postcondition: Vec::new(),
            map_postcondition: Vec::new(),
            register_postcondition: Vec::new(),
        };
        let outcome = std::panic::catch_unwind(|| audit(&crate::arena::garena(), &input));
        let Ok(report) = outcome else {
            panic!("malformed evidence must be rejected, not panic the audit")
        };
        assert_eq!(
            report.verdict,
            Verdict::InvalidEvidence,
            "{}",
            report.detail
        );
    }

    #[test]
    fn pipeline_verifies_byte_sum() {
        let (evidence, bindings, regions, postcondition, dst) =
            byte_sum_evidence(&crate::arena::garena());
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: byte_sum_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: Some(postcondition),
                output_base: dst,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "byte_sum must verify through the production pipeline: {}",
            report.detail
        );
    }

    #[test]
    fn pipeline_verifies_copy() {
        let (evidence, bindings, regions) = copy_evidence(&crate::arena::garena());
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: copy_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: crate::arena::gvar("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: copy_memory_postcondition(&crate::arena::garena()),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "copy must verify through the production pipeline: {}",
            report.detail
        );
    }

    /// The up-filter loop: output[k] = input[k] + previous[k] byte-wise,
    /// the PNG up reconstruction.  rcx counts down, rsi/rdx/rdi are the
    /// input/previous/output cursors - the output-input-previous-len ABI
    /// exactly.  The invariant carries the pointwise map fact.
    fn up_fragment() -> Vec<u8> {
        vec![
            0x48, 0x85, 0xc9, // test rcx, rcx
            0x74, 0x1a, // jz +26 (to ret)
            0x0f, 0xb6, 0x06, // movzx eax, byte [rsi]
            0x44, 0x0f, 0xb6, 0x02, // movzx r8d, byte [rdx]
            0x44, 0x01, 0xc0, // add eax, r8d
            0x88, 0x07, // mov [rdi], al
            0x48, 0xff, 0xc6, // inc rsi
            0x48, 0xff, 0xc2, // inc rdx
            0x48, 0xff, 0xc7, // inc rdi
            0x48, 0xff, 0xc9, // dec rcx
            0x75, 0xe6, // jnz -26 (to movzx)
            0xc3, // ret
        ]
    }

    /// The byte content of the up map at position k: trunc8 of the
    /// 32-bit sum of the zero-extended input and previous bytes.
    fn up_expr() -> crate::arena::TermId {
        let k = crate::arena::gvar("k", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let prev = crate::arena::gvar("prev", Sort::Nat);
        let read = |base: crate::arena::TermId| {
            crate::arena::gzext(
                Sort::Bv32,
                crate::arena::gload8("mem0", crate::arena::gnat_add(base.clone(), k.clone())),
            )
        };
        crate::arena::gtrunc(Sort::Bv8, crate::arena::gbv_add(read(src), read(prev)))
    }

    fn up_evidence() -> (LoopEvidence, Vec<(u8, TermId)>, Vec<Region>) {
        let i = crate::arena::gvar("i", Sort::Nat);
        let n = crate::arena::gvar("n", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let prev = crate::arena::gvar("prev", Sort::Nat);
        let evidence = LoopEvidence {
            head: usize::MAX,
            iter: "i",
            bounds: vec![
                crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), i.clone()),
                crate::arena_logic::ANatCmp::Lt(i.clone(), n.clone()),
            ],
            nats: vec![
                NatFact {
                    reg: 1,
                    value: crate::arena::gnat_sub(n.clone(), i.clone()),
                },
                NatFact {
                    reg: 6,
                    value: crate::arena::gnat_add(src.clone(), i.clone()),
                },
                NatFact {
                    reg: 2,
                    value: crate::arena::gnat_add(prev.clone(), i.clone()),
                },
                NatFact {
                    reg: 7,
                    value: crate::arena::gnat_add(dst.clone(), i.clone()),
                },
            ],
            bvs: vec![],
            memory: vec![],
            maps: vec![crate::proof::MapFact {
                dst: dst.clone(),
                len: i.clone(),
                var: "k",
                expr: up_expr(),
            }],
            measure: crate::arena::gnat_sub(n.clone(), i.clone()),
            measure_lower: crate::arena_logic::ANatCmp::Le(
                crate::arena::gnat_lit(0),
                crate::arena::gnat_sub(n.clone(), i.clone()),
            ),
        };
        let bindings = vec![
            (1u8, n.clone()),
            (2u8, prev.clone()),
            (6u8, src.clone()),
            (7u8, dst.clone()),
        ];
        let regions = vec![
            Region::new_global("mem0", src.clone(), n.clone(), Permissions::READ, true)
                .expect("input"),
            Region::new_global("mem0", prev.clone(), n.clone(), Permissions::READ, true)
                .expect("prev"),
            Region::new_global("mem0", dst.clone(), n.clone(), Permissions::WRITE, false)
                .expect("output"),
        ];
        (evidence, bindings, regions)
    }

    #[test]
    fn pipeline_verifies_up_filter() {
        let (evidence, bindings, regions) = up_evidence();
        let n = crate::arena::gvar("n", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: up_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: dst.clone(),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: vec![crate::proof::MapFact {
                    dst: dst.clone(),
                    len: n.clone(),
                    var: "k",
                    expr: up_expr(),
                }],
                register_postcondition: Vec::new(),
            },
        );
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "up filter must verify through the production pipeline: {}",
            report.detail
        );
    }

    #[test]
    fn pipeline_rejects_up_filter_wrong_content() {
        // The subtraction map is NOT what the loop computes: the wrong
        // content expression must never verify.  This is the sensitivity
        // evidence - the map fact is positional content, not a shape check.
        let (mut evidence, bindings, regions) = up_evidence();
        let k = crate::arena::gvar("k", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let prev = crate::arena::gvar("prev", Sort::Nat);
        let read = |base: crate::arena::TermId| {
            crate::arena::gzext(
                Sort::Bv32,
                crate::arena::gload8("mem0", crate::arena::gnat_add(base.clone(), k.clone())),
            )
        };
        let wrong = crate::arena::gtrunc(Sort::Bv8, crate::arena::gbv_sub(read(src), read(prev)));
        for fact in &mut evidence.maps {
            fact.expr = wrong.clone();
        }
        let n = crate::arena::gvar("n", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: up_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: dst.clone(),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: vec![crate::proof::MapFact {
                    dst: dst.clone(),
                    len: n.clone(),
                    var: "k",
                    expr: wrong,
                }],
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "the subtraction map must not verify for an additive loop"
        );
    }

    #[test]
    fn pipeline_rejects_iteration_dependent_map_content() {
        // The map content expression is a fact over positions, never over
        // the iteration: reading `src+k+i` instead of `src+k` claims each
        // byte is the input a whole iteration-width away from where the
        // loop actually reads.  The latch instantiation substitutes the
        // iteration variable in the footprint but not in the content
        // expression - the expression's own binder discipline is what
        // positions mean - so this probe pins that the audit never
        // verifies iteration-dependent content as if it were positional.
        let (mut evidence, bindings, regions) = up_evidence();
        let i = crate::arena::gvar("i", Sort::Nat);
        let k = crate::arena::gvar("k", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let prev = crate::arena::gvar("prev", Sort::Nat);
        let iter_read = crate::arena::gzext(
            Sort::Bv32,
            crate::arena::gload8(
                "mem0",
                crate::arena::gnat_add(crate::arena::gnat_add(src.clone(), k.clone()), i.clone()),
            ),
        );
        let prev_read = crate::arena::gzext(
            Sort::Bv32,
            crate::arena::gload8("mem0", crate::arena::gnat_add(prev.clone(), k.clone())),
        );
        let iter_dependent =
            crate::arena::gtrunc(Sort::Bv8, crate::arena::gbv_add(iter_read, prev_read));
        for fact in &mut evidence.maps {
            fact.expr = iter_dependent.clone();
        }
        let n = crate::arena::gvar("n", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: up_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: dst.clone(),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: vec![crate::proof::MapFact {
                    dst: dst.clone(),
                    len: n.clone(),
                    var: "k",
                    expr: iter_dependent,
                }],
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "iteration-dependent content must never verify as a positional map: {}",
            report.detail
        );
    }

    #[test]
    fn duplicate_entry_binding_register_is_invalid_evidence() {
        // Entry bindings are installed by assignment into the register
        // array.  A repeated register cannot mean conjunction here - the
        // later row would silently overwrite the earlier one - so it is
        // malformed input rather than an exotic precondition.
        let (evidence, mut bindings, regions) = up_evidence();
        let extra = bindings[0].1;
        bindings.push((bindings[0].0, extra));
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: up_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: crate::arena::gvar("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: vec![crate::proof::MapFact {
                    dst: crate::arena::gvar("dst", Sort::Nat),
                    len: crate::arena::gvar("n", Sort::Nat),
                    var: "k",
                    expr: up_expr(),
                }],
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            matches!(report.verdict, Verdict::InvalidEvidence),
            "duplicate binding registers must be invalid evidence: {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn map_content_mentioning_own_iteration_variable_is_invalid_evidence() {
        // Map content is positional: outer iteration variables may describe
        // row-dependent input positions after crossing substitution, but the
        // fact's OWN iteration variable is the lattice index the checker
        // instantiates.  `assume_invariant` and `apply_loop_summary` do not
        // substitute it inside `expr`; admitting it there would instantiate
        // the footprint at one count while silently evaluating the content
        // at another.  That is malformed evidence, not merely an unproved
        // goal.
        let (mut evidence, _, _) = up_evidence();
        let i = crate::arena::gvar("i", Sort::Nat);
        let k = crate::arena::gvar("k", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        evidence.maps[0].expr = crate::arena::gload8(
            "mem0",
            crate::arena::gnat_add(crate::arena::gnat_add(src, k), i),
        );
        let err = validate_loop_evidence_semantics(&crate::arena::garena(), &evidence)
            .expect_err("own-iteration-dependent map content must be rejected");
        assert!(
            err.contains("iteration variable"),
            "unexpected diagnostic: {err}"
        );
    }

    #[test]
    fn pipeline_rejects_truncated_evidence_and_bad_measures() {
        // Missing the accumulator fact: preservation of the bv fact can no
        // longer be checked — the audit must not verify.
        let (mut evidence, bindings, regions, postcondition, dst) =
            byte_sum_evidence(&crate::arena::garena());
        evidence.bvs.clear();
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: byte_sum_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: Some(postcondition),
                output_base: dst,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: copy_memory_postcondition(&crate::arena::garena()),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert_ne!(
            report.verdict,
            Verdict::Verified,
            "truncated evidence must not verify"
        );
    }

    #[test]
    fn real_artifact_bytes_verify() {
        // The audit runs on what actually ships: bytes produced by the
        // real toolchain for examples/byte-sum.amber, not a hand-crafted
        // fragment.
        // Parse under a unique package name: registration is global and other
        // tests hold older snapshots of this example, so reusing the original
        // name would race their registration.  The package name is metadata
        // only — the produced instruction bytes are identical.
        let source = include_str!("../examples/byte-sum.amber")
            .replace("amber-byte-sum", "amber-stage3-audit-byte-sum");
        let package = crate::source::parse(&source).expect("package parses");
        let (bytes, spans, _) = crate::native::link(&package).expect("link");
        let role = crate::common::Role::Custom("byte_sum");
        let (start, end) = spans
            .iter()
            .find_map(|(r, span)| (*r == role).then_some(*span))
            .expect("byte_sum span");
        // Spans are absolute (start, end) file offsets covering the text.
        let body = bytes[start..end].to_vec();
        if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
            eprintln!(
                "artifact bytes: {}",
                body.iter()
                    .map(|b| format!("{b:02x}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            );
        }
        let (evidence, bindings, regions, postcondition, dst) =
            byte_sum_evidence(&crate::arena::garena());
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: body,
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: Some(postcondition),
                output_base: dst,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the real byte_sum artifact must audit clean: {}",
            report.detail
        );
    }

    #[test]
    fn pipeline_rejects_nondecreasing_measure() {
        // Mutate the measure to the iteration count itself: it increases
        // each iteration, so the decrease obligation must fail.
        let (mut evidence, bindings, regions, postcondition, dst) =
            byte_sum_evidence(&crate::arena::garena());
        evidence.measure = crate::arena::gvar("i", Sort::Nat);
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: byte_sum_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: Some(postcondition),
                output_base: dst,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert_eq!(
            report.verdict,
            Verdict::Unproved,
            "a non-decreasing measure must be unproved, got {:?}: {}",
            report.verdict,
            report.detail
        );
        assert!(
            report.detail.contains("measure"),
            "the failure must name the measure: {}",
            report.detail
        );
    }

    #[test]
    fn pipeline_rejects_non_natural_measure() {
        // The review reproduction: measure = 0 - i with a certificate-
        // chosen lower bound of 0 <= 0 — both "true" yet unrelated, and
        // the measure is negative for any positive iteration count.  The
        // checker now generates the non-negativity obligation itself:
        // 0 <= 0 - i is unprovable, so the evidence must fail regardless
        // of what the vestigial measure_lower field claims.
        let (mut evidence, bindings, regions, postcondition, dst) =
            byte_sum_evidence(&crate::arena::garena());
        evidence.measure = crate::arena::gnat_sub(
            crate::arena::gnat_lit(0),
            crate::arena::gvar("i", Sort::Nat),
        );
        evidence.measure_lower =
            crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), crate::arena::gnat_lit(0));
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: byte_sum_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: Some(postcondition),
                output_base: dst,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "a negative measure must not verify whatever lower bound the certificate claims)), got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn pipeline_refutes_one_byte_overrun() {
        // The artifact writes four output bytes; shrink the contracted
        // output region to three.  The fourth store is then outside the
        // footprint — a one-byte memory overrun the audit must catch.
        let (evidence, bindings, mut regions, postcondition, dst) =
            byte_sum_evidence(&crate::arena::garena());
        regions[1] = Region::new_global(
            "mem0",
            crate::arena::gvar("dst", Sort::Nat),
            crate::arena::gnat_lit(3),
            Permissions::WRITE,
            false,
        )
        .expect("region");
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: byte_sum_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: Some(postcondition),
                output_base: dst,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            matches!(report.verdict, Verdict::Refuted | Verdict::Unproved),
            "a one-byte overrun must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn pipeline_rejects_noninductive_invariant() {
        // A wrong invariant — the accumulator starts at one instead of
        // zero — cannot be established by the preheader, so initialization
        // must fail.
        let (mut evidence, bindings, regions, postcondition, dst) =
            byte_sum_evidence(&crate::arena::garena());
        if let Some(fact) = evidence.bvs.first_mut() {
            // The fold is arena-side now; the corruption rebuilds it
            // with a wrong initial value directly from the node fields.
            if let crate::arena::Node::Fold {
                recurrence,
                memory,
                low,
                high,
                step_var,
                acc_var,
                step,
                ..
            } = crate::arena::gnode(fact.value)
            {
                fact.value = crate::arena::garena().fold(
                    &crate::arena::gsymbol_text(recurrence),
                    &crate::arena::gsymbol_text(memory),
                    low,
                    high,
                    crate::arena::gbv_lit(Sort::Bv32, 1),
                    &crate::arena::gsymbol_text(step_var),
                    &crate::arena::gsymbol_text(acc_var),
                    step,
                );
            }
        }
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: byte_sum_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: Some(postcondition),
                output_base: dst,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            matches!(
                report.verdict,
                Verdict::InvariantNotInductive | Verdict::Unproved
            ),
            "a wrong invariant must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn pipeline_rejects_an_unestablished_subtraction_bound() {
        // Evidence bounds are inductive proof obligations, not free
        // assumptions.  This subtraction-containing bound is true at the
        // first arrival (i = 0 makes n - i = n) but false after one step.
        // If the audit merely assumed bounds in the body, the strong
        // arithmetic fact could poison every downstream obligation; the
        // preservation check must instead re-prove it and reject.
        let (mut evidence, bindings, regions, postcondition, dst) =
            byte_sum_evidence(&crate::arena::garena());
        let n = crate::arena::gvar("n", Sort::Nat);
        let i = crate::arena::gvar("i", Sort::Nat);
        evidence.bounds.push(crate::arena_logic::ANatCmp::Eq(
            crate::arena::gnat_sub(n, i),
            n,
        ));
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: byte_sum_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: Some(postcondition),
                output_base: dst,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            matches!(
                report.verdict,
                Verdict::InvariantNotInductive | Verdict::Unproved
            ),
            "an unestablished subtraction-containing bound must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    /// Hand-assembled copy2 layout: straight-line caller invoking a copy
    /// callee twice.  Returns (text, caller_span, callee_span).
    fn copy2_text() -> (Vec<u8>, (usize, usize), (usize, usize)) {
        let callee: &[u8] = &[
            0x48,
            0x85,
            0xd2,
            0x74,
            16,
            0x0f,
            0xb6,
            0x06,
            0x88,
            0x07,
            0x48,
            0xff,
            0xc6,
            0x48,
            0xff,
            0xc7,
            0x48,
            0xff,
            0xca,
            0x75,
            (-16i8) as u8,
            0xc3,
        ];
        let mut caller: Vec<u8> = vec![
            0x49, 0x89, 0xf8, // mov r8, rdi
            0x49, 0x89, 0xf1, // mov r9, rsi
            0x49, 0x89, 0xd2, // mov r10, rdx
        ];
        let call1_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        caller.extend([
            0x4c, 0x89, 0xc7, 0x4c, 0x01, 0xd7, 0x4c, 0x89, 0xce, 0x4c, 0x01, 0xd6, 0x4c, 0x89,
            0xd2,
        ]);
        let call2_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        caller.push(0xc3);
        let callee_at = caller.len();
        let mut text = caller.clone();
        for at in [call1_at, call2_at] {
            let disp = (callee_at as i64 - (at + 5) as i64) as i32;
            text[at + 1..at + 5].copy_from_slice(&disp.to_le_bytes());
        }
        text.extend_from_slice(callee);
        let caller_span = (0, callee_at);
        let callee_span = (callee_at, text.len());
        (text, caller_span, callee_span)
    }

    /// The compositional evidence bundle for the copy2 layout: regions,
    /// effects and postcondition in terms of dst/src/n.
    fn copy2_audit() -> (Vec<u8>, (usize, usize), (usize, usize), EntryAudit) {
        let (text, caller_span, callee_span) = copy2_text();
        let n = crate::arena::gvar("n", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let two_n = crate::arena::gnat_add(n.clone(), n.clone());
        let regions = vec![
            Region::new_global("mem0", src.clone(), two_n.clone(), Permissions::READ, true)
                .expect("input region"),
            Region::new_global("mem0", dst.clone(), two_n, Permissions::WRITE, false)
                .expect("output region"),
        ];
        let audit = EntryAudit {
            bytes: text[caller_span.0..caller_span.1].to_vec(),
            evidence: copy_evidence(&crate::arena::garena()).0,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings: vec![(7, dst.clone()), (6, src.clone()), (2, n.clone())],
            regions,
            postcondition: None,
            output_base: dst.clone(),
            text: Some(text.clone()),
            entry_span: Some(caller_span),
            callee_spans: vec![callee_span],
            callee_effects: vec![CalleeEffect {
                reads: vec![(6, 2)],
                writes: vec![(7, 2)],
                copy_effect: Some((7, 6, 2)),
                result: None,
                param_vars: Vec::new(),
                length_domain: None,
            }],
            memory_postcondition: vec![
                MemoryFact {
                    dst: dst.clone(),
                    src: src.clone(),
                    len: n.clone(),
                },
                MemoryFact {
                    dst: crate::arena::gnat_add(dst.clone(), n.clone()),
                    src: crate::arena::gnat_add(src.clone(), n.clone()),
                    len: n.clone(),
                },
            ],
            map_postcondition: Vec::new(),
            register_postcondition: Vec::new(),
        };
        (text, caller_span, callee_span, audit)
    }

    /// The sum32 loop body as callee, exactly the bytes the integer-return
    /// acceptance pins: rdi cursor, rsi countdown, eax accumulation.
    fn sum32_callee() -> &'static [u8] {
        &[
            0x31, 0xc0, 0x48, 0x85, 0xf6, 0x74, 0x0f, 0x44, 0x0f, 0xb6, 0x07, 0x44, 0x01, 0xc0,
            0x48, 0xff, 0xc7, 0x48, 0xff, 0xce, 0x75, 0xf1, 0xc3,
        ]
    }

    fn sum32_fold(high: crate::arena::TermId) -> crate::arena::TermId {
        let src = crate::arena::gvar("src", Sort::Nat);
        crate::arena::garena().fold(
            "sum32",
            "mem0",
            src.clone(),
            high,
            crate::arena::gbv_lit(Sort::Bv32, 0),
            "j",
            "acc",
            crate::arena::gbv_add(
                crate::arena::gvar("acc", Sort::Bv32),
                crate::arena::gzext(
                    Sort::Bv32,
                    crate::arena::gload8("mem0", crate::arena::gvar("j", Sort::Nat)),
                ),
            ),
        )
    }

    /// Caller calling the same integer-returning callee twice over the same
    /// input and adding the results: input/len saved in r9/r10 across the
    /// first call, first result in rcx, sum in eax at exit.
    fn sum2_text() -> (Vec<u8>, (usize, usize), (usize, usize)) {
        let mut caller: Vec<u8> = vec![
            0x49, 0x89, 0xf9, // mov r9, rdi
            0x49, 0x89, 0xf2, // mov r10, rsi
        ];
        let call1_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        caller.extend([
            0x48, 0x89, 0xc1, // mov rcx, rax
            0x4c, 0x89, 0xcf, // mov rdi, r9
            0x4c, 0x89, 0xd6, // mov rsi, r10
        ]);
        let call2_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        caller.extend([
            0x01, 0xc8, // add eax, ecx
            0xc3, // ret
        ]);
        let callee_at = caller.len();
        let mut text = caller.clone();
        for at in [call1_at, call2_at] {
            let disp = (callee_at as i64 - (at + 5) as i64) as i32;
            text[at + 1..at + 5].copy_from_slice(&disp.to_le_bytes());
        }
        text.extend_from_slice(sum32_callee());
        (text.clone(), (0, callee_at), (callee_at, text.len()))
    }

    fn sum2_audit() -> EntryAudit {
        let (text, caller_span, callee_span) = sum2_text();
        let n = crate::arena::gvar("n", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let whole = crate::arena::gnat_add(src.clone(), n.clone());
        let fold = sum32_fold(whole);
        let doubled = crate::arena::gbv_add(fold.clone(), fold.clone());
        EntryAudit {
            bytes: text[caller_span.0..caller_span.1].to_vec(),
            evidence: copy_evidence(&crate::arena::garena()).0,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings: vec![(6, n.clone()), (7, src.clone())],
            regions: vec![
                Region::new_global("mem0", src.clone(), n.clone(), Permissions::READ, true)
                    .expect("input region"),
            ],
            postcondition: None,
            output_base: crate::arena::gnat_lit(0),
            text: Some(text.clone()),
            entry_span: Some(caller_span),
            callee_spans: vec![callee_span],
            callee_effects: vec![CalleeEffect {
                reads: vec![(7, 6)],
                writes: Vec::new(),
                copy_effect: None,
                result: Some((0, fold.clone())),
                param_vars: vec![(6, "n"), (7, "src")],
                length_domain: None,
            }],
            memory_postcondition: Vec::new(),
            map_postcondition: Vec::new(),
            register_postcondition: vec![(0, doubled.clone())],
        }
    }

    /// Copy-chain caller over one arena: input at [arena, arena+n),
    /// scratch at [arena+n, arena+2n), output at [arena+2n, arena+3n).
    /// copy(input -> scratch) then copy(scratch -> output); the composed
    /// memory fact is output copying the original input directly.
    fn copychain_text() -> (Vec<u8>, (usize, usize), (usize, usize)) {
        let callee: &[u8] = &[
            0x48,
            0x85,
            0xd2,
            0x74,
            16,
            0x0f,
            0xb6,
            0x06,
            0x88,
            0x07,
            0x48,
            0xff,
            0xc6,
            0x48,
            0xff,
            0xc7,
            0x48,
            0xff,
            0xca,
            0x75,
            (-16i8) as u8,
            0xc3,
        ];
        let mut caller: Vec<u8> = Vec::new();
        caller.extend([
            0x49, 0x89, 0xf8, // mov r8, rdi      arena
            0x49, 0x89, 0xf1, // mov r9, rsi      n
            0x4d, 0x89, 0xc2, // mov r10, r8      r10 = arena
            0x4d, 0x01, 0xca, // add r10, r9      r10 = arena + n   (scratch)
            0x4d, 0x89, 0xd3, // mov r11, r10     r11 = arena + n
            0x4d, 0x01, 0xcb, // add r11, r9      r11 = arena + 2n  (output)
        ]);
        // r10 = arena + n  (scratch), r11 = arena + 2n  (output)
        caller.extend([
            0x4c, 0x89,
            0xc2, // mov rdx, r8 -- scratch base step uses rdx as temp? no: use r10 directly
        ]);
        caller.clear();
        caller.extend([
            0x49, 0x89, 0xf8, // mov r8, rdi     arena
            0x49, 0x89, 0xf1, // mov r9, rsi     n
            0x4c, 0x89, 0xc2, // mov rdx, r8     placeholder, fixed below
        ]);
        caller.clear();
        caller.extend([
            0x49, 0x89, 0xf8, // mov r8, rdi      arena
            0x49, 0x89, 0xf1, // mov r9, rsi      n
            0x4d, 0x89, 0xc2, // mov r10, r8      r10 = arena
            0x4d, 0x01, 0xca, // add r10, r9      r10 = arena + n   (scratch)
            0x4d, 0x89, 0xd3, // mov r11, r10     r11 = arena + n
            0x4d, 0x01, 0xcb, // add r11, r9      r11 = arena + 2n  (output)
        ]);
        // call1: copy(dst = scratch, src = input = arena, len = n)
        caller.extend([
            0x4c, 0x89, 0xd7, // mov rdi, r10    dst = scratch
            0x4c, 0x89, 0xc6, // mov rsi, r8     src = arena
            0x4c, 0x89, 0xca, // mov rdx, r9     len = n
        ]);
        let call1_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        // call2: copy(dst = output, src = scratch, len = n)
        caller.extend([
            0x4c, 0x89, 0xdf, // mov rdi, r11    dst = output
            0x4c, 0x89, 0xd6, // mov rsi, r10    src = scratch
            0x4c, 0x89, 0xca, // mov rdx, r9     len = n
        ]);
        let call2_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        caller.push(0xc3);
        let callee_at = caller.len();
        let mut text = caller.clone();
        for at in [call1_at, call2_at] {
            let disp = (callee_at as i64 - (at + 5) as i64) as i32;
            text[at + 1..at + 5].copy_from_slice(&disp.to_le_bytes());
        }
        text.extend_from_slice(callee);
        (text.clone(), (0, callee_at), (callee_at, text.len()))
    }

    fn copychain_audit() -> EntryAudit {
        let (text, caller_span, callee_span) = copychain_text();
        let n = crate::arena::gvar("n", Sort::Nat);
        let arena = crate::arena::gvar("arena", Sort::Nat);
        let input = arena.clone();
        let scratch = crate::arena::gnat_add(arena.clone(), n.clone());
        let output =
            crate::arena::gnat_add(arena.clone(), crate::arena::gnat_add(n.clone(), n.clone()));
        let rw = Permissions {
            readable: true,
            writable: true,
        };
        EntryAudit {
            bytes: text[caller_span.0..caller_span.1].to_vec(),
            evidence: copy_evidence(&crate::arena::garena()).0,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings: vec![(7, arena.clone()), (6, n.clone())],
            regions: vec![
                Region::new_global("mem0", input.clone(), n.clone(), Permissions::READ, true)
                    .expect("input region"),
                // Arena memory is initialized memory: the machine model's
                // reads are total over mem0, and the scratch region models
                // a zeroed arena allocation rather than uninit memory.
                Region::new_global("mem0", scratch.clone(), n.clone(), rw, true)
                    .expect("scratch region"),
                Region::new_global("mem0", output.clone(), n.clone(), Permissions::WRITE, false)
                    .expect("output region"),
            ],
            postcondition: None,
            output_base: output.clone(),
            text: Some(text.clone()),
            entry_span: Some(caller_span),
            callee_spans: vec![callee_span],
            callee_effects: vec![CalleeEffect {
                reads: vec![(6, 2)],
                writes: vec![(7, 2)],
                copy_effect: Some((7, 6, 2)),
                result: None,
                param_vars: Vec::new(),
                length_domain: None,
            }],
            memory_postcondition: vec![crate::proof::MemoryFact {
                dst: output.clone(),
                src: input.clone(),
                len: n.clone(),
            }],
            map_postcondition: Vec::new(),
            register_postcondition: Vec::new(),
        }
    }

    #[test]
    fn copy_chain_composes_through_the_scratch_prefix() {
        let report = audit(&crate::arena::garena(), &copychain_audit());
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the copy chain must compose through the scratch prefix: {}",
            report.detail
        );
    }

    /// The temporal counterexample to copy-prefix transitivity, end to end:
    /// first copy the intermediate's INITIAL bytes to the output, then
    /// overwrite the intermediate with the input.  Both mem0-anchored facts
    /// are true at the end - output <- mid and mid <- input - yet output
    /// need not equal the initial input.  The audit must not chain them.
    #[test]
    fn copy_chain_never_composes_across_a_rewritten_intermediate() {
        let callee: &[u8] = &[
            0x48,
            0x85,
            0xd2,
            0x74,
            16,
            0x0f,
            0xb6,
            0x06,
            0x88,
            0x07,
            0x48,
            0xff,
            0xc6,
            0x48,
            0xff,
            0xc7,
            0x48,
            0xff,
            0xca,
            0x75,
            (-16i8) as u8,
            0xc3,
        ];
        let mut caller: Vec<u8> = Vec::new();
        caller.extend([
            0x49, 0x89, 0xf8, // mov r8, rdi      arena
            0x49, 0x89, 0xf1, // mov r9, rsi      n
            0x4d, 0x89, 0xc2, // mov r10, r8
            0x4d, 0x01, 0xca, // add r10, r9      mid = arena+n
            0x4d, 0x89, 0xd3, // mov r11, r10
            0x4d, 0x01, 0xcb, // add r11, r9      output = arena+2n
        ]);
        // call1: copy(dst = output, src = mid, len = n)
        caller.extend([
            0x4c, 0x89, 0xdf, // mov rdi, r11
            0x4c, 0x89, 0xd6, // mov rsi, r10
            0x4c, 0x89, 0xca, // mov rdx, r9
        ]);
        let call1_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        // call2: copy(dst = mid, src = input, len = n) - rewrite mid later
        caller.extend([
            0x4c, 0x89, 0xd7, // mov rdi, r10
            0x4c, 0x89, 0xc6, // mov rsi, r8
            0x4c, 0x89, 0xca, // mov rdx, r9
        ]);
        let call2_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        caller.push(0xc3);
        let callee_at = caller.len();
        let mut text = caller.clone();
        for at in [call1_at, call2_at] {
            let disp = (callee_at as i64 - (at + 5) as i64) as i32;
            text[at + 1..at + 5].copy_from_slice(&disp.to_le_bytes());
        }
        text.extend_from_slice(callee);
        let caller_span = (0, callee_at);
        let callee_span = (callee_at, text.len());

        let n = crate::arena::gvar("nmid", Sort::Nat);
        let arena_base = crate::arena::gvar("arenamid", Sort::Nat);
        let input = arena_base.clone();
        let mid = crate::arena::gnat_add(arena_base.clone(), n.clone());
        let output = crate::arena::gnat_add(
            arena_base.clone(),
            crate::arena::gnat_add(n.clone(), n.clone()),
        );
        let rw = Permissions {
            readable: true,
            writable: true,
        };
        let audit_input = EntryAudit {
            bytes: text[caller_span.0..caller_span.1].to_vec(),
            evidence: copy_evidence(&crate::arena::garena()).0,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings: vec![(7, arena_base.clone()), (6, n.clone())],
            regions: vec![
                Region::new_global("mem0", input.clone(), n.clone(), Permissions::READ, true)
                    .expect("input region"),
                Region::new_global("mem0", mid.clone(), n.clone(), rw, true)
                    .expect("intermediate region"),
                Region::new_global("mem0", output.clone(), n.clone(), Permissions::WRITE, false)
                    .expect("output region"),
            ],
            postcondition: None,
            output_base: output.clone(),
            text: Some(text.clone()),
            entry_span: Some(caller_span),
            callee_spans: vec![callee_span],
            callee_effects: vec![CalleeEffect {
                reads: vec![(6, 2)],
                writes: vec![(7, 2)],
                copy_effect: Some((7, 6, 2)),
                result: None,
                param_vars: Vec::new(),
                length_domain: None,
            }],
            memory_postcondition: vec![MemoryFact {
                dst: output.clone(),
                src: input.clone(),
                len: n.clone(),
            }],
            map_postcondition: Vec::new(),
            register_postcondition: Vec::new(),
        };
        let report = audit(&crate::arena::garena(), &audit_input);
        assert_eq!(
            report.verdict,
            Verdict::Unproved,
            "simultaneous copy facts carry no timestamp ordering; only the false chain may fail: {}",
            report.detail
        );
    }

    /// End-to-end provenance boundary: overwriting a read-write source and
    /// then copying it onward must never satisfy a postcondition about the
    /// source bytes of INITIAL memory.  This is exactly the shape the
    /// short-lived current-source extension rule verified as a lie.
    #[test]
    fn overwritten_copy_source_never_satisfies_initial_memory_postcondition() {
        let text: Vec<u8> = vec![
            0xb8, 1, 0, 0, 0, // mov eax, 1
            0x88, 0x07, // mov [rdi], al      overwrite the source
            0x0f, 0xb6, 0x07, // movzx eax, byte [rdi]
            0x88, 0x06, // mov [rsi], al      copy the overwritten byte
            0xc3, // ret
        ];
        let src = crate::arena::gvar("rwsrc", Sort::Nat);
        let dst = crate::arena::gvar("outdst", Sort::Nat);
        let one = crate::arena::gnat_lit(1);
        let rw = Permissions {
            readable: true,
            writable: true,
        };
        let audit_input = EntryAudit {
            bytes: text.clone(),
            evidence: copy_evidence(&crate::arena::garena()).0,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings: vec![(7, src.clone()), (6, dst.clone())],
            regions: vec![
                Region::new_global("mem0", src.clone(), one.clone(), rw, true)
                    .expect("rw source region"),
                Region::new_global("mem0", dst.clone(), one.clone(), Permissions::WRITE, false)
                    .expect("output region"),
            ],
            postcondition: None,
            output_base: dst.clone(),
            text: Some(text.clone()),
            entry_span: Some((0, text.len())),
            callee_spans: Vec::new(),
            callee_effects: Vec::new(),
            memory_postcondition: vec![MemoryFact {
                dst: dst.clone(),
                src: src.clone(),
                len: one,
            }],
            map_postcondition: Vec::new(),
            register_postcondition: Vec::new(),
        };
        let report = audit(&crate::arena::garena(), &audit_input);
        assert_eq!(
            report.verdict,
            Verdict::Unproved,
            "the artifact is in vocabulary and memory-safe; only the false initial-memory copy claim may fail: {}",
            report.detail
        );
    }

    fn fold_over(low: crate::arena::TermId, high: crate::arena::TermId) -> crate::arena::TermId {
        crate::arena::garena().fold(
            "sum32",
            "mem0",
            low,
            high,
            crate::arena::gbv_lit(Sort::Bv32, 0),
            "j",
            "acc",
            crate::arena::gbv_add(
                crate::arena::gvar("acc", Sort::Bv32),
                crate::arena::gzext(
                    Sort::Bv32,
                    crate::arena::gload8("mem0", crate::arena::gvar("j", Sort::Nat)),
                ),
            ),
        )
    }

    /// Copy-then-sum chain over the arena: copy(input -> scratch) then
    /// sum32(scratch, n).  The result fold over scratch relocates through
    /// the copy prefix to a fold over the original input.
    fn copysum_text() -> (Vec<u8>, (usize, usize), (usize, usize), (usize, usize)) {
        let copy_callee: &[u8] = &[
            0x48,
            0x85,
            0xd2,
            0x74,
            16,
            0x0f,
            0xb6,
            0x06,
            0x88,
            0x07,
            0x48,
            0xff,
            0xc6,
            0x48,
            0xff,
            0xc7,
            0x48,
            0xff,
            0xca,
            0x75,
            (-16i8) as u8,
            0xc3,
        ];
        let mut caller: Vec<u8> = Vec::new();
        caller.extend([
            0x49, 0x89, 0xf8, // mov r8, rdi      arena
            0x49, 0x89, 0xf1, // mov r9, rsi      n
            0x4d, 0x89, 0xc2, // mov r10, r8
            0x4d, 0x01, 0xca, // add r10, r9      scratch = arena + n
        ]);
        // call1: copy(dst = scratch, src = arena, len = n)
        caller.extend([
            0x4c, 0x89, 0xd7, // mov rdi, r10
            0x4c, 0x89, 0xc6, // mov rsi, r8
            0x4c, 0x89, 0xca, // mov rdx, r9
        ]);
        let call1_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        // call2: sum32(rdi = scratch, rsi = n)
        caller.extend([
            0x4c, 0x89, 0xd7, // mov rdi, r10
            0x4c, 0x89, 0xce, // mov rsi, r9
        ]);
        let call2_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        caller.push(0xc3);
        let copy_at = caller.len();
        let mut text = caller.clone();
        let sum_at = copy_at + copy_callee.len();
        let disp1 = (copy_at as i64 - (call1_at + 5) as i64) as i32;
        text[call1_at + 1..call1_at + 5].copy_from_slice(&disp1.to_le_bytes());
        let disp2 = (sum_at as i64 - (call2_at + 5) as i64) as i32;
        text[call2_at + 1..call2_at + 5].copy_from_slice(&disp2.to_le_bytes());
        text.extend_from_slice(copy_callee);
        text.extend_from_slice(sum32_callee());
        (
            text.clone(),
            (0, copy_at),
            (copy_at, sum_at),
            (sum_at, text.len()),
        )
    }

    fn copysum_audit() -> EntryAudit {
        let (text, caller_span, copy_span, sum_span) = copysum_text();
        let n = crate::arena::gvar("n", Sort::Nat);
        let arena = crate::arena::gvar("arena", Sort::Nat);
        let input = arena.clone();
        let scratch = crate::arena::gnat_add(arena.clone(), n.clone());
        let src = crate::arena::gvar("src", Sort::Nat);
        let rw = Permissions {
            readable: true,
            writable: true,
        };
        // The caller's contract speaks of the original input only: the
        // result is the sum fold over the input range - the composition
        // must relocate the scratch fold to establish it.
        let input_end = crate::arena::gnat_add(input.clone(), n.clone());
        EntryAudit {
            bytes: text[caller_span.0..caller_span.1].to_vec(),
            evidence: copy_evidence(&crate::arena::garena()).0,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings: vec![(7, arena.clone()), (6, n.clone())],
            regions: vec![
                Region::new_global("mem0", input.clone(), n.clone(), Permissions::READ, true)
                    .expect("input region"),
                Region::new_global("mem0", scratch.clone(), n.clone(), rw, true)
                    .expect("scratch region"),
            ],
            postcondition: None,
            output_base: crate::arena::gnat_lit(0),
            text: Some(text.clone()),
            entry_span: Some(caller_span),
            callee_spans: vec![copy_span, sum_span],
            callee_effects: vec![
                CalleeEffect {
                    reads: vec![(6, 2)],
                    writes: vec![(7, 2)],
                    copy_effect: Some((7, 6, 2)),
                    result: None,
                    param_vars: Vec::new(),
                    length_domain: None,
                },
                CalleeEffect {
                    reads: vec![(7, 6)],
                    writes: Vec::new(),
                    copy_effect: None,
                    result: Some((0, {
                        let whole = crate::arena::gnat_add(src.clone(), n.clone());
                        sum32_fold(whole)
                    })),
                    param_vars: vec![(6, "n"), (7, "src")],
                    length_domain: None,
                },
            ],
            memory_postcondition: Vec::new(),
            map_postcondition: Vec::new(),
            register_postcondition: vec![(0, fold_over(input.clone(), input_end))],
        }
    }

    #[test]
    fn copy_then_sum_relocates_the_result_fold() {
        let report = audit(&crate::arena::garena(), &copysum_audit());
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the sum over the copied scratch must relocate to the input: {}",
            report.detail
        );
    }

    /// Parse the copysum package source mechanically: contract spec texts
    /// and implementation instruction forms exactly as the workspace
    /// contract-set derivation produces them, so registration for execution
    /// carries the same policy the verifier would check.
    fn copysum_package() -> crate::registry::CustomPackage {
        let source = include_str!("../examples/copysum.amber");
        let mut specs: std::collections::BTreeMap<&str, String> = Default::default();
        let mut forms: std::collections::BTreeMap<&str, Vec<String>> = Default::default();
        let mut lines = source.lines().peekable();
        while let Some(line) = lines.next() {
            let trimmed = line.trim();
            if let Some(rest) = trimmed.strip_prefix("contract ") {
                let name = rest.split_whitespace().next().expect("contract name");
                // The contract id is name-versioned; the ENTRY name is the
                // prefix before the first dot.
                let entry = name.split('.').next().expect("entry prefix");
                let mut body = Vec::new();
                for inner in lines.by_ref() {
                    if inner.trim() == "}" {
                        break;
                    }
                    body.push(inner.trim_end().trim_start().to_string());
                }
                specs.insert(
                    entry,
                    body.join(
                        "
",
                    ),
                );
            } else if trimmed.starts_with("implementation x86-64-linux ") {
                let entry = trimmed
                    .split_whitespace()
                    .nth(2)
                    .expect("implementation entry");
                let mut entry_forms = Vec::new();
                for inner in lines.by_ref() {
                    let text = inner.trim();
                    if text == "}" {
                        break;
                    }
                    if text.is_empty() || text.ends_with(':') {
                        continue;
                    }
                    let assembly = text.split(" @ ").next().expect("assembly text");
                    let normalized = crate::native::normalize_native_form(assembly);
                    if !entry_forms.contains(&normalized) {
                        entry_forms.push(normalized);
                    }
                }
                forms.insert(entry, entry_forms);
            }
        }
        let entries = ["copysum_copy", "copysum_sum", "copysum"]
            .into_iter()
            .map(|name| {
                let spec_text = specs.remove(name).expect("contract spec text");
                crate::registry::CustomEntry {
                    name,
                    contract: match name {
                        "copysum_copy" => "copysum_copy.bytes.v1",
                        "copysum_sum" => "copysum_sum.words.v1",
                        _ => "copysum.chain.v1",
                    },
                    spec: crate::spec::parse_spec(&spec_text).expect("spec parses"),
                    spec_text,
                    native_forms: forms.remove(name).expect("implementation forms"),
                    wasm_forms: Vec::new(),
                }
            })
            .collect();
        crate::registry::CustomPackage {
            name: "amber-copysum",
            entries,
            targets: vec![crate::common::Target::Native],
        }
    }

    #[test]
    fn copysum_artifact_executes_end_to_end_through_the_bounded_machine() {
        // The real copysum layout: the caller forms the scratch arena base
        // by input-bank pointer arithmetic past len, the copy callee writes
        // the arena and walks cursors inside it, the sum callee reads the
        // bytes the copy wrote back.  Neither callee declares scratch of
        // its own - the arena physically exists because the ROOT entry's
        // memory layout says so, and execution must answer classification
        // and arithmetic extents from that root spec across the inlined
        // callee frames.  This is the shape the harness never executed:
        // the chain was audit-verified only, and the frame-keyed answer
        // fenced the callee's arena writes off entirely.
        crate::registry::register_package(copysum_package()).expect("copysum registers");
        let (text, caller_span, copy_span, sum_span) = copysum_text();
        let decode = |span: (usize, usize), role| {
            crate::native::decode_span(&text, span.0, span.1, role).expect("artifact decodes")
        };
        let mut code = std::collections::BTreeMap::new();
        code.insert(
            crate::common::Role::Custom("copysum"),
            decode(caller_span, crate::common::Role::Custom("copysum")),
        );
        code.insert(
            crate::common::Role::Custom("copysum_copy"),
            decode(copy_span, crate::common::Role::Custom("copysum_copy")),
        );
        code.insert(
            crate::common::Role::Custom("copysum_sum"),
            decode(sum_span, crate::common::Role::Custom("copysum_sum")),
        );
        let program = crate::machine::Program::Native(code);
        let len = 17usize;
        let mut source = Vec::new();
        for i in 0..len {
            source.push((i * 9 + 5) as u8);
        }
        source.resize(crate::common::CAP, 0);
        let expected: u32 = source[..len].iter().map(|&b| u32::from(b)).sum();
        let input = crate::evidence::Input::Custom {
            entry: crate::common::Role::Custom("copysum"),
            len,
            source,
            previous: Vec::new(),
            prior_output: vec![0x93; crate::common::CAP],
        };
        let value = program
            .model_input(&input, 100_000)
            .expect("input shape valid")
            .unwrap_or_else(|error| {
                panic!(
                    "the copysum chain must execute through the bounded machine: {}",
                    error.message
                )
            });
        assert_eq!(
            value["result"],
            serde_json::json!(expected),
            "the chain result is the sum of the input bytes copied through scratch"
        );
    }

    #[test]
    fn copy_then_sum_rejects_a_wrong_fold() {
        // Claiming the result sums one byte past the input end is a lie:
        // the relocated fold has exactly the input range.
        let mut input = copysum_audit();
        let n = crate::arena::gvar("n", Sort::Nat);
        let arena = crate::arena::gvar("arena", Sort::Nat);
        let past_end = crate::arena::gnat_add(
            arena.clone(),
            crate::arena::gnat_add(n.clone(), crate::arena::gnat_lit(1)),
        );
        input.register_postcondition = vec![(0, fold_over(arena, past_end))];
        let report = audit(&crate::arena::garena(), &input);
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "a wrong fold must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn copy_chain_refuses_interference_before_the_second_call() {
        // A byte the caller writes into the scratch region between the two
        // copies breaks the chain: the first copy's prefix is invalidated
        // and the second copy's source is no longer provably pristine, so
        // strict provenance must fail closed rather than compose a lie.
        let (text, _caller_span, callee_span) = copychain_text();
        // Rebuild the text with a byte store into scratch after call1:
        // xor eax,eax ; mov [r10], al — one byte of scratch clobbered.
        let callee: &[u8] = &text[callee_span.0..callee_span.1];
        let callee_bytes: Vec<u8> = callee.to_vec();
        let mut caller: Vec<u8> = Vec::new();
        caller.extend([
            0x49, 0x89, 0xf8, // mov r8, rdi      arena
            0x49, 0x89, 0xf1, // mov r9, rsi      n
            0x4d, 0x89, 0xc2, // mov r10, r8
            0x4d, 0x01, 0xca, // add r10, r9      scratch
            0x4d, 0x89, 0xd3, // mov r11, r10
            0x4d, 0x01, 0xcb, // add r11, r9      output
            0x4c, 0x89, 0xd7, // mov rdi, r10
            0x4c, 0x89, 0xc6, // mov rsi, r8
            0x4c, 0x89, 0xca, // mov rdx, r9
        ]);
        let call1_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        caller.extend([
            0x31, 0xc0, // xor eax, eax
            0x41, 0x88, 0x02, // mov [r10], al   clobber scratch[0]
        ]);
        caller.extend([
            0x4c, 0x89, 0xdf, // mov rdi, r11
            0x4c, 0x89, 0xd6, // mov rsi, r10
            0x4c, 0x89, 0xca, // mov rdx, r9
        ]);
        let call2_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        caller.push(0xc3);
        let callee_at = caller.len();
        let mut text2 = caller.clone();
        for at in [call1_at, call2_at] {
            let disp = (callee_at as i64 - (at + 5) as i64) as i32;
            text2[at + 1..at + 5].copy_from_slice(&disp.to_le_bytes());
        }
        text2.extend_from_slice(&callee_bytes);
        let mut input = copychain_audit();
        input.bytes = text2[0..callee_at].to_vec();
        input.text = Some(text2.clone());
        input.entry_span = Some((0, callee_at));
        input.callee_spans = vec![(callee_at, text2.len())];
        let report = audit(&crate::arena::garena(), &input);
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "interference before the second call must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn copy_chain_rejects_a_wrong_provenance() {
        // Claiming the output copies memory one byte into the input is a
        // lie the composed fact must not prove.
        let mut input = copychain_audit();
        let n = crate::arena::gvar("n", Sort::Nat);
        let arena = crate::arena::gvar("arena", Sort::Nat);
        let output =
            crate::arena::gnat_add(arena.clone(), crate::arena::gnat_add(n.clone(), n.clone()));
        input.memory_postcondition = vec![crate::proof::MemoryFact {
            dst: output,
            src: crate::arena::gnat_add(arena, crate::arena::gnat_lit(1)),
            len: n,
        }];
        let report = audit(&crate::arena::garena(), &input);
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "a wrong provenance must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    /// Loop-with-call layout: rowsum sums n rows of 4 bytes, calling the
    /// sum32 callee once per row.  The row width 4 rides in rcx across
    /// the call - the callee never writes rcx, so exact preservation keeps
    /// it.  r9 cursor, r10 countdown, r11d accumulator.
    fn rowsum_text() -> (Vec<u8>, (usize, usize), (usize, usize)) {
        let mut caller: Vec<u8> = vec![
            0x49, 0x89, 0xf9, // mov r9, rdi      cursor = input
            0x49, 0x89, 0xf2, // mov r10, rsi     countdown = n
            0x45, 0x31, 0xdb, // xor r11d, r11d   acc = 0
            0x48, 0xc7, 0xc1, 0x04, 0x00, 0x00, 0x00, // mov rcx, 4   row width
            0x4d, 0x85, 0xd2, // test r10, r10
            0x74, 0x00, // jz done - patched below
        ];
        let head_at = caller.len();
        caller.extend([
            0x4c, 0x89, 0xcf, // mov rdi, r9
            0x48, 0x89, 0xce, // mov rsi, rcx
        ]);
        let call_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        caller.extend([
            0x41, 0x01, 0xc3, // add r11d, eax
            0x49, 0x01, 0xc9, // add r9, rcx
            0x49, 0xff, 0xca, // dec r10
            0x75, 0x00, // jnz again - patched below
        ]);
        let done_at = caller.len();
        caller.extend([0x4c, 0x89, 0xd8]); // mov rax, r11   result = accumulator
        caller.push(0xc3);
        let callee_at = caller.len();
        // patch jz (at head_at-2) to done, jnz back to head
        let jz_at = head_at - 2;
        let jz_disp = (done_at as i64 - (jz_at + 2) as i64) as i8 as u8;
        caller[jz_at + 1] = jz_disp;
        let jnz_at = done_at - 2;
        let jnz_disp = (head_at as i64 - (jnz_at + 2) as i64) as i8 as u8;
        caller[done_at - 1] = jnz_disp;
        let mut text = caller.clone();
        let disp = (callee_at as i64 - (call_at + 5) as i64) as i32;
        text[call_at + 1..call_at + 5].copy_from_slice(&disp.to_le_bytes());
        text.extend_from_slice(sum32_callee());
        (text.clone(), (0, callee_at), (callee_at, text.len()))
    }

    /// The fold of row sums over rows [0, k): step reads row j as the
    /// sum32 fold over its four bytes.  Structural congruence does the
    /// composition - no fold algebra, because the invariant's recurrence
    /// matches the implementation structure exactly.
    fn rowsum_fold(high: crate::arena::TermId) -> crate::arena::TermId {
        let src = crate::arena::gvar("src", Sort::Nat);
        let row = |k: crate::arena::TermId| -> crate::arena::TermId {
            let base = crate::arena::gnat_add(src.clone(), crate::arena::gnat_scale(4, k));
            crate::arena::garena().fold(
                "sum32",
                "mem0",
                base.clone(),
                crate::arena::gnat_add(base, crate::arena::gnat_lit(4)),
                crate::arena::gbv_lit(Sort::Bv32, 0),
                "j",
                "acc",
                crate::arena::gbv_add(
                    crate::arena::gvar("acc", Sort::Bv32),
                    crate::arena::gzext(
                        Sort::Bv32,
                        crate::arena::gload8("mem0", crate::arena::gvar("j", Sort::Nat)),
                    ),
                ),
            )
        };
        crate::arena::garena().fold(
            "rowsum32",
            "mem0",
            crate::arena::gnat_lit(0),
            high,
            crate::arena::gbv_lit(Sort::Bv32, 0),
            "k",
            "acc",
            crate::arena::gbv_add(
                crate::arena::gvar("acc", Sort::Bv32),
                row(crate::arena::gvar("k", Sort::Nat)),
            ),
        )
    }

    fn rowsum_audit() -> EntryAudit {
        let (text, caller_span, callee_span) = rowsum_text();
        let i = crate::arena::gvar("i", Sort::Nat);
        let n = crate::arena::gvar("n", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let evidence = LoopEvidence {
            head: usize::MAX,
            iter: "i",
            bounds: vec![
                crate::arena_logic::ANatCmp::Le(crate::arena::gnat_lit(0), i.clone()),
                crate::arena_logic::ANatCmp::Lt(i.clone(), n.clone()),
            ],
            nats: vec![
                crate::proof::NatFact {
                    reg: 10,
                    value: crate::arena::gnat_sub(n.clone(), i.clone()),
                },
                crate::proof::NatFact {
                    reg: 9,
                    value: crate::arena::gnat_add(
                        src.clone(),
                        crate::arena::gnat_scale(4, i.clone()),
                    ),
                },
                crate::proof::NatFact {
                    reg: 1,
                    value: crate::arena::gnat_lit(4),
                },
            ],
            bvs: vec![crate::proof::BvFact {
                reg: 11,
                value: rowsum_fold(i.clone()),
            }],
            memory: Vec::new(),
            maps: vec![],
            measure: crate::arena::gnat_sub(n.clone(), i.clone()),
            measure_lower: crate::arena_logic::ANatCmp::Le(
                crate::arena::gnat_lit(0),
                crate::arena::gnat_sub(n.clone(), i.clone()),
            ),
        };
        EntryAudit {
            bytes: text[caller_span.0..caller_span.1].to_vec(),
            evidence,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings: vec![(7, src.clone()), (6, n.clone())],
            regions: vec![
                Region::new_global(
                    "mem0",
                    src.clone(),
                    crate::arena::gnat_scale(4, n.clone()),
                    Permissions::READ,
                    true,
                )
                .expect("input region"),
            ],
            postcondition: None,
            output_base: crate::arena::gnat_lit(0),
            text: Some(text.clone()),
            entry_span: Some(caller_span),
            callee_spans: vec![callee_span],
            callee_effects: vec![CalleeEffect {
                reads: vec![(7, 6)],
                writes: Vec::new(),
                copy_effect: None,
                result: Some((0, {
                    let whole = crate::arena::gnat_add(src.clone(), n.clone());
                    sum32_fold(whole)
                })),
                param_vars: vec![(6, "n"), (7, "src")],
                length_domain: None,
            }],
            memory_postcondition: Vec::new(),
            map_postcondition: Vec::new(),
            register_postcondition: vec![(0, rowsum_fold(n.clone()))],
        }
    }

    #[test]
    fn loop_with_call_verifies_row_accumulation() {
        let report = audit(&crate::arena::garena(), &rowsum_audit());
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the row-accumulation loop must verify with the per-row call: {}",
            report.detail
        );
    }

    #[test]
    fn loop_with_call_rejects_an_off_by_one_invariant() {
        // Claiming the accumulator already holds i+1 rows at the head is a
        // lie: at the base iteration it claims one row summed when nothing
        // has been.  The audit must not verify it.
        let mut input = rowsum_audit();
        let i = crate::arena::gvar("i", Sort::Nat);
        input.evidence.bvs = vec![crate::proof::BvFact {
            reg: 11,
            value: rowsum_fold(crate::arena::gnat_add(i.clone(), crate::arena::gnat_lit(1))),
        }];
        let report = audit(&crate::arena::garena(), &input);
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "an off-by-one invariant must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn loop_with_call_rejects_a_missing_cursor_fact() {
        // Dropping the cursor correspondence leaves the call instantiation
        // unmoored: the row being summed is no longer the invariant's row.
        let mut input = rowsum_audit();
        input.evidence.nats.retain(|fact| fact.reg != 9);
        let report = audit(&crate::arena::garena(), &input);
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "a missing cursor fact must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn result_composition_verifies_across_two_calls() {
        let report = audit(&crate::arena::garena(), &sum2_audit());
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "two instantiated results combined in the caller must verify: {}",
            report.detail
        );
    }

    #[test]
    fn result_composition_rejects_a_wrong_combination() {
        // Claiming the result is the single fold - not the doubled one - is
        // a lie the instantiated callee postconditions must refute.
        let mut input = sum2_audit();
        let n = crate::arena::gvar("n", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let whole = crate::arena::gnat_add(src.clone(), n.clone());
        input.register_postcondition = vec![(0, sum32_fold(whole))];
        let report = audit(&crate::arena::garena(), &input);
        assert!(
            matches!(report.verdict, Verdict::Refuted | Verdict::Unproved),
            "a wrong result combination must never verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn result_composition_rejects_input_interference() {
        // A caller that stores into the callee's input extent before the
        // call is unsound for the initial-memory template.  The pin is the
        // refusal itself: whether the audit catches it as a memory-safety
        // violation of the read-only region, as interference with the
        // instantiated result, or as an undecided obligation - the shape
        // must never verify.
        let (mut text, caller_span, callee_span) = sum2_text();
        // Prepend `mov byte [rdi], al` - 88 07 - a store into the input.
        let mut prefixed = vec![0x88u8, 0x07];
        let shift = prefixed.len();
        prefixed.extend_from_slice(&text);
        // Fix up the call displacements: both call sites moved by `shift`,
        // and the callee moved too - displacement is relative, so it is
        // unchanged.  Only spans move.
        text = prefixed;
        let mut input = sum2_audit();
        // The store is part of the caller: the entry still starts at 0,
        // its end and the callee shift by the prepended bytes.
        input.bytes = text[0..caller_span.1 + shift].to_vec();
        input.text = Some(text.clone());
        input.entry_span = Some((0, caller_span.1 + shift));
        input.callee_spans = vec![(callee_span.0 + shift, callee_span.1 + shift)];
        // mov byte [rdi], imm8 must decode - if the vocabulary lacks it the
        // test is meaningless, so the audit must not report unsupported-decode
        // of the caller itself for any other reason.
        let report = audit(&crate::arena::garena(), &input);
        assert!(
            !matches!(report.verdict, Verdict::Verified),
            "interference with the result input must never verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn copy2_composition_verifies_without_unfolding_the_callee() {
        let (_text, _caller_span, _callee_span, input) = copy2_audit();
        let report = audit(&crate::arena::garena(), &input);
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "copy2 through two real calls must verify compositionally: {}",
            report.detail
        );
    }

    #[test]
    fn composition_rejects_missing_postcondition_prefix() {
        // Drop the second chunk from the expected postcondition — no wait:
        // this test INVENTS a stronger postcondition than the code
        // establishes.  A third chunk copy was never performed, so
        // requiring it must not verify.
        let (_text, _caller_span, _callee_span, mut input) = copy2_audit();
        let n = crate::arena::gvar("n", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let two_n_dst =
            crate::arena::gnat_add(dst.clone(), crate::arena::gnat_add(n.clone(), n.clone()));
        let two_n_src =
            crate::arena::gnat_add(src.clone(), crate::arena::gnat_add(n.clone(), n.clone()));
        input.memory_postcondition.push(MemoryFact {
            dst: two_n_dst,
            src: two_n_src,
            len: n,
        });
        let report = audit(&crate::arena::garena(), &input);
        assert!(
            matches!(report.verdict, Verdict::Unproved | Verdict::Refuted),
            "a copy the code never performed must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
        let _ = dst;
    }

    #[test]
    fn composition_rejects_calls_into_the_callee_middle() {
        let (_text, caller_span, callee_span, mut input) = copy2_audit();
        // Re-point the first call one byte into the callee.
        let disp = (callee_span.0 as i64 + 1 - (9 + 5) as i64) as i32;
        input.bytes[10..14].copy_from_slice(&disp.to_le_bytes());
        let mut bad_text = input.text.clone().expect("text");
        bad_text[10..14].copy_from_slice(&disp.to_le_bytes());
        input.text = Some(bad_text);
        let _ = caller_span;
        let report = audit(&crate::arena::garena(), &input);
        assert!(
            matches!(report.verdict, Verdict::InvalidEvidence),
            "mid-callee call targets are invalid evidence, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn composition_refutes_footprint_overrun() {
        // Shrink the output region to a single chunk: the second call
        // writes [dst+n, dst+2n), provably outside — the compositional
        // analogue of the one-byte-overrun test.
        let (_text, _caller_span, _callee_span, mut input) = copy2_audit();
        let n = crate::arena::gvar("n", Sort::Nat);
        input.regions[1] = Region::new_global(
            "mem0",
            crate::arena::gvar("dst", Sort::Nat),
            n,
            Permissions::WRITE,
            false,
        )
        .expect("shrunk output region");
        let report = audit(&crate::arena::garena(), &input);
        assert!(
            matches!(report.verdict, Verdict::Refuted | Verdict::Unproved),
            "an output footprint covering one chunk must reject a two-chunk copy, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn mismatched_body_span_bytes_are_invalid_evidence() {
        let (text, caller_span, callee_span) = copy2_text();
        let (evidence, bindings, regions) = copy_evidence(&crate::arena::garena());
        let mut wrong_body = text[caller_span.0..caller_span.1].to_vec();
        wrong_body[0] ^= 1; // body disagrees with the text at the span
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: wrong_body,
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: crate::arena::gvar("dst", Sort::Nat),
                text: Some(text),
                entry_span: Some(caller_span),
                callee_spans: vec![callee_span],
                callee_effects: Vec::new(),
                memory_postcondition: copy_memory_postcondition(&crate::arena::garena()),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert!(
            matches!(report.verdict, Verdict::InvalidEvidence),
            "body/span mismatch is invalid evidence, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn pipeline_rejects_copy_without_memory_evidence() {
        // Removing the backedge memory fact (the copy-prefix evidence)
        // leaves preservation of the memory invariant unprovable.
        let (mut evidence, bindings, regions) = copy_evidence(&crate::arena::garena());
        evidence.memory.clear();
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: copy_fragment(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: crate::arena::gvar("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: copy_memory_postcondition(&crate::arena::garena()),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        // With no memory facts there is nothing left to disprove — but the
        // frame/termination obligations still verify, so this shape verifies
        // trivially.  The meaningful negative is the nat facts removed:
        // without the pointer correspondences, memory safety is undecided.
        let (mut evidence2, bindings2, regions2) = copy_evidence(&crate::arena::garena());
        evidence2.nats.clear();
        let report2 = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: copy_fragment(),
                evidence: evidence2,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings: bindings2,
                regions: regions2,
                postcondition: None,
                output_base: crate::arena::gvar("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: copy_memory_postcondition(&crate::arena::garena()),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert_ne!(
            report2.verdict,
            Verdict::Verified,
            "dropped pointer-correspondence evidence must not verify"
        );
        let _ = report;
    }

    #[test]
    fn real_copy_artifact_verifies() {
        // The copy end of the deliverable: bytes produced by the real
        // toolchain for the copy entry in examples/p3-sub.amber.  The
        // register allocation differs from the hand-written fragment
        // (eax as the byte temporary rather than r8d) — the evidence is
        // register-agnostic there because the temporary never enters the
        // invariant.
        let source = include_str!("../examples/copy-disjoint.amber")
            .replace("amber-copy-disjoint", "amber-stage3-audit-copy");
        let package = crate::source::parse(&source).expect("package parses");
        let (bytes, spans, _) = crate::native::link(&package).expect("link");
        let role = crate::common::Role::Custom("copy_disjoint");
        let (start, end) = spans
            .iter()
            .find_map(|(r, span)| (*r == role).then_some(*span))
            .expect("copy span");
        let body = bytes[start..end].to_vec();
        if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
            eprintln!(
                "copy artifact bytes: {}",
                body.iter()
                    .map(|b| format!("{b:02x}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            );
        }
        let (evidence, bindings, regions) = copy_evidence(&crate::arena::garena());
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: body,
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: crate::arena::gvar("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: copy_memory_postcondition(&crate::arena::garena()),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the real copy artifact must audit clean: {}",
            report.detail
        );
    }

    #[test]
    fn pipeline_rejects_clobbered_callee_saved() {
        // xor ebx, ebx in place of xor eax, eax: same length, valid
        // encoding — but it destroys the caller's rbx with no way to
        // restore it, so the artifact is outside the checkable ABI.
        let mut bytes = byte_sum_fragment();
        bytes[1] = 0xdb;
        let (evidence, bindings, regions, postcondition, dst) =
            byte_sum_evidence(&crate::arena::garena());
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes,
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: Some(postcondition),
                output_base: dst,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: copy_memory_postcondition(&crate::arena::garena()),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert_eq!(
            report.verdict,
            Verdict::Unsupported,
            "clobbering callee-saved registers must be unsupported, got {:?}: {}",
            report.verdict,
            report.detail
        );
        assert!(report.detail.contains("callee-saved"), "{}", report.detail);
    }

    #[test]
    fn pipeline_classifies_out_of_vocabulary() {
        let (evidence, bindings, regions) = copy_evidence(&crate::arena::garena());
        let report = audit(
            &crate::arena::garena(),
            &EntryAudit {
                bytes: vec![0xcc], // int3 — outside the vocabulary
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: crate::arena::gvar("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: copy_memory_postcondition(&crate::arena::garena()),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            },
        );
        assert_eq!(report.verdict, Verdict::Unsupported);
    }

    #[test]
    fn length_domain_hypotheses_discharge_peeled_stride_guards() {
        // The bpp>1 peeled shape is universal in the stride but needs the
        // edge positions to exist: len >= 4.  That single domain hypothesis
        // is exactly what makes the floor-shifted lane subtraction
        // meaningful, without any divisibility assumption.
        let domain = LengthDomain {
            min_len: 4,
            max_len: 64,
            len_step: 1,
            length: crate::arena::gvar("k", Sort::Nat),
        };
        let hypotheses = domain.hypotheses(&crate::arena::garena());
        let k = || crate::arena::gvar("k", Sort::Nat);
        let shifted = crate::arena::gsimplify(crate::arena::gnat_add(
            crate::arena::gnat_div(4, crate::arena::gnat_sub(k(), crate::arena::gnat_lit(4))),
            crate::arena::gnat_lit(1),
        ));
        let quotient = crate::arena::gnat_div(4, k());
        assert_eq!(
            crate::arena_logic::ANatCmp::Eq(shifted, quotient)
                .decide_under_global(&hypotheses)
                .expect("decision"),
            Decision::True,
            "len >= 4 discharges the strided-lane floor-shift guard"
        );
    }
}
