//! Symbolic execution of decoded x86-64 instructions over the typed logic
//! (Stage 3, item B3 core).
//!
//! Every instruction in the `x86.rs` vocabulary is an exact state
//! transformer: 32-bit writes zero the upper half, inc/dec do not write CF,
//! branch conditions read exactly the flags their last writer set.  Nothing
//! is approximated silently — when the executor cannot represent an effect
//! exactly it is `unsupported`, never guessed.
//!
//! The machine/integer correspondence is explicit, per the design document:
//! each register may carry a natural interpretation (`nats`) asserting its
//! unsigned 64-bit value equals a natural term.  The correspondence is only
//! propagated when no-wrap is exact, and every propagation that needs a
//! side condition emits it as an obligation rather than assuming it.

use crate::logic::{Decision, NatCmp, Sort, Term};
use crate::x86::{CmovCondition, Insn};
use std::rc::Rc;

/// The zero-flag state: ZF holds iff this bitvector term is zero.  Every
/// flag-writing instruction in the vocabulary sets ZF from its result, so
/// a single source term is exact.  `nat` is the natural interpretation of
/// the same value when one exists — branch decisions use it, because zero
/// tests on naturals are decidable in the linear fragment while bitvector
/// equality in general is not.
#[derive(Debug, Clone)]
pub struct ZfSource {
    pub bv: Term,
    pub nat: Option<Term>,
}

/// One recorded memory write: byte address (natural) and value (bv8).
#[derive(Debug, Clone)]
pub struct Write {
    pub address: Term,
    pub value: Term,
    /// Which contract region extent this write is provably inside,
    /// decided once at store time.  Hypotheses only grow along a path,
    /// so a positive decision at store time stays valid at every later
    /// read on that path; None means undecided (conservative).
    pub region: Option<usize>,
}

/// A memory access obligation emitted during execution: the driver
/// discharges these against the contract's region footprint, under the
/// path hypotheses in scope at the access point.
#[derive(Debug, Clone)]
pub struct AccessObligation {
    pub memory: &'static str,
    pub address: Term,
    pub length: Term,
    pub write: bool,
    /// For a read, the exact load-resolution proof established that the
    /// byte comes from memory this execution previously wrote (directly,
    /// or inductively through a copy/map summary).  Such a read observes
    /// no uninitialized input state; it may be checked as write-before-read
    /// inside a writable region.  Reads falling through to initial memory
    /// leave this false and keep the ordinary initialized-region rule.
    pub proven_written: bool,
    /// Hypotheses in scope at the access point (loop-invariant bounds).
    pub hypotheses: Vec<NatCmp>,
    pub at: usize,
}

/// A no-wrap proof obligation emitted when a natural correspondence is
/// maintained through 64-bit arithmetic.  The correspondence `BvToNat
/// equals m` is exact only while `m` stays inside the machine word: the
/// arithmetic itself is mod 2^64, so carrying the natural reading across
/// an increment is sound only if the mathematical result still fits.
/// The checker discharges these under the hypotheses in scope at the
/// arithmetic point, plus the ambient fact that no memory object reaches
/// the top of the address space.
#[derive(Debug, Clone)]
pub struct ArithObligation {
    /// The fitting condition, e.g. `m + 1 <= u64::MAX` for an increment.
    pub condition: crate::logic::NatCmp,
    /// Hypotheses in scope at the arithmetic point.
    pub hypotheses: Vec<NatCmp>,
    pub at: usize,
}

/// A copy-prefix summary: bytes `[dst, dst+len)` of the current memory
/// equal bytes `[src, src+len)` of the initial memory.  This is the exact
/// summarization a copy loop invariant induces — memory contents over a
/// symbolic-length prefix cannot be enumerated, but their provenance is
/// exact.
#[derive(Debug, Clone)]
pub struct PrefixCopy {
    pub dst: Term,
    pub src: Term,
    pub len: Term,
}

/// An in-scope pointwise map summary: bytes `[dst, dst+len)` of current
/// memory carry, position by position, the content expression with the
/// position variable bound.  Parallel to PrefixCopy so the copy-only
/// provenance machinery never encounters one.
#[derive(Debug, Clone)]
pub struct PrefixMap {
    pub dst: Term,
    pub len: Term,
    pub var: &'static str,
    pub expr: Term,
}

/// Memory ranges a term reads, as `(low, high)` natural pairs: every
/// fold range, and every bare byte read as a one-byte range.  The result
/// template interference analysis is over these ranges - after fold
/// relocation the remaining reads are exactly the ones still dependent on
/// memory as it stood at the call instant.
/// The single meaning of "what byte lives at this address now", shared
/// by instruction reads, invariant validation and exit-goal checking.
/// Before this unification the instruction-read path resolved through
/// writes, copy prefixes, map prefixes and call shadows, while the
/// exit-goal scan consulted the write log alone and treated everything
/// else as initial memory - a byte overwritten through a summarized copy
/// could read as its initial contents there, which is not an
/// approximation but a wrong value.
#[derive(Debug, Clone)]
pub enum ByteResolution {
    /// The byte is exactly this value, justified by the execution's own
    /// writes or by an inductive write summary (copy prefix or map
    /// prefix).  The term may read initial memory at shifted positions -
    /// that is exact, not approximate.
    Written(Term),
    /// Every write, prefix and shadow provably misses the address: the
    /// byte is exactly the initial memory contents.  This is not an
    /// approximation either - memory the execution never touches does
    /// not change - but the miss proof is part of the meaning, not an
    /// assumption.
    Initial,
    /// The byte lies inside an opaque call footprint: a call may have
    /// written anything there.
    Shadowed,
    /// Aliasing or membership arithmetic was undecidable somewhere along
    /// the resolution - the byte might be written or initial and this
    /// execution cannot tell which.  Consumers never guess: reads are
    /// unsupported, exit goals unproved.
    Unresolvable,
}

pub fn memory_ranges_of(term: &Term) -> Vec<(Term, Term)> {
    let mut ranges = Vec::new();
    collect_memory_ranges(term, &mut ranges);
    ranges
}

fn collect_memory_ranges(term: &Term, ranges: &mut Vec<(Term, Term)>) {
    collect_memory_ranges_under(term, ranges, None);
}

fn collect_memory_ranges_under(
    term: &Term,
    ranges: &mut Vec<(Term, Term)>,
    fold_binder: Option<&'static str>,
) {
    match term {
        Term::Fold {
            low,
            high,
            step,
            init,
            step_var,
            ..
        } => {
            ranges.push(((**low).clone(), (**high).clone()));
            collect_memory_ranges_under(step, ranges, Some(step_var));
            collect_memory_ranges_under(init, ranges, fold_binder);
            collect_memory_ranges_under(low, ranges, fold_binder);
            collect_memory_ranges_under(high, ranges, fold_binder);
        }
        Term::Load8(_, index) => {
            // A load at the fold binder is the per-index read the range
            // already accounts for; every other load is a dependency of
            // its own.
            let at_binder = matches!(
                (fold_binder, index.as_ref()),
                (Some(name), Term::Var(var, Sort::Nat)) if *var == name
            );
            if !at_binder {
                let end = Term::NatAdd(Rc::new((**index).clone()), Rc::new(Term::NatLit(1)));
                ranges.push(((**index).clone(), end));
            }
            collect_memory_ranges_under(index, ranges, fold_binder);
        }
        // Every other variant descends through the shared exhaustive
        // child enumeration: comparisons, selects, divisions and literals
        // cannot hide a memory dependency from the interference analysis.
        // A wildcard arm here once let BvUlt/BvUle/BvSelect/NatDiv drop
        // their children's reads — a silent hole in exactly the analysis
        // that justifies instantiating results over initial memory.
        other => {
            for child in other.children() {
                collect_memory_ranges_under(child, ranges, fold_binder);
            }
        }
    }
}

/// Relocate folds whose range exactly matches the destination range of a
/// copy prefix in scope: the bytes in that range are byte-for-byte the
/// prefix's source bytes of the initial memory, so the fold over memory
/// at the call instant equals the fold over the initial memory at the
/// source range.  The equality itself is inductive - pointwise-equal
/// ranges fold equally by induction on the range - and is a trusted rule
/// of the fold calculus here, exactly the status of the unfold rules.
/// Anything short of an exact match is left in place, where the
/// interference analysis treats it as at-call memory.
pub fn relocate_folds(
    term: &Term,
    prefixes: &[PrefixCopy],
    hypotheses: &[crate::logic::NatCmp],
) -> Result<Term, String> {
    use crate::logic::NatCmp;
    Ok(match term {
        Term::Fold {
            recurrence,
            memory,
            low,
            high,
            init,
            step_var,
            acc_var,
            step,
        } => {
            let mut relocated_low = (**low).clone();
            let mut relocated_high = (**high).clone();
            for prefix in prefixes {
                let same_low =
                    NatCmp::Eq((**low).clone(), prefix.dst.clone()).decide_under(hypotheses)?;
                let prefix_high =
                    Term::NatAdd(Rc::new(prefix.dst.clone()), Rc::new(prefix.len.clone()));
                let same_high =
                    NatCmp::Eq((**high).clone(), prefix_high).decide_under(hypotheses)?;
                if same_low == Decision::True && same_high == Decision::True {
                    relocated_low = prefix.src.clone();
                    relocated_high =
                        Term::NatAdd(Rc::new(prefix.src.clone()), Rc::new(prefix.len.clone()));
                    break;
                }
            }
            Term::Fold {
                recurrence,
                memory,
                low: Rc::new(relocate_folds(&relocated_low, prefixes, hypotheses)?),
                high: Rc::new(relocate_folds(&relocated_high, prefixes, hypotheses)?),
                init: Rc::new(relocate_folds(init, prefixes, hypotheses)?),
                step_var,
                acc_var,
                step: step.clone(),
            }
        }
        Term::Zext(sort, inner) => {
            Term::Zext(*sort, Rc::new(relocate_folds(inner, prefixes, hypotheses)?))
        }
        Term::Trunc(sort, inner) => {
            Term::Trunc(*sort, Rc::new(relocate_folds(inner, prefixes, hypotheses)?))
        }
        Term::NatToBv(sort, inner) => {
            Term::NatToBv(*sort, Rc::new(relocate_folds(inner, prefixes, hypotheses)?))
        }
        Term::BvToNat(inner) => {
            Term::BvToNat(Rc::new(relocate_folds(inner, prefixes, hypotheses)?))
        }
        Term::BvShr(inner, k) => {
            Term::BvShr(Rc::new(relocate_folds(inner, prefixes, hypotheses)?), *k)
        }
        Term::NatAdd(a, b) => Term::NatAdd(
            Rc::new(relocate_folds(a, prefixes, hypotheses)?),
            Rc::new(relocate_folds(b, prefixes, hypotheses)?),
        ),
        Term::NatSub(a, b) => Term::NatSub(
            Rc::new(relocate_folds(a, prefixes, hypotheses)?),
            Rc::new(relocate_folds(b, prefixes, hypotheses)?),
        ),
        Term::NatScale(k, inner) => {
            Term::NatScale(*k, Rc::new(relocate_folds(inner, prefixes, hypotheses)?))
        }
        Term::BvAdd(a, b) => Term::BvAdd(
            Rc::new(relocate_folds(a, prefixes, hypotheses)?),
            Rc::new(relocate_folds(b, prefixes, hypotheses)?),
        ),
        Term::BvSub(a, b) => Term::BvSub(
            Rc::new(relocate_folds(a, prefixes, hypotheses)?),
            Rc::new(relocate_folds(b, prefixes, hypotheses)?),
        ),
        Term::BvXor(a, b) => Term::BvXor(
            Rc::new(relocate_folds(a, prefixes, hypotheses)?),
            Rc::new(relocate_folds(b, prefixes, hypotheses)?),
        ),
        Term::BvAnd(a, b) => Term::BvAnd(
            Rc::new(relocate_folds(a, prefixes, hypotheses)?),
            Rc::new(relocate_folds(b, prefixes, hypotheses)?),
        ),
        Term::BvUlt(a, b) => Term::BvUlt(
            Rc::new(relocate_folds(a, prefixes, hypotheses)?),
            Rc::new(relocate_folds(b, prefixes, hypotheses)?),
        ),
        Term::BvUle(a, b) => Term::BvUle(
            Rc::new(relocate_folds(a, prefixes, hypotheses)?),
            Rc::new(relocate_folds(b, prefixes, hypotheses)?),
        ),
        Term::BvSelect(c, t, e) => Term::BvSelect(
            Rc::new(relocate_folds(c, prefixes, hypotheses)?),
            Rc::new(relocate_folds(t, prefixes, hypotheses)?),
            Rc::new(relocate_folds(e, prefixes, hypotheses)?),
        ),
        Term::NatScale(k, inner) => {
            Term::NatScale(*k, Rc::new(relocate_folds(inner, prefixes, hypotheses)?))
        }
        Term::NatDiv(k, inner) => {
            Term::NatDiv(*k, Rc::new(relocate_folds(inner, prefixes, hypotheses)?))
        }
        // Leaves and byte loads carry no fold underneath them: the load's
        // memory object is positional, not a range the copy calculus
        // relocates.  Every variant is named explicitly — adding a term
        // form without deciding its relocation is a compile error, never
        // a silent pass-through.
        leaf @ (Term::NatLit(_) | Term::BvLit(_, _) | Term::Var(_, _) | Term::Load8(_, _)) => {
            leaf.clone()
        }
    })
}

/// The length domain a function is verified under: the exact arithmetic
/// precondition on the length parameter — bounds and stride.  Lives here
/// because the compositional call contract carries it and the call site
/// discharges it.
#[derive(Debug, Clone)]
pub struct LengthDomain {
    pub min_len: u64,
    pub max_len: u64,
    pub len_step: u64,
    /// The length parameter term in the contract's own variables.
    pub length: Term,
}

impl LengthDomain {
    /// Exact arithmetic characterization of the declared domain in the
    /// linear-with-division fragment: min <= len <= max, and for stepped
    /// domains len = min + step*floor((len-min)/step).  The equality is
    /// exact for naturals; no modular logic or solver is involved.
    pub fn hypotheses(&self) -> Vec<NatCmp> {
        let mut out = Vec::new();
        if self.min_len > 0 {
            out.push(NatCmp::Le(Term::NatLit(self.min_len), self.length.clone()));
        }
        out.push(NatCmp::Le(self.length.clone(), Term::NatLit(self.max_len)));
        if self.len_step > 1 {
            let offset = if self.min_len == 0 {
                self.length.clone()
            } else {
                Term::NatSub(
                    Rc::new(self.length.clone()),
                    Rc::new(Term::NatLit(self.min_len)),
                )
            };
            let steps = Term::NatScale(
                self.len_step,
                Rc::new(Term::NatDiv(self.len_step, Rc::new(offset))),
            );
            let reconstructed = if self.min_len == 0 {
                steps
            } else {
                Term::NatAdd(Rc::new(Term::NatLit(self.min_len)), Rc::new(steps))
            };
            out.push(NatCmp::Eq(self.length.clone(), reconstructed));
        }
        out
    }
}

/// A callee contract for compositional call checking, expressed as data
/// over parameter registers.  Nothing in the checker branches on the
/// callee's identity: the summary is instantiated with the caller's
/// actual register values at the call site.
#[derive(Debug, Clone)]
pub struct CallContract {
    /// `(base reg, len reg)` extents the callee reads.
    pub reads: Vec<(u8, u8)>,
    /// `(base reg, len reg)` extents the callee writes.
    pub writes: Vec<(u8, u8)>,
    /// Copy effect `(dst reg, src reg, len reg)`: after the call,
    /// `[dst, dst+len)` of current memory equals `[src, src+len)` of the
    /// initial memory — the exact postcondition a verified copy callee
    /// induces, parameterized by the caller's actuals.
    pub copy_effect: Option<(u8, u8, u8)>,
    /// Registers the callee writes.  Computed from its decoded bytes,
    /// never annotated: the byte-exact audit makes this precise, and
    /// everything outside the set is preserved exactly.
    pub clobber: Vec<u8>,
    /// Integer-result template `(register, term)` in the callee's contract
    /// variables, instantiated with caller actuals at the call site.
    pub result: Option<(u8, Term)>,
    /// ABI parameter mapping `(register, variable name)` for instantiation.
    pub param_vars: Vec<(u8, &'static str)>,
    /// The callee's length-domain precondition — the caller must
    /// establish it for the actuals before the summary applies.
    pub length_domain: Option<LengthDomain>,
}

/// Compute the exact register-write set of a decoded instruction slice —
/// the clobber set a verified callee induces on its caller.
pub fn clobber_of(placed: &[crate::x86::Placed]) -> Vec<u8> {
    let mut written = Vec::new();
    for p in placed {
        // Driven by the exhaustive effects table: every register-writing
        // instruction in the vocabulary is covered by construction, and
        // a new variant that writes a register cannot be forgotten here.
        if let Some(reg) = p.insn.effects().writes {
            if !written.contains(&reg) {
                written.push(reg);
            }
        }
    }
    written
}

/// Invalidate copy-prefix facts overlapping a written extent.
/// Conservative and sound: a fact survives only when disjointness is
/// decidable — anything uncertain is dropped, never silently stale.
fn invalidate_prefixes_overlapping(
    prefixes: &mut Vec<PrefixCopy>,
    base: &Term,
    len: &Term,
    hypotheses: &[NatCmp],
) {
    let end = simplify(&Term::NatAdd(Rc::new(base.clone()), Rc::new(len.clone())));
    let mut kept = Vec::new();
    for prefix in prefixes.drain(..) {
        let pend = simplify(&Term::NatAdd(
            Rc::new(prefix.dst.clone()),
            Rc::new(prefix.len.clone()),
        ));
        // Disjoint when the write ends at or below the prefix start,
        // or starts at or above the prefix end.
        let below = NatCmp::Le(end.clone(), prefix.dst.clone()).decide_under(hypotheses);
        let above = NatCmp::Le(pend, base.clone()).decide_under(hypotheses);
        let disjoint = matches!(below, Ok(Decision::True)) || matches!(above, Ok(Decision::True));
        if disjoint {
            kept.push(prefix);
        }
    }
    *prefixes = kept;
}

/// The symbolic machine state.
#[derive(Debug, Clone)]
pub struct State {
    /// 64-bit register values as bitvector terms.
    pub regs: [Term; 16],
    /// Natural interpretation per register: `Some(t)` asserts the
    /// register's unsigned value is exactly the natural `t`.
    pub nats: [Option<Term>; 16],
    pub zf: Option<ZfSource>,
    /// SF provenance: the result term whose most significant bit is exactly SF.
    pub sf: Option<Term>,
    /// CF-clear provenance: a bitvector term nonzero exactly when CF=0.
    /// None means unknown; conditional moves depending on it fail closed.
    pub cf_clear: Option<Term>,
    /// Ordered write log, newest last.
    pub writes: Vec<Write>,
    /// Copy-prefix summaries in scope (from assumed invariants).
    pub prefixes: Vec<PrefixCopy>,
    /// Map-prefix summaries in scope (from assumed invariants).
    pub map_prefixes: Vec<PrefixMap>,
    /// Strict write provenance: set by the compositional driver when the
    /// caller contract has read-write regions.  With only single-permission
    /// regions the ambient allocation separation keeps every copy source
    /// pristine without value-level proofs; with read-write memory that
    /// argument no longer applies, so copy-effect instantiation must
    /// resolve the source through in-scope prefix facts or prove it
    /// untouched, and copy arguments must be provably disjoint.  Arena
    /// layouts make these obligations linear-decidable.
    pub strict_provenance: bool,
    /// Memory access obligations in execution order.
    pub accesses: Vec<AccessObligation>,
    /// Arithmetic no-wrap obligations in execution order.
    pub arith: Vec<ArithObligation>,
    /// Opaque write extents `(base, len)` from call summaries: memory the
    /// callee may have written.  Reads overlapping a shadow are only
    /// resolvable through copy-prefix facts — falling through to the
    /// initial memory would be unsound.
    pub shadows: Vec<(Term, Term)>,
    /// Callee contracts by call target (text coordinate), installed by
    /// the driver before execution.
    pub calls: std::collections::BTreeMap<usize, CallContract>,
    /// Name of the initial memory object: reads not forwarded from the
    /// write log read this object.
    pub memory: &'static str,
    /// Contract region extents `(base, len)` in this memory object.
    /// Distinct contract regions are disjoint allocations — the ambient
    /// domain condition the compositional driver already relies on for
    /// copy-source provenance.  The write-log aliasing test uses the same
    /// separation: a write provably inside one region cannot alias a read
    /// provably inside another.  Empty means no separation reasoning,
    /// which is conservative.
    pub separation: Vec<(Term, Term)>,
}

fn bv64_lit(value: u64) -> Term {
    Term::BvLit(Sort::Bv64, value)
}

fn low32(term: &Term) -> Term {
    // trunc32(zext64(x)) is exactly x when x is already 32 bits wide.
    // Applying the collapse here keeps register values shallow: without
    // it every 32-bit operation on a register written through the
    // zero-extension discipline wraps the value in another trunc/zext
    // layer, and repeated cmov rounds build truncation towers the
    // congruence engine then has to peel apart at every comparison.
    if let Term::Zext(Sort::Bv64, inner) = term {
        if inner.sort() == Sort::Bv32 {
            return inner.as_ref().clone();
        }
    }
    Term::Trunc(Sort::Bv32, Rc::new(term.clone()))
}

fn zext64_32(term: Term) -> Term {
    Term::Zext(Sort::Bv64, Rc::new(term))
}

/// Tiny exact simplifier: only identities that are exact bitvector
/// equalities — no approximations.
pub fn simplify(term: &Term) -> Term {
    SIMP_CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let started = std::time::Instant::now();
    let out = simplify_inner(term);
    SIMP_NANOS.fetch_add(
        started.elapsed().as_nanos() as u64,
        std::sync::atomic::Ordering::Relaxed,
    );
    out
}

fn simplify_inner(term: &Term) -> Term {
    // Iterate the bottom-up pass to a fixpoint: a local rewrite can
    // expose a further reduction at the same node (trunc(zext(x))
    // collapsing exposes the addition underneath to distribution, and
    // so on).  Every rule is semantics-preserving, so any iteration
    // count is sound; the fuel bound only guards against a rewrite
    // cycle, which the narrowing disciplines rule out structurally.
    let root = Rc::new(term.clone());
    let mut current = simplify_once_rc(&root);
    for iteration in 0..32 {
        let iterstart = std::time::Instant::now();
        let next = simplify_once_rc(&current);
        if std::env::var("AMBER_DEBUG_SIMP").is_ok() {
            eprintln!(
                "simp iter {iteration}: {:?} hits={} misses={}",
                iterstart.elapsed(),
                SIMP_HITS.load(std::sync::atomic::Ordering::Relaxed),
                SIMP_MISSES.load(std::sync::atomic::Ordering::Relaxed),
            );
        }
        // Pointer equality first: an unchanged pass returns the identical
        // Rc at every node (children reuse `term.clone()`), so a fixpoint
        // is exactly pointer-stable at the root — the deep structural
        // comparison on a dag-shaped chain is only the fallback.
        // Pointer equality is the complete convergence criterion: a pass
        // that changes nothing returns the identical Rc at every node
        // (children reuse term.clone()), so pointer-stability at the root
        // is exactly a no-change pass.  The former structural comparison
        // fallback was not merely redundant but ruinous - derived equality
        // on a dag-shaped chain explores the tree expansion, which is
        // exponential in the sharing depth (the CRC round chains reference
        // the accumulator twice per round).
        // A pass that changes nothing produces a structurally identical
        // output, and the comparison is memoized pointer-pair equality -
        // linear in the dag, never the tree-expanded blowup derived
        // equality pays on these chains.  The former pointer-only check
        // could never fire: the per-node rebuild wraps every result in a
        // fresh allocation even when nothing changed, so the fixpoint
        // always ran all 32 iterations - thirty-two compounding rewrite
        // passes over every chain, which is what made hypothesis-rewritten
        // shapes explode in time and memory.
        if crate::proof::terms_equal_dag(&next, &current) {
            current = next;
            if std::env::var("AMBER_DEBUG_SIMP").is_ok() {
                eprintln!("simp converged at iteration {iteration}");
            }
            break;
        }
        current = next;
    }
    (*current).clone()
}

/// One bottom-up simplification pass, memoized on pointer identity.
/// Shared subterms - the unrolled bitwise chains reference the round
/// accumulator twice per round, an inherent dag shape - are simplified
/// exactly once per pass instead of once per tree occurrence, which is
/// the difference between linear-in-dag and exponential-in-depth work.
/// Memoization is transparent: the rewrite at each node is a pure
/// function of the node, so a hit is always the term the walk would
/// have produced.
///
/// The memo is process-wide rather than per-pass: terms are immutable
/// and share structure across thousands of symbolic-execution steps (the
/// accumulating validation chain is the load-bearing shape), so a result
/// computed at one step is exactly the result at every later step.  The
/// cache stores an owning clone of every key next to its value, so a key
/// pointer can never dangle or be reused by a different term — the
/// pointer-indexed lookup is exact, not a guess.  Growth is bounded by
/// the distinct nodes the audit actually constructs.
pub static SIMP_HITS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub static SIMP_MISSES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub static SIMP_CALLS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub static SIMP_NANOS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn simplify_once_rc(term: &Rc<Term>) -> Rc<Term> {
    use std::cell::RefCell;
    use std::collections::HashMap;
    thread_local! {
        static MEMO: RefCell<HashMap<*const Term, (Rc<Term>, Rc<Term>)>> =
            RefCell::new(HashMap::new());
    }
    fn pass(term: &Rc<Term>) -> Rc<Term> {
        let key = Rc::as_ptr(term);
        if let Some(hit) = MEMO.with(|m| m.borrow().get(&key).map(|(_, v)| v.clone())) {
            SIMP_HITS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            return hit;
        }
        SIMP_MISSES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        // recursion happens below; memo insertion after the rebuild.
        let rebuilt = match term.as_ref() {
            Term::Zext(s, inner) => {
                let ch = pass(inner);
                if Rc::ptr_eq(&ch, inner) {
                    term.clone()
                } else {
                    Rc::new(Term::Zext(*s, ch))
                }
            }
            Term::Trunc(s, inner) => {
                let ch = pass(inner);
                if Rc::ptr_eq(&ch, inner) {
                    term.clone()
                } else {
                    Rc::new(Term::Trunc(*s, ch))
                }
            }
            Term::NatToBv(s, inner) => {
                let ch = pass(inner);
                if Rc::ptr_eq(&ch, inner) {
                    term.clone()
                } else {
                    Rc::new(Term::NatToBv(*s, ch))
                }
            }
            Term::BvAdd(a, b) => {
                let (sa, sb) = (pass(a), pass(b));
                if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                    term.clone()
                } else {
                    Rc::new(Term::BvAdd(sa, sb))
                }
            }
            Term::BvSub(a, b) => {
                let (sa, sb) = (pass(a), pass(b));
                if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                    term.clone()
                } else {
                    Rc::new(Term::BvSub(sa, sb))
                }
            }
            Term::BvXor(a, b) => {
                let (sa, sb) = (pass(a), pass(b));
                if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                    term.clone()
                } else {
                    Rc::new(Term::BvXor(sa, sb))
                }
            }
            Term::BvAnd(a, b) => {
                let (sa, sb) = (pass(a), pass(b));
                if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                    term.clone()
                } else {
                    Rc::new(Term::BvAnd(sa, sb))
                }
            }
            Term::BvUlt(a, b) => {
                let (sa, sb) = (pass(a), pass(b));
                if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                    term.clone()
                } else {
                    Rc::new(Term::BvUlt(sa, sb))
                }
            }
            Term::BvUle(a, b) => {
                let (sa, sb) = (pass(a), pass(b));
                if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                    term.clone()
                } else {
                    Rc::new(Term::BvUle(sa, sb))
                }
            }
            Term::BvSelect(condition, then, otherwise) => {
                let (sc, st, se) = (pass(condition), pass(then), pass(otherwise));
                if Rc::ptr_eq(&sc, condition) && Rc::ptr_eq(&st, then) && Rc::ptr_eq(&se, otherwise)
                {
                    term.clone()
                } else {
                    Rc::new(Term::BvSelect(sc, st, se))
                }
            }
            Term::BvShr(inner, k) => {
                let ch = pass(inner);
                if Rc::ptr_eq(&ch, inner) {
                    term.clone()
                } else {
                    Rc::new(Term::BvShr(ch, *k))
                }
            }
            Term::BvToNat(inner) => {
                let ch = pass(inner);
                if Rc::ptr_eq(&ch, inner) {
                    term.clone()
                } else {
                    Rc::new(Term::BvToNat(ch))
                }
            }
            Term::NatAdd(a, b) => {
                let (sa, sb) = (pass(a), pass(b));
                if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                    term.clone()
                } else {
                    Rc::new(Term::NatAdd(sa, sb))
                }
            }
            Term::NatSub(a, b) => {
                let (sa, sb) = (pass(a), pass(b));
                if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                    term.clone()
                } else {
                    Rc::new(Term::NatSub(sa, sb))
                }
            }
            Term::NatScale(k, inner) => {
                let ch = pass(inner);
                if Rc::ptr_eq(&ch, inner) {
                    term.clone()
                } else {
                    Rc::new(Term::NatScale(*k, ch))
                }
            }
            Term::NatDiv(k, inner) => {
                let ch = pass(inner);
                if Rc::ptr_eq(&ch, inner) {
                    term.clone()
                } else {
                    Rc::new(Term::NatDiv(*k, ch))
                }
            }
            Term::Load8(memory, index) => {
                let ch = pass(index);
                if Rc::ptr_eq(&ch, index) {
                    term.clone()
                } else {
                    Rc::new(Term::Load8(memory, ch))
                }
            }
            Term::Fold {
                recurrence,
                memory,
                low,
                high,
                init,
                step_var,
                acc_var,
                step,
            } => {
                let sl = pass(low);
                let sh = pass(high);
                let si = pass(init);
                // Do not simplify the step body while it remains under the
                // fold binder.  Evidence and machine code are deliberately
                // written in machine-matching raw form; canonicalizing the
                // body here destroys that fast alignment without adding
                // power.  Once a fold is unfolded, the exposed step body is
                // simplified as an ordinary term.  Congruence can still
                // normalize open step bodies explicitly when it compares
                // two folds.
                if Rc::ptr_eq(&sl, low) && Rc::ptr_eq(&sh, high) && Rc::ptr_eq(&si, init) {
                    term.clone()
                } else {
                    Rc::new(Term::Fold {
                        recurrence,
                        memory,
                        low: sl,
                        high: sh,
                        init: si,
                        step_var,
                        acc_var,
                        step: step.clone(),
                    })
                }
            }
            _ => term.clone(),
        };
        let rewritten = order_commutative(&simplify_local(&rebuilt));
        let out = Rc::new(rewritten);
        MEMO.with(|m| {
            m.borrow_mut().insert(key, (term.clone(), out.clone()));
        });
        out
    }
    pass(term)
}

fn simplify_once(term: &Term) -> Term {
    let root = Rc::new(term.clone());
    (*simplify_once_rc(&root)).clone()
}

/// A total structural order key: the debug rendering is deterministic for
/// identical terms, and any total order suffices for canonicalization -
/// the mathematics does not depend on which order is chosen, only that
/// every comparison chooses the same one.
fn constructor_rank(term: &Term) -> u8 {
    match term {
        Term::NatLit(_) => 0,
        Term::BvLit(_, _) => 1,
        Term::Var(_, _) => 2,
        Term::NatAdd(_, _) => 3,
        Term::NatSub(_, _) => 4,
        Term::NatScale(_, _) => 5,
        Term::NatDiv(_, _) => 6,
        Term::Zext(_, _) => 7,
        Term::Trunc(_, _) => 8,
        Term::NatToBv(_, _) => 9,
        Term::BvAdd(_, _) => 10,
        Term::BvSub(_, _) => 11,
        Term::BvXor(_, _) => 12,
        Term::BvAnd(_, _) => 13,
        Term::BvUlt(_, _) => 14,
        Term::BvUle(_, _) => 15,
        Term::BvSelect(..) => 16,
        Term::BvToNat(_) => 17,
        Term::BvShr(_, _) => 18,
        Term::Load8(_, _) => 19,
        Term::Fold { .. } => 20,
    }
}

fn order_key(term: &Term) -> (u8, u64) {
    // A structural hash, memoized on pointer identity so shared dag
    // positions hash once rather than once per tree occurrence.  The hash
    // is a pure function of the term structure, so canonicalization is
    // consistent across every comparison; distinct terms colliding merely
    // keep their written order, an incompleteness the congruence checker
    // already documents - never a soundness risk, since reordering
    // commutative operands is semantics-preserving regardless of the key.
    use std::collections::HashMap;
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};
    fn combine(seed: u64, x: u64) -> u64 {
        // A cheap mixing step; exactness of the mixing is irrelevant, only
        // determinism and avalanche matter.
        let mut h = seed ^ x.wrapping_mul(0x9E3779B97F4A7C15);
        h ^= h >> 29;
        h = h.wrapping_mul(0xBF58476D1CE4E5B9);
        h ^ (h >> 32)
    }
    fn walk(term: &Rc<Term>, memo: &mut HashMap<*const Term, u64>) -> u64 {
        let key = Rc::as_ptr(term);
        if let Some(hit) = memo.get(&key) {
            return *hit;
        }
        // Natural-sorted subterms hash by their LINEAR FORM, not their
        // structure: arithmetic congruent representations (the unfold
        // substitution's (src+(i+1))-1 against the machine's src+i) must
        // order identically or the commutative canonicalization cascades
        // into divergent operand orders above them.  The linear form is
        // exact for the fragment, so equal-value arithmetic always keys
        // equal here; nonlinear residues stay opaque atoms inside it.
        if term.sort() == Sort::Nat {
            if let Ok(form) = crate::logic::LinearForm::of(term) {
                let mut h = DefaultHasher::new();
                form.constant.hash(&mut h);
                for (atom, coefficient) in &form.coefficients {
                    atom.hash(&mut h);
                    coefficient.hash(&mut h);
                }
                let value = h.finish();
                memo.insert(key, value);
                return value;
            }
        }
        let mut h = DefaultHasher::new();
        std::mem::discriminant(term.as_ref()).hash(&mut h);
        let base = h.finish();
        let value = match term.as_ref() {
            Term::NatLit(v) | Term::BvLit(_, v) => combine(base, *v),
            Term::BvShr(inner, k) => combine(combine(base, walk(inner, memo)), u64::from(*k)),
            Term::NatScale(k, inner) | Term::NatDiv(k, inner) => {
                combine(combine(base, *k), walk(inner, memo))
            }
            Term::Zext(_, inner)
            | Term::Trunc(_, inner)
            | Term::NatToBv(_, inner)
            | Term::BvToNat(inner)
            | Term::Load8(_, inner) => combine(base, walk(inner, memo)),
            Term::NatAdd(a, b)
            | Term::NatSub(a, b)
            | Term::BvAdd(a, b)
            | Term::BvSub(a, b)
            | Term::BvXor(a, b)
            | Term::BvAnd(a, b)
            | Term::BvUlt(a, b)
            | Term::BvUle(a, b) => combine(combine(base, walk(a, memo)), walk(b, memo)),
            Term::BvSelect(c, t, e) => combine(
                combine(combine(base, walk(c, memo)), walk(t, memo)),
                walk(e, memo),
            ),
            Term::Var(name, _) => {
                let mut h2 = base;
                for byte in name.bytes() {
                    h2 = combine(h2, u64::from(byte));
                }
                h2
            }
            Term::Fold {
                low,
                high,
                init,
                step,
                ..
            } => {
                let x = combine(base, walk(low, memo));
                let x = combine(x, walk(high, memo));
                let x = combine(x, walk(init, memo));
                combine(x, walk(step, memo))
            }
        };
        memo.insert(key, value);
        value
    }
    let mut memo = HashMap::new();
    let root = Rc::new(term.clone());
    (constructor_rank(term), walk(&root, &mut memo))
}

/// Canonicalize the operand order of the commutative bitvector operators.
/// Addition, xor and conjunction are commutative in every bitvector
/// width, so sorting the operands by the total order key is a
/// semantics-preserving rewrite that makes congruence independent of the
/// order a program happened to accumulate in.
fn order_commutative(term: &Term) -> Term {
    let reorder = |a: &Rc<Term>, b: &Rc<Term>| (order_key(a), order_key(b));
    match term {
        Term::BvAdd(a, b) => {
            let (ka, kb) = reorder(a, b);
            if ka > kb {
                Term::BvAdd(b.clone(), a.clone())
            } else {
                term.clone()
            }
        }
        Term::BvXor(a, b) => {
            let (ka, kb) = reorder(a, b);
            if ka > kb {
                Term::BvXor(b.clone(), a.clone())
            } else {
                term.clone()
            }
        }
        Term::BvAnd(a, b) => {
            let (ka, kb) = reorder(a, b);
            if ka > kb {
                Term::BvAnd(b.clone(), a.clone())
            } else {
                term.clone()
            }
        }
        _ => term.clone(),
    }
}

fn simplify_shallow(term: &Term) -> Term {
    simplify(term)
}

fn simplify_local(term: &Term) -> Term {
    match term {
        // Literal natural arithmetic evaluates exactly.  Subtraction is
        // partial in this logic, so it folds only when the mathematical
        // difference exists; a negative literal subtraction remains the
        // same partial term rather than silently becoming saturation.
        Term::NatAdd(a, b) => {
            if let (Term::NatLit(x), Term::NatLit(y)) = (a.as_ref(), b.as_ref()) {
                if let Some(sum) = x.checked_add(*y) {
                    return Term::NatLit(sum);
                }
            }
            // (x+c1)+c2 = x+(c1+c2): machine cursors increment one byte
            // at a time while spec arithmetic phrases the same position
            // as one constant offset - the same position, structurally
            // joined.  Addition is total, so no guard reasoning is needed.
            if let Term::NatAdd(x, d1) = a.as_ref() {
                if let (Term::NatLit(c1), Term::NatLit(c2)) = (d1.as_ref(), b.as_ref()) {
                    return Term::NatAdd(x.clone(), Rc::new(Term::NatLit(c1 + c2)));
                }
            }
            if let Term::NatAdd(x, d1) = b.as_ref() {
                if let (Term::NatLit(c1), Term::NatLit(c2)) = (d1.as_ref(), a.as_ref()) {
                    return Term::NatAdd(x.clone(), Rc::new(Term::NatLit(c1 + c2)));
                }
            }
            term.clone()
        }
        Term::NatSub(a, b) => {
            if let (Term::NatLit(x), Term::NatLit(y)) = (a.as_ref(), b.as_ref()) {
                if x >= y {
                    return Term::NatLit(x - y);
                }
            }
            // (x-a)-b = x-(a+b) for literals: meaningful exactly when
            // x >= a+b on both sides, since (x-a)-b needs x-a >= b and
            // x >= a, which is the same constraint.  Machine cursors
            // count down in unit steps while spec arithmetic phrases the
            // same offset as one subtraction; this canonicalization is
            // what joins them structurally.
            if let Term::NatSub(x, d1) = a.as_ref() {
                if let (Term::NatLit(c1), Term::NatLit(c2)) = (d1.as_ref(), b.as_ref()) {
                    return Term::NatSub(x.clone(), Rc::new(Term::NatLit(c1 + c2)));
                }
            }
            // (x+a)-b with literals: x+(a-b) when a >= b, x-(b-a) when
            // a < b.  Exact under the same meaningfulness constraint
            // x+a >= b on both readings.
            if let Term::NatAdd(x, d1) = a.as_ref() {
                if let (Term::NatLit(c1), Term::NatLit(c2)) = (d1.as_ref(), b.as_ref()) {
                    if c1 >= c2 {
                        return Term::NatAdd(x.clone(), Rc::new(Term::NatLit(c1 - c2)));
                    }
                    return Term::NatSub(x.clone(), Rc::new(Term::NatLit(c2 - c1)));
                }
            }
            term.clone()
        }
        Term::NatScale(k, inner) => {
            if let Term::NatLit(x) = inner.as_ref() {
                if let Some(product) = k.checked_mul(*x) {
                    return Term::NatLit(product);
                }
            }
            term.clone()
        }
        Term::NatDiv(stride, inner) => {
            if let Term::NatLit(x) = inner.as_ref() {
                if *stride > 0 {
                    return Term::NatLit(x / stride);
                }
            }
            // floor((x - stride*c)/stride) = floor(x/stride) - c, exact
            // even with truncating natural subtraction (exhaustively
            // verified for small strides and offsets): when x < stride*c
            // both sides truncate to zero, otherwise x = stride*q + r
            // with r < stride shifts the quotient by exactly c.  The
            // subtraction must be an exact positive multiple of the
            // stride - other divisors diverge and stay opaque.  This is
            // the strided-lane join identity: (k-bpp)/bpp becomes
            // k/bpp - 1, exposing the shared quotient atom the lane
            // congruence needs.
            let multiple_of_stride = |term: &Term| -> Option<u64> {
                match term {
                    Term::NatLit(m) if *m > 0 && m % stride == 0 => Some(m / stride),
                    Term::NatScale(scale, c) if scale == stride => {
                        if let Term::NatLit(c) = c.as_ref() {
                            if *c > 0 { Some(*c) } else { None }
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            };
            if let Term::NatSub(x, d) = inner.as_ref() {
                if let Some(c) = multiple_of_stride(d) {
                    return Term::NatSub(
                        Rc::new(Term::NatDiv(*stride, x.clone())),
                        Rc::new(Term::NatLit(c)),
                    );
                }
            }
            // floor((x + stride*c)/stride) = floor(x/stride) + c.  Unlike
            // the subtraction form this needs no guard at all: natural
            // addition is total and exact.  Peeled lane loops count
            // iterations from zero while their byte position is i+bpp, so
            // this direction is the one their unfolding join uses.
            if let Term::NatAdd(a, b) = inner.as_ref() {
                let shifted = [(a, b), (b, a)].iter().find_map(|(x, d)| {
                    multiple_of_stride(d).map(|c| {
                        Term::NatAdd(
                            Rc::new(Term::NatDiv(*stride, (*x).clone())),
                            Rc::new(Term::NatLit(c)),
                        )
                    })
                });
                if let Some(shifted) = shifted {
                    return shifted;
                }
            }
            term.clone()
        }
        Term::BvXor(a, b) if Rc::ptr_eq(a, b) || a == b => {
            let width = a.sort().bv_width().unwrap_or(64);
            Term::BvLit(
                match width {
                    8 => Sort::Bv8,
                    32 => Sort::Bv32,
                    _ => Sort::Bv64,
                },
                0,
            )
        }
        Term::BvAnd(a, b) if Rc::ptr_eq(a, b) || a == b => (**a).clone(),
        // 1 ^ (x & 1) is exactly the zero test of the low bit: the
        // conjunction is a zero/one bit, so xor-with-one flips it -
        // the same value as ule(bit, 0), which is the form spec
        // validity chains canonicalize into.  Exact at every width.
        Term::BvXor(a, b)
            if matches!(a.as_ref(), Term::BvLit(_, 1))
                != matches!(b.as_ref(), Term::BvLit(_, 1)) =>
        {
            let conj = if matches!(a.as_ref(), Term::BvLit(_, 1)) {
                b
            } else {
                a
            };
            if let Term::BvAnd(x, d) = conj.as_ref() {
                if matches!(x.as_ref(), Term::BvLit(_, 1))
                    || matches!(d.as_ref(), Term::BvLit(_, 1))
                {
                    return Term::BvUle(conj.clone(), Rc::new(Term::BvLit(conj.sort(), 0)));
                }
            }
            term.clone()
        }
        Term::NatToBv(sort, inner) => {
            // nat2bv is a modular-ring homomorphism: distribution over
            // natural addition is exact always, and over natural subtraction
            // exact whenever the subtraction is meaningful (the rewrite only
            // needs the conditional direction - a defined left side implies
            // the same value on the total right side).  This canonicalizes
            // nat2bv(n-45) toward nat2bv(n)-45, joining the spec form
            // 11+(nat2bv(n)-56) through the ring algebra above.
            let width = sort.bv_width().unwrap_or(64);
            if let Term::NatSub(x, d) = inner.as_ref() {
                if let Term::NatLit(k) = d.as_ref() {
                    return Term::BvSub(
                        Rc::new(Term::NatToBv(*sort, x.clone())),
                        Rc::new(Term::BvLit(*sort, k & width_mask(width))),
                    );
                }
            }
            if let Term::NatAdd(x, d) = inner.as_ref() {
                for (base, lit) in [(x, d), (d, x)] {
                    if let Term::NatLit(k) = lit.as_ref() {
                        return Term::BvAdd(
                            Rc::new(Term::NatToBv(*sort, base.clone())),
                            Rc::new(Term::BvLit(*sort, k & width_mask(width))),
                        );
                    }
                }
            }
            term.clone()
        }
        Term::BvAdd(a, b) => {
            if let (Term::BvLit(s, x), Term::BvLit(_, y)) = (a.as_ref(), b.as_ref()) {
                let mask = width_mask(s.bv_width().unwrap_or(64));
                return Term::BvLit(*s, x.wrapping_add(*y) & mask);
            }
            if matches!(b.as_ref(), Term::BvLit(_, 0)) {
                return (**a).clone();
            }
            if matches!(a.as_ref(), Term::BvLit(_, 0)) {
                return (**b).clone();
            }
            // Modular ring algebra with literals is exact in every bitvector
            // ring: k1 + (x - k2) = x + (k1 - k2), no side conditions.  This
            // is what joins spec arithmetic phrased as 11+(nat2bv(n)-56)
            // with the nat2bv-distributed machine form nat2bv(n)-45.
            for (lit, sub) in [(a, b), (b, a)] {
                if let (Term::BvLit(ls, k1), Term::BvSub(x, d)) = (lit.as_ref(), sub.as_ref()) {
                    if let Term::BvLit(_, k2) = d.as_ref() {
                        let w = ls.bv_width().unwrap_or(64);
                        let mask = width_mask(w);
                        let (k1, k2) = (k1 & mask, k2 & mask);
                        if k2 >= k1 {
                            return Term::BvSub(x.clone(), Rc::new(Term::BvLit(*ls, k2 - k1)));
                        }
                        return Term::BvAdd(x.clone(), Rc::new(Term::BvLit(*ls, k1 - k2)));
                    }
                }
                if let (Term::BvLit(ls, k1), Term::BvAdd(x, d)) = (lit.as_ref(), sub.as_ref()) {
                    if let Term::BvLit(_, k2) = d.as_ref() {
                        let w = ls.bv_width().unwrap_or(64);
                        let mask = width_mask(w);
                        return Term::BvAdd(
                            x.clone(),
                            Rc::new(Term::BvLit(*ls, (k1 & mask).wrapping_add(k2 & mask) & mask)),
                        );
                    }
                }
            }
            term.clone()
        }
        Term::BvSub(a, b) => {
            if let (Term::BvLit(s, x), Term::BvLit(_, y)) = (a.as_ref(), b.as_ref()) {
                let mask = width_mask(s.bv_width().unwrap_or(64));
                return Term::BvLit(*s, x.wrapping_sub(*y) & mask);
            }
            if let Term::BvLit(_, 0) = b.as_ref() {
                return (**a).clone();
            }
            // (x-k1)-k2 = x-(k1+k2) in the modular ring - exact always.
            if let Term::BvSub(x, d1) = a.as_ref() {
                if let (Term::BvLit(ls, k1), Term::BvLit(_, k2)) = (d1.as_ref(), b.as_ref()) {
                    let w = ls.bv_width().unwrap_or(64);
                    let mask = width_mask(w);
                    return Term::BvSub(
                        x.clone(),
                        Rc::new(Term::BvLit(*ls, (k1 & mask).wrapping_add(k2 & mask) & mask)),
                    );
                }
            }
            if matches!(b.as_ref(), Term::BvLit(_, 0)) {
                return (**a).clone();
            }
            term.clone()
        }
        Term::BvUlt(a, b) => {
            if let (Term::BvLit(s, x), Term::BvLit(_, y)) = (a.as_ref(), b.as_ref()) {
                let mask = width_mask(s.bv_width().unwrap_or(64));
                return Term::BvLit(*s, u64::from((x & mask) < (y & mask)));
            }
            if a == b {
                return Term::BvLit(a.sort(), 0);
            }
            term.clone()
        }
        Term::BvUle(a, b) => {
            if let (Term::BvLit(s, x), Term::BvLit(_, y)) = (a.as_ref(), b.as_ref()) {
                let mask = width_mask(s.bv_width().unwrap_or(64));
                return Term::BvLit(*s, u64::from((x & mask) <= (y & mask)));
            }
            if a == b {
                return Term::BvLit(a.sort(), 1);
            }
            // Zero is the unsigned minimum at every width: 0 <=u x always.
            if matches!(a.as_ref(), Term::BvLit(_, 0)) {
                return Term::BvLit(a.sort(), 1);
            }
            term.clone()
        }
        Term::BvSelect(condition, then, otherwise) => {
            // Zero-extension preserves zeroness exactly, so a widened
            // condition is interchangeable with its source.  Machine
            // test/cmov sequences naturally carry zext64(valid32), while
            // specs write the 32-bit validity bit directly; this rewrite
            // is the exact width bridge between those shapes.
            if let Term::Zext(_, source) = condition.as_ref() {
                if source.sort().bv_width().is_some() {
                    return Term::BvSelect(
                        Rc::new(source.as_ref().clone()),
                        Rc::new(then.as_ref().clone()),
                        Rc::new(otherwise.as_ref().clone()),
                    );
                }
            }
            // A comparison already is the numeric zero/one bit.  Using it
            // as a select condition with literal one/zero branches is an
            // exact identity, and the swapped literals are the exact Boolean
            // complement at the same width.  These rewrites must precede the
            // select-condition complement canonicalization: cmov equality
            // chains build precisely these coercion nodes around cmp bits.
            if let (Term::BvLit(ts, tv), Term::BvLit(es, ev)) = (then.as_ref(), otherwise.as_ref())
            {
                if ts == es && condition.sort() == *ts {
                    if let Some(width) = ts.bv_width() {
                        let mask = width_mask(width);
                        let then_one = tv & mask == 1;
                        let then_zero = tv & mask == 0;
                        let else_one = ev & mask == 1;
                        let else_zero = ev & mask == 0;
                        if then_one
                            && else_zero
                            && matches!(condition.as_ref(), Term::BvUlt(..) | Term::BvUle(..))
                        {
                            return condition.as_ref().clone();
                        }
                        if then_zero && else_one {
                            match condition.as_ref() {
                                Term::BvUlt(a, b) => {
                                    return Term::BvUle(b.clone(), a.clone());
                                }
                                Term::BvUle(a, b) => {
                                    return Term::BvUlt(b.clone(), a.clone());
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
            // unsigned comparison complement, exact at every width:
            // select(a <=u b, x, y) is select(b <u a, y, x).  The
            // machine's cmp/cmovae shape and the spec's ult-first shape
            // thereby share one canonical form.
            if let Term::BvUle(a, b) = condition.as_ref() {
                return Term::BvSelect(
                    Rc::new(Term::BvUlt(b.clone(), a.clone())),
                    Rc::new(otherwise.as_ref().clone()),
                    Rc::new(then.as_ref().clone()),
                );
            }
            if let Term::BvLit(sort, value) = condition.as_ref() {
                let mask = width_mask(sort.bv_width().unwrap_or(64));
                return if value & mask != 0 {
                    then.as_ref().clone()
                } else {
                    otherwise.as_ref().clone()
                };
            }
            if then == otherwise {
                return then.as_ref().clone();
            }
            term.clone()
        }
        Term::Trunc(sort, inner) => {
            if let Term::BvLit(_, value) = inner.as_ref() {
                return Term::BvLit(*sort, value & width_mask(sort.bv_width().unwrap_or(64)));
            }
            // Truncation distributes over the ring operations: the low w
            // bits of a sum, difference, xor or and depend only on the low
            // w bits of the operands - truncation is a ring homomorphism
            // mod 2^w, unconditionally sound.  Combined with the
            // trunc(zext) collapse this rewrites machine-width arithmetic
            // into width-8 lane arithmetic exactly where byte filters need
            // it: trunc8(zext32(x) + zext32(y)) becomes x +8 y.  The
            // rewrite fires only when both narrowed operands land at or
            // below the target width - otherwise the rewrite would
            // oscillate against the reconstructing direction.
            let distributes = match inner.as_ref() {
                Term::BvAdd(a, b) => Some((Term::BvAdd as fn(Rc<Term>, Rc<Term>) -> Term, a, b)),
                Term::BvSub(a, b) => Some((Term::BvSub as fn(Rc<Term>, Rc<Term>) -> Term, a, b)),
                Term::BvXor(a, b) => Some((Term::BvXor as fn(Rc<Term>, Rc<Term>) -> Term, a, b)),
                Term::BvAnd(a, b) => Some((Term::BvAnd as fn(Rc<Term>, Rc<Term>) -> Term, a, b)),
                _ => None,
            };
            if let Some((op, a, b)) = distributes {
                let narrow = |t: &Term| simplify_shallow(&Term::Trunc(*sort, Rc::new(t.clone())));
                let na = narrow(a);
                let nb = narrow(b);
                if !matches!(na, Term::Trunc(..)) && !matches!(nb, Term::Trunc(..)) {
                    return op(Rc::new(na), Rc::new(nb));
                }
                let target_width = sort.bv_width().unwrap_or(64);
                let width_of = |t: &Term| t.sort().bv_width().unwrap_or(64);
                if width_of(&na) <= target_width && width_of(&nb) <= target_width {
                    return op(Rc::new(na), Rc::new(nb));
                }
            }
            // Truncation distributes over select exactly: the choice is
            // made on the untruncated condition, so truncating the result
            // is the same as selecting among the truncated branches.
            // This is the chain-collapse rewrite for conditional-validity
            // accumulation: machine cmovs build width-64 selects whose
            // low32 projection is the spec's width-32 chain, and only this
            // homomorphism exposes it.  The same narrowing discipline as
            // the ring operations applies — fire only when both branches
            // narrow cleanly, never oscillate.
            if let Term::BvSelect(condition, then, otherwise) = inner.as_ref() {
                let narrow = |t: &Term| simplify_shallow(&Term::Trunc(*sort, Rc::new(t.clone())));
                let nt = narrow(then);
                let ne = narrow(otherwise);
                if !matches!(nt, Term::Trunc(..)) && !matches!(ne, Term::Trunc(..)) {
                    return Term::BvSelect(condition.clone(), Rc::new(nt), Rc::new(ne));
                }
                let target_width = sort.bv_width().unwrap_or(64);
                let width_of = |t: &Term| t.sort().bv_width().unwrap_or(64);
                if width_of(&nt) <= target_width && width_of(&ne) <= target_width {
                    return Term::BvSelect(condition.clone(), Rc::new(nt), Rc::new(ne));
                }
            }
            // trunc(zext(x)) collapses exactly: when the truncation width
            // covers the original width, the round trip is the identity;
            // when it exceeds it, the result is the intermediate extension.
            if let Term::Zext(zsort, x) = inner.as_ref() {
                let wx = x.sort().bv_width().unwrap_or(64);
                let wt = sort.bv_width().unwrap_or(64);
                let wz = zsort.bv_width().unwrap_or(64);
                if wx <= wt && wt <= wz {
                    if wx == wt {
                        return x.as_ref().clone();
                    }
                    return Term::Zext(*sort, x.clone());
                }
                if wt < wx && wt <= wz {
                    // truncating below the original width keeps the low
                    // bits of x exactly.
                    return Term::Trunc(*sort, x.clone());
                }
                if x.sort() == *sort {
                    return x.as_ref().clone();
                }
            }
            term.clone()
        }
        Term::Zext(sort, inner) => {
            if let Term::BvLit(_, value) = inner.as_ref() {
                return Term::BvLit(*sort, value & width_mask(sort.bv_width().unwrap_or(64)));
            }
            // zext(zext(x)) collapses to the outer zext.
            if let Term::Zext(_, x) = inner.as_ref() {
                return Term::Zext(*sort, x.clone());
            }
            term.clone()
        }
        Term::BvToNat(inner) => {
            if let Term::BvLit(sort, value) = inner.as_ref() {
                return Term::NatLit(value & width_mask(sort.bv_width().unwrap_or(64)));
            }
            term.clone()
        }
        Term::BvShr(inner, amount) => {
            if let Term::BvLit(sort, value) = inner.as_ref() {
                let width = sort.bv_width().unwrap_or(64);
                let mask = width_mask(width);
                return Term::BvLit(*sort, (value & mask) >> amount);
            }
            // shr(shr(x, a), b) = shr(x, a + b) for logical right shifts
            // within width — exact.
            if let Term::BvShr(x, inner_amount) = inner.as_ref() {
                let width = x.sort().bv_width().unwrap_or(64);
                if inner_amount + amount < width {
                    return Term::BvShr(x.clone(), inner_amount + amount);
                }
            }
            term.clone()
        }
        _ => term.clone(),
    }
}

fn width_mask(width: u32) -> u64 {
    if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

impl State {
    /// The entry state: every register is a fresh logical variable with no
    /// natural interpretation, flags unwritten, memory untouched.  The
    /// contract's preconditions constrain them — unconstrained registers
    /// are genuinely unknown, which is exact.
    pub fn entry(memory: &'static str) -> Self {
        static NAMES: [&str; 16] = [
            "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11",
            "r12", "r13", "r14", "r15",
        ];
        let regs: Vec<Term> = NAMES
            .iter()
            .map(|name| {
                let leaked: &'static str = Box::leak(format!("entry_{name}").into_boxed_str());
                Term::var(leaked, Sort::Bv64)
            })
            .collect();
        Self {
            regs: regs.try_into().expect("16 registers"),
            nats: [const { None }; 16],
            zf: None,
            sf: None,
            cf_clear: None,
            writes: Vec::new(),
            prefixes: Vec::new(),
            map_prefixes: Vec::new(),
            strict_provenance: false,
            accesses: Vec::new(),
            arith: Vec::new(),
            shadows: Vec::new(),
            calls: std::collections::BTreeMap::new(),
            memory,
            separation: Vec::new(),
        }
    }

    /// Write a 32-bit result into a register: the upper half is zeroed,
    /// exactly per the ISA.
    fn write32(&mut self, reg: u8, value32: Term) {
        self.regs[reg as usize] = simplify(&zext64_32(value32));
        self.nats[reg as usize] = None;
    }

    fn write64(&mut self, reg: u8, value: Term) {
        self.regs[reg as usize] = simplify(&value);
    }

    /// Execute one instruction exactly.  `at` is the byte offset, used in
    /// diagnostics and obligations.  Branch instructions and ret are not
    /// executed here — the driver resolves them against the CFG; executing
    /// them here would be a category error.
    pub fn step(&mut self, insn: &Insn, at: usize, hypotheses: &[NatCmp]) -> Result<(), String> {
        match insn {
            Insn::Xor32 { dst, src } => {
                let value = simplify(&Term::BvXor(
                    Rc::new(low32(&self.regs[*dst as usize])),
                    Rc::new(low32(&self.regs[*src as usize])),
                ));
                self.write32(*dst, value.clone());
                self.sf = Some(value.clone());
                self.cf_clear = Some(Term::BvLit(Sort::Bv32, 1));
                self.zf = Some(ZfSource {
                    bv: value.clone(),
                    nat: if matches!(value, Term::BvLit(_, 0)) {
                        Some(Term::NatLit(0))
                    } else {
                        None
                    },
                });
                // xor r,r is the zero idiom with an exact natural reading.
                if dst == src {
                    self.nats[*dst as usize] = Some(Term::NatLit(0));
                }
            }
            Insn::Test64 { a, b } => {
                let value = simplify(&Term::BvAnd(
                    Rc::new(self.regs[*a as usize].clone()),
                    Rc::new(self.regs[*b as usize].clone()),
                ));
                let nat = if a == b {
                    self.nats[*a as usize].clone()
                } else {
                    None
                };
                self.sf = Some(value.clone());
                self.cf_clear = Some(Term::BvLit(Sort::Bv64, 1));
                self.zf = Some(ZfSource { bv: value, nat });
            }
            Insn::Test32 { a, b } => {
                // x & x = x exactly, in every width.  Beyond semantics this
                // matters structurally: the validation chains test the
                // accumulating validity register against itself, and an
                // uncollapsed conjunction would embed the whole chain twice
                // per link — a fanout-two dag whose tree expansion doubles
                // every link.
                let value = if a == b {
                    simplify(&low32(&self.regs[*a as usize]))
                } else {
                    simplify(&Term::BvAnd(
                        Rc::new(low32(&self.regs[*a as usize])),
                        Rc::new(low32(&self.regs[*b as usize])),
                    ))
                };
                self.sf = Some(value.clone());
                self.cf_clear = Some(Term::BvLit(Sort::Bv32, 1));
                self.zf = Some(ZfSource {
                    bv: value,
                    nat: None,
                });
            }
            Insn::Cmp32 { left, right } => {
                let leftv = low32(&self.regs[*left as usize]);
                let rightv = low32(&self.regs[*right as usize]);
                let value = simplify(&Term::BvSub(
                    Rc::new(leftv.clone()),
                    Rc::new(rightv.clone()),
                ));
                self.cf_clear = Some(Term::BvUle(Rc::new(rightv), Rc::new(leftv)));
                self.sf = Some(value.clone());
                self.zf = Some(ZfSource {
                    bv: value,
                    nat: None,
                });
            }
            Insn::Sub32 { dst, src } => {
                let left = low32(&self.regs[*dst as usize]);
                let right = low32(&self.regs[*src as usize]);
                let value = simplify(&Term::BvSub(Rc::new(left.clone()), Rc::new(right.clone())));
                self.cf_clear = Some(Term::BvUle(Rc::new(right), Rc::new(left)));
                self.sf = Some(value.clone());
                let nat = match (
                    self.nats[*dst as usize].clone(),
                    self.nats[*src as usize].clone(),
                ) {
                    (Some(left_nat), Some(right_nat)) => {
                        // A 32-bit subtraction observes only the low halves.
                        // The exact natural reading is therefore conditional
                        // on both operands fitting 32 bits and on the subtraction
                        // being non-negative; all three are proof obligations,
                        // never assumptions.
                        let guards = [
                            NatCmp::Le(left_nat.clone(), Term::NatLit(0xffff_ffff)),
                            NatCmp::Le(right_nat.clone(), Term::NatLit(0xffff_ffff)),
                            NatCmp::Le(right_nat.clone(), left_nat.clone()),
                        ];
                        let mut exact = true;
                        for condition in guards {
                            if condition.decide_under(hypotheses)? != Decision::True {
                                exact = false;
                                break;
                            }
                        }
                        if exact {
                            Some(Term::NatSub(Rc::new(left_nat), Rc::new(right_nat)))
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                self.zf = Some(ZfSource {
                    bv: value.clone(),
                    nat: nat.clone(),
                });
                self.write32(*dst, value);
                self.nats[*dst as usize] = nat;
            }
            Insn::Cmov32 {
                condition,
                dst,
                src,
            } => {
                let condition_term = match condition {
                    CmovCondition::Nonzero => self
                        .zf
                        .as_ref()
                        .map(|zf| zf.bv.clone())
                        .ok_or("cmovnz reads an unwritten zero flag")?,
                    CmovCondition::AboveEqual => self
                        .cf_clear
                        .clone()
                        .ok_or("cmovae reads an unknown carry flag")?,
                    CmovCondition::Sign => {
                        let source = self
                            .sf
                            .clone()
                            .ok_or("cmovs reads an unwritten sign flag")?;
                        let width = source
                            .sort()
                            .bv_width()
                            .ok_or("sign-flag source is not a bitvector")?;
                        Term::BvShr(Rc::new(source), width - 1)
                    }
                };
                // IA-32e mode with a 32-bit operand zeroes the upper half
                // of the destination even when the condition is false —
                // the SDM operation is `ELSE DEST[63:32] := 0`, so the
                // select happens on the low halves and the 32-bit write
                // discipline zero-extends either arm exactly.
                let selected = Term::BvSelect(
                    Rc::new(condition_term),
                    Rc::new(low32(&self.regs[*src as usize])),
                    Rc::new(low32(&self.regs[*dst as usize])),
                );
                self.write32(*dst, selected);
            }
            Insn::MovzxLoad8 { dst32, base, disp } => {
                let base_address = self.nats[*base as usize].clone().unwrap_or_else(|| {
                    simplify(&Term::BvToNat(Rc::new(self.regs[*base as usize].clone())))
                });
                let address = if *disp == 0 {
                    base_address
                } else if *disp > 0 {
                    Term::NatAdd(Rc::new(base_address), Rc::new(Term::NatLit(*disp as u64)))
                } else {
                    Term::NatSub(
                        Rc::new(base_address),
                        Rc::new(Term::NatLit((-*disp) as u64)),
                    )
                };
                let (byte, proven_written) = self.read_byte_provenance(&address, hypotheses)?;
                self.accesses.push(AccessObligation {
                    memory: self.memory,
                    address: address.clone(),
                    length: Term::NatLit(1),
                    write: false,
                    proven_written,
                    hypotheses: hypotheses.to_vec(),
                    at,
                });
                let widened = simplify(&zext64_32(Term::Zext(Sort::Bv32, Rc::new(byte.clone()))));
                self.write32(*dst32, widened);
                // A zero-extended byte is its own exact natural value.
                self.nats[*dst32 as usize] = Some(Term::BvToNat(Rc::new(byte)));
                // movzx does not write flags.
            }
            Insn::Add32 { dst, src } => {
                let prior_dst = self.nats[*dst as usize].clone();
                let prior_src = self.nats[*src as usize].clone();
                let value = simplify(&Term::BvAdd(
                    Rc::new(low32(&self.regs[*dst as usize])),
                    Rc::new(low32(&self.regs[*src as usize])),
                ));
                self.write32(*dst, value.clone());
                let nat = match (prior_dst, prior_src) {
                    (Some(left_nat), Some(right_nat)) => {
                        let sum = Term::NatAdd(Rc::new(left_nat), Rc::new(right_nat));
                        if NatCmp::Le(sum.clone(), Term::NatLit(0xffff_ffff))
                            .decide_under(hypotheses)?
                            == Decision::True
                        {
                            Some(sum)
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                self.nats[*dst as usize] = nat;
                self.sf = Some(value.clone());
                self.cf_clear = None;
                self.zf = Some(ZfSource {
                    bv: Term::Zext(Sort::Bv64, Rc::new(value)),
                    nat: None,
                });
            }
            Insn::Inc64 { reg } | Insn::Dec64 { reg } => {
                let increment = matches!(insn, Insn::Inc64 { .. });
                let one = bv64_lit(1);
                let value = simplify(&if increment {
                    Term::BvAdd(Rc::new(self.regs[*reg as usize].clone()), Rc::new(one))
                } else {
                    Term::BvSub(Rc::new(self.regs[*reg as usize].clone()), Rc::new(one))
                });
                self.write64(*reg, value.clone());
                // Natural interpretation: exact when the prior value had
                // one AND the no-wrap obligation recorded alongside is
                // discharged — the correspondence is conditional on that
                // proof, never free.
                if let Some(nat) = self.nats[*reg as usize].clone() {
                    // Maintaining the exact natural reading is sound only
                    // when the mathematical result still fits the machine
                    // word — record that as a proof obligation instead of
                    // assuming it.  Increment: m+1 must not overflow;
                    // decrement: m must be nonzero so m-1 stays a natural
                    // the register can hold.
                    let condition = if increment {
                        NatCmp::Le(
                            Term::NatAdd(Rc::new(nat.clone()), Rc::new(Term::NatLit(1))),
                            Term::NatLit(u64::MAX),
                        )
                    } else {
                        NatCmp::Le(Term::NatLit(1), nat.clone())
                    };
                    self.arith.push(ArithObligation {
                        condition,
                        hypotheses: hypotheses.to_vec(),
                        at,
                    });
                    self.nats[*reg as usize] = Some(if increment {
                        Term::NatAdd(Rc::new(nat), Rc::new(Term::NatLit(1)))
                    } else {
                        Term::NatSub(Rc::new(nat), Rc::new(Term::NatLit(1)))
                    });
                }
                self.sf = Some(value.clone());
                self.zf = Some(ZfSource {
                    bv: value,
                    nat: self.nats[*reg as usize].clone(),
                });
            }
            Insn::And32Imm { reg, imm } => {
                let value = simplify(&Term::BvAnd(
                    Rc::new(low32(&self.regs[*reg as usize])),
                    Rc::new(Term::BvLit(Sort::Bv32, u64::from(*imm))),
                ));
                self.write32(*reg, value.clone());
                self.nats[*reg as usize] = None;
                self.sf = Some(value.clone());
                self.cf_clear = Some(Term::BvLit(Sort::Bv32, 1));
                self.zf = Some(ZfSource {
                    bv: Term::Zext(Sort::Bv64, Rc::new(value)),
                    nat: None,
                });
            }
            Insn::Mov32 { dst, src } => {
                let prior_src = self.nats[*src as usize].clone();
                let value = low32(&self.regs[*src as usize]);
                self.write32(*dst, value);
                // A 32-bit move truncates before zero-extending.  Carrying
                // the exact natural correspondence is sound only when the
                // source value already fits the low word; record that range
                // fact as an obligation instead of assuming it.
                if let Some(nat) = prior_src {
                    self.nats[*dst as usize] = if NatCmp::Le(nat.clone(), Term::NatLit(0xffff_ffff))
                        .decide_under(hypotheses)?
                        == Decision::True
                    {
                        Some(nat)
                    } else {
                        None
                    };
                } else {
                    self.nats[*dst as usize] = None;
                }
                // mov writes no flags.
            }
            Insn::Mov32Imm { reg, imm } => {
                self.write32(*reg, Term::BvLit(Sort::Bv32, u64::from(*imm)));
                // The value IS the immediate: an exact literal natural,
                // unconditionally below 2^32.
                self.nats[*reg as usize] = Some(Term::NatLit(u64::from(*imm)));
                // mov writes no flags.
            }
            Insn::Neg32 { reg } => {
                let value = simplify(&Term::BvSub(
                    Rc::new(Term::BvLit(Sort::Bv32, 0)),
                    Rc::new(low32(&self.regs[*reg as usize])),
                ));
                self.write32(*reg, value.clone());
                self.nats[*reg as usize] = None;
                self.sf = Some(value.clone());
                self.cf_clear = None;
                self.zf = Some(ZfSource {
                    bv: Term::Zext(Sort::Bv64, Rc::new(value)),
                    nat: None,
                });
            }
            Insn::Not32 { reg } => {
                let value = simplify(&Term::BvXor(
                    Rc::new(low32(&self.regs[*reg as usize])),
                    Rc::new(Term::BvLit(Sort::Bv32, 0xffff_ffff)),
                ));
                self.write32(*reg, value);
                self.nats[*reg as usize] = None;
                // not writes no flags.
            }
            Insn::Shr32 { reg, imm } => {
                let prior = self.nats[*reg as usize].clone();
                let value = simplify(&Term::BvShr(
                    Rc::new(low32(&self.regs[*reg as usize])),
                    u32::from(*imm),
                ));
                self.write32(*reg, value.clone());
                let nat = if let Some(nat) = prior {
                    if NatCmp::Le(nat.clone(), Term::NatLit(0xffff_ffff))
                        .decide_under(hypotheses)?
                        == Decision::True
                    {
                        Some(Term::NatDiv(1u64 << u32::from(*imm), Rc::new(nat)))
                    } else {
                        None
                    }
                } else {
                    None
                };
                self.nats[*reg as usize] = nat.clone();
                self.sf = Some(value.clone());
                self.cf_clear = None;
                self.zf = Some(ZfSource {
                    bv: Term::Zext(Sort::Bv64, Rc::new(value)),
                    nat,
                });
            }
            Insn::Shr64 { reg, imm } => {
                let value = simplify(&Term::BvShr(
                    Rc::new(self.regs[*reg as usize].clone()),
                    u32::from(*imm),
                ));
                self.write64(*reg, value.clone());
                // The full-width shift carries an UNCONDITIONAL natural
                // correspondence: the tracked nat is the exact value of the
                // 64-bit register, always below 2^64 by typing, so floor
                // division by 2^imm is exact with no range obligation -
                // unlike the 32-bit shift, which truncates first and would
                // need the value to fit.
                if let Some(nat) = self.nats[*reg as usize].clone() {
                    self.nats[*reg as usize] =
                        Some(Term::NatDiv(1u64 << u32::from(*imm), Rc::new(nat)));
                }
                self.sf = Some(value.clone());
                self.cf_clear = None;
                self.zf = Some(ZfSource {
                    bv: value,
                    nat: self.nats[*reg as usize].clone(),
                });
            }
            Insn::Store8 { base, disp, src8 } => {
                let base_nat = self.nats[*base as usize].clone().unwrap_or_else(|| {
                    simplify(&Term::BvToNat(Rc::new(self.regs[*base as usize].clone())))
                });
                let address = if *disp == 0 {
                    base_nat
                } else if *disp > 0 {
                    Term::NatAdd(Rc::new(base_nat), Rc::new(Term::NatLit(*disp as u64)))
                } else {
                    Term::NatSub(Rc::new(base_nat), Rc::new(Term::NatLit((-*disp) as u64)))
                };
                self.accesses.push(AccessObligation {
                    memory: self.memory,
                    address: address.clone(),
                    length: Term::NatLit(1),
                    write: true,
                    proven_written: false,
                    hypotheses: hypotheses.to_vec(),
                    at,
                });
                let value = Term::Trunc(Sort::Bv8, Rc::new(self.regs[*src8 as usize].clone()));
                invalidate_prefixes_overlapping(
                    &mut self.prefixes,
                    &address,
                    &Term::NatLit(1),
                    hypotheses,
                );
                let region = self.extent_index(&address, hypotheses)?;
                self.writes.push(Write {
                    address,
                    value,
                    region,
                });
                // Stores do not write flags.
            }
            Insn::Mov64Imm32 { reg, imm } => {
                let extended = *imm as i64 as u64;
                self.write64(*reg, bv64_lit(extended));
                if *imm >= 0 {
                    self.nats[*reg as usize] = Some(Term::NatLit(*imm as u64));
                } else {
                    self.nats[*reg as usize] = None;
                }
                // mov imm does not write flags.
            }
            Insn::Mov64 { dst, src } => {
                let value = self.regs[*src as usize].clone();
                self.write64(*dst, value);
                // The exact natural correspondence carries over unchanged.
                self.nats[*dst as usize] = self.nats[*src as usize].clone();
                // mov writes no flags.
            }
            Insn::Add64 { dst, src } => {
                let prior = self.nats[*dst as usize].clone();
                let addend = self.nats[*src as usize].clone();
                let value = simplify(&Term::BvAdd(
                    Rc::new(self.regs[*dst as usize].clone()),
                    Rc::new(self.regs[*src as usize].clone()),
                ));
                self.write64(*dst, value.clone());
                // Exact natural correspondence when both operands have
                // one — conditional on the recorded no-wrap obligation,
                // exactly as with inc/dec.
                self.nats[*dst as usize] = match (prior, addend) {
                    (Some(a), Some(b)) => {
                        self.arith.push(ArithObligation {
                            condition: NatCmp::Le(
                                Term::NatAdd(Rc::new(a.clone()), Rc::new(b.clone())),
                                Term::NatLit(u64::MAX),
                            ),
                            hypotheses: hypotheses.to_vec(),
                            at,
                        });
                        Some(Term::NatAdd(Rc::new(a), Rc::new(b)))
                    }
                    _ => None,
                };
                self.sf = Some(value.clone());
                self.cf_clear = None;
                self.zf = Some(ZfSource {
                    bv: value,
                    nat: self.nats[*dst as usize].clone(),
                });
            }
            Insn::Sub64 { dst, src } => {
                let prior = self.nats[*dst as usize].clone();
                let subtrahend = self.nats[*src as usize].clone();
                let left = self.regs[*dst as usize].clone();
                let right = self.regs[*src as usize].clone();
                let value = simplify(&Term::BvSub(Rc::new(left.clone()), Rc::new(right.clone())));
                self.write64(*dst, value.clone());
                // At full width the exact natural reading needs only the
                // no-underflow obligation; unlike a 32-bit write there is no
                // additional truncation fit condition.
                self.nats[*dst as usize] = match (prior, subtrahend) {
                    (Some(a), Some(b)) => {
                        self.arith.push(ArithObligation {
                            condition: NatCmp::Le(b.clone(), a.clone()),
                            hypotheses: hypotheses.to_vec(),
                            at,
                        });
                        Some(Term::NatSub(Rc::new(a), Rc::new(b)))
                    }
                    _ => None,
                };
                self.sf = Some(value.clone());
                self.cf_clear = Some(Term::BvUle(Rc::new(right), Rc::new(left)));
                self.zf = Some(ZfSource {
                    bv: value,
                    nat: self.nats[*dst as usize].clone(),
                });
            }
            Insn::Call { target } => {
                let Some(contract) = self.calls.get(target).cloned() else {
                    return Err(format!(
                        "call target {target:#x} has no declared callee contract"
                    ));
                };
                // Actuals are the caller's register contents BEFORE the
                // havoc — compute every instantiated term first.
                let nat_of = |reg: u8| -> Term {
                    self.nats[reg as usize].clone().unwrap_or_else(|| {
                        simplify(&Term::BvToNat(Rc::new(self.regs[reg as usize].clone())))
                    })
                };
                // 1. Memory obligations the callee's own audit discharged
                //    parametrically: the caller must show its actuals stay
                //    inside its own footprint.  Reads and writes are
                //    distinct preconditions and must not merge: a read
                //    requires read permission over initialized memory,
                //    because the callee's own proof assumed exactly that
                //    when it read initial contents; a write requires write
                //    permission only.  Classifying by write-set membership
                //    typed every obligation of a read-write region as a
                //    write, silently dropping the initialization
                //    requirement the callee's reads depend on.
                for (base_reg, len_reg) in &contract.reads {
                    self.accesses.push(AccessObligation {
                        memory: self.memory,
                        address: nat_of(*base_reg),
                        length: nat_of(*len_reg),
                        write: false,
                        proven_written: false,
                        hypotheses: hypotheses.to_vec(),
                        at,
                    });
                }
                for (base_reg, len_reg) in &contract.writes {
                    self.accesses.push(AccessObligation {
                        memory: self.memory,
                        address: nat_of(*base_reg),
                        length: nat_of(*len_reg),
                        write: true,
                        proven_written: false,
                        hypotheses: hypotheses.to_vec(),
                        at,
                    });
                }
                // 2. Invalidate write-log entries that may overlap the
                //    callee footprint — forwarding them after the call
                //    would be stale.  Only provably-disjoint writes keep
                //    their exact forwarding.
                let extents: Vec<(Term, Term)> = contract
                    .writes
                    .iter()
                    .map(|(base_reg, len_reg)| (nat_of(*base_reg), nat_of(*len_reg)))
                    .collect();
                let mut kept = Vec::new();
                for prior in self.writes.iter() {
                    let mut shadowed = false;
                    for (base, len) in &extents {
                        let inside_low = NatCmp::Le(base.clone(), prior.address.clone())
                            .decide_under(hypotheses)?;
                        let end = Term::NatAdd(Rc::new(base.clone()), Rc::new(len.clone()));
                        let inside_high =
                            NatCmp::Lt(prior.address.clone(), end).decide_under(hypotheses)?;
                        match (inside_low, inside_high) {
                            (Decision::False, _) | (_, Decision::False) => {}
                            _ => shadowed = true,
                        }
                    }
                    if !shadowed {
                        kept.push(prior.clone());
                    }
                }
                self.writes = kept;
                // 3. Shadows make the footprint opaque: reads resolving
                //    neither in the write log nor in a prefix are
                //    unsupported rather than unsound.
                for (base, len) in &extents {
                    invalidate_prefixes_overlapping(&mut self.prefixes, base, len, hypotheses);
                }
                self.shadows.extend(extents);
                // 4. Copy postcondition: the prefix fact with the caller's
                //    actuals.  The callee's contract speaks of memory at the
                //    call instant; anchoring the fact in initial memory
                //    resolves what those source bytes are.
                //
                //    Exact chain composition: when the source range is
                //    exactly the destination range of a prefix already in
                //    scope, the copied bytes are themselves copies - the
                //    composed fact points through both.  Sound because a
                //    prefix in scope is a currently valid fact: overlapping
                //    writes since it was recorded would have invalidated it.
                //
                //    Otherwise the fact anchors in initial memory directly.
                //    With single-permission regions the ambient allocation
                //    separation keeps copy sources pristine in every
                //    execution that survives the footprint check.  With
                //    read-write regions that argument no longer applies, so
                //    strict provenance additionally requires the copy
                //    arguments provably disjoint (the callee's own audit
                //    assumed it) and the source provably untouched by every
                //    write the log tracks - arena layouts make these
                //    obligations linear-decidable; anything short of a proof
                //    is unsupported rather than a guess.
                if let Some((dst_reg, src_reg, len_reg)) = contract.copy_effect {
                    let dst = nat_of(dst_reg);
                    let src = nat_of(src_reg);
                    let len = nat_of(len_reg);
                    if self.strict_provenance {
                        let dst_end =
                            simplify(&Term::NatAdd(Rc::new(dst.clone()), Rc::new(len.clone())));
                        let src_end =
                            simplify(&Term::NatAdd(Rc::new(src.clone()), Rc::new(len.clone())));
                        let dst_below = crate::logic::NatCmp::Le(dst_end, src.clone())
                            .decide_under(hypotheses)?;
                        let src_below = crate::logic::NatCmp::Le(src_end, dst.clone())
                            .decide_under(hypotheses)?;
                        if dst_below != Decision::True && src_below != Decision::True {
                            return Err(
                                "copy arguments are not provably disjoint - the callee's                                  disjointness precondition does not transfer to overlapping                                  actuals; arena layouts make this decidable"
                                    .into(),
                            );
                        }
                    }
                    let mut anchored = None;
                    for prefix in &self.prefixes {
                        let same_base = crate::logic::NatCmp::Eq(src.clone(), prefix.dst.clone())
                            .decide_under(hypotheses)?;
                        let same_len = crate::logic::NatCmp::Eq(len.clone(), prefix.len.clone())
                            .decide_under(hypotheses)?;
                        if same_base == Decision::True && same_len == Decision::True {
                            anchored = Some(PrefixCopy {
                                dst: dst.clone(),
                                src: prefix.src.clone(),
                                len: len.clone(),
                            });
                            break;
                        }
                    }
                    if anchored.is_none() && self.strict_provenance {
                        // The source must be provably pristine: disjoint
                        // from every byte store, every opaque call shadow
                        // and every prefix-described write since entry.
                        let src_end =
                            simplify(&Term::NatAdd(Rc::new(src.clone()), Rc::new(len.clone())));
                        let overlaps = |base: &Term, extent: &Term| -> Result<bool, String> {
                            let end = simplify(&Term::NatAdd(
                                Rc::new(base.clone()),
                                Rc::new(extent.clone()),
                            ));
                            let below = crate::logic::NatCmp::Le(src_end.clone(), base.clone())
                                .decide_under(hypotheses)?;
                            let above = crate::logic::NatCmp::Le(end, src.clone())
                                .decide_under(hypotheses)?;
                            Ok(below != Decision::True && above != Decision::True)
                        };
                        for write in &self.writes {
                            if overlaps(&write.address, &Term::NatLit(1))? {
                                return Err(
                                    "copy source may overlap a byte the caller wrote -                                      provenance cannot resolve it"
                                        .into(),
                                );
                            }
                        }
                        for (base, extent) in &self.shadows {
                            if overlaps(base, extent)? {
                                return Err(
                                    "copy source may overlap memory a call wrote opaquely -                                      provenance cannot resolve it"
                                        .into(),
                                );
                            }
                        }
                        for prefix in &self.prefixes {
                            if overlaps(&prefix.dst, &prefix.len)? {
                                return Err(
                                    "copy source overlaps a callee-written region the                                      composition does not cover exactly - provenance cannot                                      resolve it"
                                        .into(),
                                );
                            }
                        }
                    }
                    self.prefixes
                        .push(anchored.unwrap_or(PrefixCopy { dst, src, len }));
                }
                // 4b. Length-domain precondition: the callee was verified
                //     under bounds and stride assumptions on its length
                //     parameter.  The summary is exactly as strong as
                //     those assumptions — instantiate them with the
                //     caller's actuals and discharge every one under the
                //     hypotheses in scope here.  Anything short of True —
                //     refuted OR merely undecided — means the summary is
                //     not known to apply, and the composition is rejected
                //     rather than approximated.
                if let Some(domain) = &contract.length_domain {
                    let mut instantiated_length = domain.length.clone();
                    for (reg, name) in &contract.param_vars {
                        instantiated_length =
                            instantiated_length.substitute(name, Sort::Nat, &nat_of(*reg));
                    }
                    let instantiated = LengthDomain {
                        min_len: domain.min_len,
                        max_len: domain.max_len,
                        len_step: domain.len_step,
                        length: instantiated_length,
                    };
                    for obligation in instantiated.hypotheses() {
                        if !matches!(obligation.decide_under(hypotheses), Ok(Decision::True)) {
                            return Err(format!(
                                "the callee's length-domain precondition {obligation:?} is not established at this call site"
                            ));
                        }
                    }
                }
                // 5. Integer-result instantiation: the callee's verified
                //    register postcondition, with contract variables replaced
                //    by the caller's actuals.  The result reads memory as it
                //    stood at the call instant, so the instantiation is
                //    sound only where that memory agrees with the initial
                //    memory the template is expressed over:
                //
                //    - a fold whose range is exactly a copy prefix's
                //    destination range reads bytes that are initial-memory
                //    copies; relocation rewrites the fold to the source
                //    range, an exact equality of the fold calculus;
                //    - every remaining memory range the template reads must
                //    be provably untouched by byte stores, opaque call
                //    shadows and prefix-described writes - anything less is
                //    unsupported rather than an approximated read.
                let result_reg = if let Some((reg, template)) = &contract.result {
                    let mut substituted = template.clone();
                    for (reg, name) in &contract.param_vars {
                        substituted = substituted.substitute(name, Sort::Nat, &nat_of(*reg));
                    }
                    // Ranges matching a prefix exactly relocate; the rest
                    // must be provably pristine.
                    let pristine_required: Vec<(Term, Term)> = memory_ranges_of(&substituted)
                        .into_iter()
                        .map(|(low, high)| {
                            let mut covered = false;
                            for prefix in &self.prefixes {
                                let same_low =
                                    crate::logic::NatCmp::Eq(low.clone(), prefix.dst.clone())
                                        .decide_under(hypotheses)?;
                                let prefix_high = Term::NatAdd(
                                    Rc::new(prefix.dst.clone()),
                                    Rc::new(prefix.len.clone()),
                                );
                                let same_high = crate::logic::NatCmp::Eq(high.clone(), prefix_high)
                                    .decide_under(hypotheses)?;
                                if same_low == Decision::True && same_high == Decision::True {
                                    covered = true;
                                    break;
                                }
                            }
                            Ok::<(bool, (Term, Term)), String>((covered, (low, high)))
                        })
                        .filter_map(|outcome| match outcome {
                            Ok((true, _)) => None,
                            Ok((false, range)) => Some(Ok(range)),
                            Err(e) => Some(Err(e)),
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    for (low, high) in &pristine_required {
                        let mut threatens = |base: &Term,
                                             extent: &Term,
                                             what: &str|
                         -> Result<(), String> {
                            let end = simplify(&Term::NatAdd(
                                Rc::new(base.clone()),
                                Rc::new(extent.clone()),
                            ));
                            let below = crate::logic::NatCmp::Le(high.clone(), base.clone())
                                .decide_under(hypotheses)?;
                            let above = crate::logic::NatCmp::Le(end, low.clone())
                                .decide_under(hypotheses)?;
                            if below != Decision::True && above != Decision::True {
                                return Err(format!(
                                    "memory the callee result reads at {low} may overlap {what} - \
                                     result instantiation over the initial memory is unsound here"
                                ));
                            }
                            Ok(())
                        };
                        for write in &self.writes {
                            threatens(&write.address, &Term::NatLit(1), "a byte the caller wrote")?;
                        }
                        for (base, extent) in &self.shadows {
                            threatens(base, extent, "memory a call wrote opaquely")?;
                        }
                        for prefix in &self.prefixes {
                            threatens(
                                &prefix.dst,
                                &prefix.len,
                                "a callee-written region outside the exact composition",
                            )?;
                        }
                    }
                    let instantiated =
                        simplify(&relocate_folds(&substituted, &self.prefixes, hypotheses)?);
                    // A width-32 architectural register result zero-extends
                    // into the 64-bit register file exactly like the hardware.
                    self.regs[*reg as usize] = zext64_32(instantiated.clone());
                    self.nats[*reg as usize] = None;
                    Some(*reg)
                } else {
                    None
                };
                // 6. Havoc exactly the callee's clobber set — computed
                //    from its decoded bytes — everything else is preserved
                //    exactly.  The result register holds the instantiated
                //    postcondition instead of a havoc.  Flags are always
                //    clobbered.
                for reg in &contract.clobber {
                    if Some(*reg) == result_reg {
                        continue;
                    }
                    let name: &'static str =
                        Box::leak(format!("havoc_r{reg}_{at}").into_boxed_str());
                    self.regs[*reg as usize] = Term::var(name, Sort::Bv64);
                    self.nats[*reg as usize] = None;
                }
                self.zf = None;
                self.sf = None;
                self.cf_clear = None;
            }
            Insn::Jz { .. } | Insn::Jnz { .. } | Insn::Jmp { .. } | Insn::Ret => {
                return Err(
                    "control-flow instructions are resolved by the driver, not executed".into(),
                );
            }
        }
        Ok(())
    }

    /// Read one byte: exact store-to-load forwarding.  Scanning newest
    /// first, a provably equal address forwards the stored value; provably
    /// distinct addresses are skipped.  If no store forwards and every
    /// store is provably elsewhere, the read falls through to the initial
    /// memory object.  Undecidable aliasing is unsupported — fail-closed,
    /// never a guess.
    fn read_byte(&self, address: &Term, hypotheses: &[NatCmp]) -> Result<Term, String> {
        Ok(self.read_byte_provenance(address, hypotheses)?.0)
    }

    /// Load resolution together with initialization provenance.  The
    /// boolean is true exactly when the returned byte is justified by the
    /// current execution's own writes or by an inductive write summary -
    /// never for a fallthrough read of initial memory.
    /// Which separation extent a byte address is provably inside, if any.
    /// Membership is the length-one containment test under the hypotheses
    /// in scope; undecided is None, never a guess.
    fn extent_index(&self, address: &Term, hypotheses: &[NatCmp]) -> Result<Option<usize>, String> {
        for (idx, (base, len)) in self.separation.iter().enumerate() {
            let lower = NatCmp::Le(base.clone(), address.clone()).decide_under(hypotheses)?;
            if lower != Decision::True {
                continue;
            }
            let end = Term::NatAdd(Rc::new(base.clone()), Rc::new(len.clone()));
            if NatCmp::Lt(address.clone(), end).decide_under(hypotheses)? == Decision::True {
                return Ok(Some(idx));
            }
        }
        Ok(None)
    }

    /// The one byte-resolution operation every consumer shares: scan the
    /// write log newest-first, then the copy prefixes, then the map
    /// prefixes, then the call shadows, with anything unwritten falling
    /// through to initial memory.  Undecidable arithmetic never falls
    /// through - a byte that MIGHT be written is not its initial
    /// contents, so undecidable membership anywhere makes the resolution
    /// Unresolvable rather than Initial.
    pub fn resolve_byte(
        &self,
        address: &Term,
        hypotheses: &[NatCmp],
    ) -> Result<ByteResolution, String> {
        // The read's own region is decided once per load, not once per
        // write in the scan.  A write provably inside a DIFFERENT contract
        // region cannot alias at all - distinct regions are disjoint
        // allocations (the ambient domain condition copy provenance
        // already relies on) - so those writes skip with no arithmetic.
        let read_region = self.extent_index(address, hypotheses)?;
        for write in self.writes.iter().rev() {
            if let (Some(read), Some(written)) = (read_region, write.region) {
                if read != written {
                    continue;
                }
            }
            let equality =
                NatCmp::Eq(write.address.clone(), address.clone()).decide_under(hypotheses)?;
            match equality {
                // Newest-first: the first exact match is the newest write
                // to this address - exact forwarding.
                Decision::True => return Ok(ByteResolution::Written(write.value.clone())),
                Decision::False => continue,
                // A newer write that MIGHT alias shadows everything older.
                Decision::Unknown => {
                    return Ok(ByteResolution::Unresolvable);
                }
            }
        }
        // Copy-prefix forwarding: an address provably inside a summarized
        // prefix reads the initial memory at the shifted position.  The
        // shift arithmetic is exact natural arithmetic.  Undecidable
        // membership is tracked, not fallen through: the byte might be
        // the copied value, so reading initial memory would be a guess.
        let mut undecided_membership = false;
        for prefix in &self.prefixes {
            // Allocation separation first: a prefix provably rooted in a
            // different contract region than the read cannot cover it at
            // all - distinct regions are disjoint allocations, the same
            // ambient fact the write scan relies on.  The membership
            // arithmetic alone cannot decide disjointness of src+i
            // against dst..dst+len when the regions differ, so without
            // this skip every cross-region read would be unresolvable.
            let prefix_region =
                self.range_extent_index(&prefix.dst, &prefix.len, hypotheses)?;
            if let (Some(read), Some(pfx)) = (read_region, prefix_region) {
                if read != pfx {
                    continue;
                }
            }
            let inside_low = crate::logic::NatCmp::Le(prefix.dst.clone(), address.clone())
                .decide_under(hypotheses)?;
            let end = Term::NatAdd(Rc::new(prefix.dst.clone()), Rc::new(prefix.len.clone()));
            let inside_high =
                crate::logic::NatCmp::Lt(address.clone(), end).decide_under(hypotheses)?;
            match (inside_low, inside_high) {
                (Decision::True, Decision::True) => {
                    let shifted = Term::NatAdd(
                        Rc::new(prefix.src.clone()),
                        Rc::new(Term::NatSub(
                            Rc::new(address.clone()),
                            Rc::new(prefix.dst.clone()),
                        )),
                    );
                    return Ok(ByteResolution::Written(Term::Load8(
                        self.memory,
                        Rc::new(shifted),
                    )));
                }
                (Decision::False, _) | (_, Decision::False) => {}
                _ => undecided_membership = true,
            }
        }
        // Map-prefix forwarding: an address provably inside a summarized
        // pointwise map reads the positional content with the position
        // variable bound to the offset.  Same membership discipline as
        // the copy prefixes.
        for prefix in &self.map_prefixes {
            // Same allocation-separation skip as the copy prefixes.
            let prefix_region =
                self.range_extent_index(&prefix.dst, &prefix.len, hypotheses)?;
            if let (Some(read), Some(pfx)) = (read_region, prefix_region) {
                if read != pfx {
                    continue;
                }
            }
            let inside_low = crate::logic::NatCmp::Le(prefix.dst.clone(), address.clone())
                .decide_under(hypotheses)?;
            let end = Term::NatAdd(Rc::new(prefix.dst.clone()), Rc::new(prefix.len.clone()));
            let inside_high =
                crate::logic::NatCmp::Lt(address.clone(), end).decide_under(hypotheses)?;
            match (inside_low, inside_high) {
                (Decision::True, Decision::True) => {
                    let raw_position =
                        Term::NatSub(Rc::new(address.clone()), Rc::new(prefix.dst.clone()));
                    // Canonicalize before capture-avoiding substitution:
                    // the raw address arithmetic often is
                    // `(dst + (i-bpp)) - dst`.  Substituting that noise
                    // through every quotient and load index of a lane fold
                    // makes structural congruence needlessly fail; the
                    // guarded linear normalization computes the same
                    // position once, at the boundary.
                    let position = crate::logic::normalize_nat_under(&raw_position, hypotheses);
                    return Ok(ByteResolution::Written(prefix.expr.substitute(
                        prefix.var,
                        crate::logic::Sort::Nat,
                        &position,
                    )));
                }
                (Decision::False, _) | (_, Decision::False) => {}
                _ => undecided_membership = true,
            }
        }
        // Shadowed extents are opaque: a read provably inside one (and not
        // resolved above) is genuinely unknown.
        for (base, len) in &self.shadows {
            let inside_low = NatCmp::Le(base.clone(), address.clone()).decide_under(hypotheses)?;
            let end = Term::NatAdd(Rc::new(base.clone()), Rc::new(len.clone()));
            let inside_high = NatCmp::Lt(address.clone(), end).decide_under(hypotheses)?;
            match (inside_low, inside_high) {
                (Decision::True, Decision::True) => {
                    return Ok(ByteResolution::Shadowed);
                }
                (Decision::False, _) | (_, Decision::False) => {}
                _ => undecided_membership = true,
            }
        }
        if undecided_membership {
            return Ok(ByteResolution::Unresolvable);
        }
        // Every write, prefix and shadow provably misses: the byte is
        // exactly its initial contents - not an approximation, because
        // memory the execution never touches does not change.
        Ok(ByteResolution::Initial)
    }

    /// Load resolution together with initialization provenance, the
    /// instruction-execution client of the one byte resolution.  The
    /// boolean is true exactly when the returned byte is justified by the
    /// current execution's own writes or by an inductive write summary -
    /// never for a fallthrough read of initial memory.  Bytes the
    /// resolution cannot justify are unsupported here: symbolic
    /// execution cannot continue with an unknown value.
    /// Which separation extent the whole range `[base, base+len)` is
    /// provably inside, if any.  Containment - not root membership - is
    /// the sound test for a range: a prefix rooted inside one allocation
    /// but extending past its end would overlap whatever follows, so
    /// both ends must be proven inside.  Undecided is None, never a
    /// guess.
    fn range_extent_index(
        &self,
        base: &Term,
        len: &Term,
        hypotheses: &[NatCmp],
    ) -> Result<Option<usize>, String> {
        for (idx, (rbase, rlen)) in self.separation.iter().enumerate() {
            let low = NatCmp::Le(rbase.clone(), base.clone()).decide_under(hypotheses)?;
            if low != Decision::True {
                continue;
            }
            let range_end = Term::NatAdd(Rc::new(base.clone()), Rc::new(len.clone()));
            let extent_end = Term::NatAdd(Rc::new(rbase.clone()), Rc::new(rlen.clone()));
            let high = NatCmp::Le(range_end, extent_end).decide_under(hypotheses)?;
            if high == Decision::True {
                return Ok(Some(idx));
            }
        }
        Ok(None)
    }

    fn read_byte_provenance(
        &self,
        address: &Term,
        hypotheses: &[NatCmp],
    ) -> Result<(Term, bool), String> {
        match self.resolve_byte(address, hypotheses)? {
            ByteResolution::Written(value) => Ok((value, true)),
            ByteResolution::Initial => Ok((
                Term::Load8(self.memory, Rc::new(address.clone())),
                false,
            )),
            ByteResolution::Shadowed => Err(format!(
                "load at {address} reads memory written opaquely by a call - unsupported"
            )),
            ByteResolution::Unresolvable => Err(format!(
                "load at {address} has undecidable aliasing or membership - unsupported"
            )),
        }
    }

    /// Decide whether ZF is set, using the natural interpretation when one
    /// exists.  Three-valued: `Unknown` means the driver cannot resolve the
    /// branch and must treat the shape as unsupported (never guessing).
    pub fn decide_zf(&self, hypotheses: &[NatCmp]) -> Result<Decision, String> {
        let Some(zf) = &self.zf else {
            return Ok(Decision::Unknown);
        };
        if let Term::BvLit(_, value) = &zf.bv {
            return Ok(
                if *value & width_mask(zf.bv.sort().bv_width().unwrap_or(64)) == 0 {
                    Decision::True
                } else {
                    Decision::False
                },
            );
        }
        if let Some(nat) = &zf.nat {
            return NatCmp::Eq(nat.clone(), Term::NatLit(0)).decide_under(hypotheses);
        }
        Ok(Decision::Unknown)
    }
}

/// Linear equality of two natural terms under hypotheses — the workhorse
/// the driver uses for register-value agreement checks.
pub fn nats_agree(a: &Term, b: &Term, hypotheses: &[NatCmp]) -> Result<Decision, String> {
    NatCmp::Eq(a.clone(), b.clone()).decide_under(hypotheses)
}

/// Exact bitvector equality for the fragment the checker needs: identical
/// structure after simplification, or both literal.  Anything else is
/// Unknown — never guessed.
pub fn bvs_agree(a: &Term, b: &Term) -> Decision {
    let sa = simplify(a);
    let sb = simplify(b);
    if sa == sb {
        return Decision::True;
    }
    if let (Term::BvLit(s, x), Term::BvLit(_, y)) = (&sa, &sb) {
        let mask = width_mask(s.bv_width().unwrap_or(64));
        return if x & mask == y & mask {
            Decision::True
        } else {
            Decision::False
        };
    }
    // zext(trunc-shaped) canonical forms: compare through NatToBv when the
    // driver rewrites — here we stay structural.
    Decision::Unknown
}

#[cfg(test)]
mod tests {
    /// A region the callee both reads and writes is two distinct
    /// preconditions at the call site: the read requires initialized,
    /// readable memory (the callee's own proof assumed exactly that when
    /// it read initial contents), the write requires write permission.
    /// Classifying obligations by write-set membership typed both as
    /// writes and silently dropped the initialization requirement.
    #[test]
    fn call_site_read_write_region_emits_read_and_write_obligations() {
        let mut state = State::entry("mem0");
        state.calls.insert(
            0usize,
            crate::symexec::CallContract {
                reads: vec![(7, 6)],
                writes: vec![(7, 6)],
                copy_effect: None,
                clobber: vec![0],
                result: None,
                param_vars: vec![(6, "n"), (7, "dst")],
                length_domain: None,
            },
        );
        state
            .step(&crate::x86::Insn::Call { target: 0 }, 0, &[])
            .expect("call steps");
        let reads = state.accesses.iter().filter(|a| !a.write).count();
        let writes = state.accesses.iter().filter(|a| a.write).count();
        assert_eq!(
            reads, 1,
            "the read aspect of a read-write region is a read obligation"
        );
        assert_eq!(writes, 1, "the write aspect is a write obligation");
    }


    /// Memory dependencies must surface through every transparent
    /// constructor: a callee result template whose load hides inside a
    /// comparison, a select arm, or a division is still a memory
    /// dependency, and the instantiation-time pristine-range check can
    /// only protect what this enumeration returns.  Each variant below
    /// was a drop-out in the original hand-rolled traversal.
    #[test]
    fn memory_ranges_reach_under_comparisons_selects_and_divisions() {
        let load = Term::Load8("mem0", Rc::new(Term::var("addr", Sort::Nat)));
        let cases: Vec<Term> = vec![
            // under BvUlt / BvUle comparisons
            Term::BvSelect(
                Rc::new(Term::BvUlt(
                    Rc::new(Term::Zext(Sort::Bv32, Rc::new(load.clone()))),
                    Rc::new(Term::BvLit(Sort::Bv32, 9)),
                )),
                Rc::new(Term::BvLit(Sort::Bv32, 1)),
                Rc::new(Term::BvLit(Sort::Bv32, 0)),
            ),
            Term::BvSelect(
                Rc::new(Term::BvUle(
                    Rc::new(Term::Zext(Sort::Bv32, Rc::new(load.clone()))),
                    Rc::new(Term::BvLit(Sort::Bv32, 9)),
                )),
                Rc::new(Term::BvLit(Sort::Bv32, 1)),
                Rc::new(Term::BvLit(Sort::Bv32, 0)),
            ),
            // inside a select arm
            Term::BvSelect(
                Rc::new(Term::BvLit(Sort::Bv32, 1)),
                Rc::new(Term::Zext(Sort::Bv32, Rc::new(load.clone()))),
                Rc::new(Term::BvLit(Sort::Bv32, 0)),
            ),
            // underneath a natural division: the loaded byte reaches the
            // nat fragment through the conversion, and the division must
            // not hide it
            Term::Zext(
                Sort::Bv32,
                Rc::new(Term::Trunc(
                    Sort::Bv8,
                    Rc::new(Term::NatToBv(
                        Sort::Bv64,
                        Rc::new(Term::NatDiv(
                            2,
                            Rc::new(Term::BvToNat(Rc::new(Term::Zext(
                                Sort::Bv64,
                                Rc::new(load.clone()),
                            )))),
                        )),
                    )),
                )),
            ),
        ];
        for (i, case) in cases.iter().enumerate() {
            assert!(
                !memory_ranges_of(case).is_empty(),
                "case {i}: memory dependency must be enumerated"
            );
        }
        // Literals-only comparisons and selects carry no memory
        // dependency - the enumeration must not over-approximate either.
        let pure = Term::BvSelect(
            Rc::new(Term::BvUlt(
                Rc::new(Term::BvLit(Sort::Bv32, 1)),
                Rc::new(Term::BvLit(Sort::Bv32, 2)),
            )),
            Rc::new(Term::BvLit(Sort::Bv32, 3)),
            Rc::new(Term::BvLit(Sort::Bv32, 4)),
        );
        assert!(memory_ranges_of(&pure).is_empty());
    }

    use super::*;
    use crate::x86::decode_all;

    fn run(bytes: &[u8]) -> State {
        let placed = decode_all(bytes).expect("decode");
        let mut state = State::entry("mem0");
        for p in &placed {
            if matches!(
                p.insn,
                Insn::Ret | Insn::Jz { .. } | Insn::Jnz { .. } | Insn::Jmp { .. }
            ) {
                continue;
            }
            state.step(&p.insn, p.offset, &[]).expect("step");
        }
        state
    }

    #[test]
    fn simplify_canonicalizes_commutative_operand_order() {
        // Addition, xor and conjunction are commutative: the operand
        // order a program accumulates in must not affect congruence, so
        // simplification normalizes both directions to one canonical
        // operand order.
        let a = Term::var("x", Sort::Bv32);
        let b = Term::var("y", Sort::Bv32);
        for build in [
            Term::BvAdd as fn(Rc<Term>, Rc<Term>) -> Term,
            Term::BvXor,
            Term::BvAnd,
        ] {
            let forward = simplify(&build(Rc::new(a.clone()), Rc::new(b.clone())));
            let backward = simplify(&build(Rc::new(b.clone()), Rc::new(a.clone())));
            assert_eq!(forward, backward, "commutative operands must canonicalize");
        }
        // Subtraction is not commutative and keeps its operand order.
        let forward = simplify(&Term::BvSub(Rc::new(a.clone()), Rc::new(b.clone())));
        let backward = simplify(&Term::BvSub(Rc::new(b), Rc::new(a)));
        assert_ne!(forward, backward, "subtraction is not commutative");
    }

    /// neg r32 is exactly subtraction from zero at width 32: the symbolic
    /// shape must be BvSub(0, x), bit-identical to the spec translation of
    /// sub32(const32(0), x) - machine-matching for the CRC mask idiom.
    /// Profiling: one iteration of the CRC machine loop body through
    /// symexec - where does the time actually go?  The accumulator starts
    /// as a small symbolic fold term, exactly the loop-head shape.
    /// Localization probe: does one machine iteration of the crc loop body
    /// produce exactly the fold step applied to the fold?  Compares the
    /// machine end state with the substituted step structurally and prints
    /// the first divergence path - constructor-level, bounded depth.

    #[test]
    fn neg_produces_subtraction_from_zero() {
        let mut state = State::entry("mem0");
        let x = Term::Zext(Sort::Bv64, Rc::new(Term::var("x", Sort::Bv32)));
        state.write32(0, Term::var("x", Sort::Bv32));
        let _ = x;
        let placed = decode_all(&[0xf7, 0xd8]).expect("decode neg eax");
        state.step(&placed[0].insn, 0, &[]).expect("step");
        let expected = Term::Zext(
            Sort::Bv64,
            Rc::new(Term::BvSub(
                Rc::new(Term::BvLit(Sort::Bv32, 0)),
                Rc::new(Term::var("x", Sort::Bv32)),
            )),
        );
        assert_eq!(
            state.regs[0], expected,
            "neg is exactly subtraction from zero, zero-extended"
        );
    }

    #[test]
    fn inc_records_nowrap_obligation() {
        // inc rcx with rcx corresponding to an unbounded parameter: the
        // obligation must be recorded, undecidable under no hypotheses,
        // and decidable once a bound is in scope.  This is the rejection
        // path for arithmetic-only uses of machine arithmetic — the
        // correspondence is conditional on the proof, never free.
        let mut state = State::entry("mem0");
        state.nats[1] = Some(Term::var("n", Sort::Nat));
        let placed = decode_all(&[0x48, 0xff, 0xc1]).expect("decode inc rcx");
        state.step(&placed[0].insn, 0, &[]).expect("step");
        assert_eq!(state.arith.len(), 1, "one no-wrap obligation per increment");
        let obligation = &state.arith[0];
        assert_eq!(
            obligation.condition.decide_under(&[]).expect("decide"),
            Decision::Unknown,
            "an unbounded increment cannot prove its own no-wrap"
        );
        let bounded = [NatCmp::Lt(Term::var("n", Sort::Nat), Term::NatLit(10))];
        assert_eq!(
            obligation.condition.decide_under(&bounded).expect("decide"),
            Decision::True,
            "the same obligation discharges once the parameter is bounded"
        );
    }

    #[test]
    fn dec_records_nonzero_obligation() {
        // dec requires the prior value nonzero — underflow wraps the word.
        let mut state = State::entry("mem0");
        state.nats[1] = Some(Term::var("n", Sort::Nat));
        let placed = decode_all(&[0x48, 0xff, 0xc9]).expect("decode dec rcx");
        state.step(&placed[0].insn, 0, &[]).expect("step");
        assert_eq!(state.arith.len(), 1);
        assert_eq!(
            state.arith[0].condition.decide_under(&[]).expect("decide"),
            Decision::Unknown,
        );
        let positive = [NatCmp::Le(Term::NatLit(1), Term::var("n", Sort::Nat))];
        assert_eq!(
            state.arith[0]
                .condition
                .decide_under(&positive)
                .expect("decide"),
            Decision::True,
        );
    }

    #[test]
    fn arithmetic_without_correspondence_emits_nothing() {
        // No natural reading — no obligation: dropping the correspondence
        // is always sound, only maintaining it costs a proof.
        let state = run(&[0x48, 0xff, 0xc1]);
        assert!(state.arith.is_empty());
    }

    #[test]
    fn xor_zero_idiom_is_exact() {
        // xor eax, eax: rax becomes exactly zero in both readings.
        let state = run(&[0x31, 0xc0]);
        assert_eq!(state.regs[0], Term::BvLit(Sort::Bv64, 0));
        assert_eq!(state.nats[0], Some(Term::NatLit(0)));
        assert_eq!(state.decide_zf(&[]).unwrap(), Decision::True);
    }

    #[test]
    fn thirty_two_bit_writes_zero_the_upper_half() {
        // mov rdx, imm32(-1 as positive) then xor eax,eax must leave rax 0
        // regardless of prior upper bits — write32 is zext-only.
        let state = run(&[0x31, 0xc0]);
        assert_eq!(state.regs[0], Term::BvLit(Sort::Bv64, 0));
    }

    #[test]
    fn inc_dec_natural_correspondence() {
        // mov rsi, 5 (c7 imm32) ; inc rsi ; dec rsi — nat corr is exact.
        let mut state = State::entry("mem0");
        state
            .step(&Insn::Mov64Imm32 { reg: 6, imm: 5 }, 0, &[])
            .unwrap();
        state.step(&Insn::Inc64 { reg: 6 }, 7, &[]).unwrap();
        assert_eq!(
            state.nats[6],
            Some(Term::NatAdd(
                Rc::new(Term::NatLit(5)),
                Rc::new(Term::NatLit(1))
            ))
        );
        state.step(&Insn::Dec64 { reg: 6 }, 10, &[]).unwrap();
        // dec of (5+1): the natural reading is exact arithmetic.
        let nat = state.nats[6].clone().unwrap();
        assert_eq!(
            NatCmp::Eq(nat, Term::NatLit(5)).decide().unwrap(),
            Decision::True,
            "inc/dec round trip must normalize to exactly 5"
        );
    }

    #[test]
    fn test_same_register_zero_decision() {
        // xor eax,eax (ZF=1) then test rdx,rdx with rdx unknown: unknown.
        let mut state = State::entry("mem0");
        state.step(&Insn::Test64 { a: 2, b: 2 }, 0, &[]).unwrap();
        assert_eq!(state.decide_zf(&[]).unwrap(), Decision::Unknown);
        // With rdx set to zero first, the test decides true exactly.
        let mut state = State::entry("mem0");
        state
            .step(&Insn::Mov64Imm32 { reg: 2, imm: 0 }, 0, &[])
            .unwrap();
        state.step(&Insn::Test64 { a: 2, b: 2 }, 7, &[]).unwrap();
        assert_eq!(state.decide_zf(&[]).unwrap(), Decision::True);
    }

    #[test]
    fn store_load_forwarding_is_exact() {
        // mov byte [rdi], al then movzx r8d, byte [rdi]: forwards al exactly.
        let mut state = State::entry("mem0");
        state
            .step(
                &Insn::Store8 {
                    base: 7,
                    disp: 0,
                    src8: 0,
                },
                0,
                &[],
            )
            .unwrap();
        state
            .step(
                &Insn::MovzxLoad8 {
                    dst32: 8,
                    base: 7,
                    disp: 0,
                },
                2,
                &[],
            )
            .unwrap();
        // r8's value is zext64(zext32(trunc8(rax))) — the stored byte.
        let rendered = format!("{}", state.regs[8]);
        assert!(
            rendered.contains("entry_rax"),
            "forwarded byte must be the stored value: {rendered}"
        );
        assert_eq!(state.accesses.len(), 2, "both accesses are obligations");
        assert!(state.accesses[0].write);
        assert!(!state.accesses[1].write);
    }

    fn trunc_distributes_over_zext_addition() {
        // trunc8(zext32(x) + zext32(y)) collapses to x +8 y - the lane-
        // arithmetic collapse byte filters rely on.  The operands here are
        // width-8 loads, so the inner truncations collapse exactly.
        let x = Term::Load8("mem0", Rc::new(Term::NatLit(3)));
        let y = Term::Load8("mem0", Rc::new(Term::NatLit(4)));
        let wide = Term::Trunc(
            crate::logic::Sort::Bv8,
            Rc::new(Term::BvAdd(
                Rc::new(Term::Zext(crate::logic::Sort::Bv32, Rc::new(x.clone()))),
                Rc::new(Term::Zext(crate::logic::Sort::Bv32, Rc::new(y.clone()))),
            )),
        );
        let collapsed = simplify(&wide);
        assert_eq!(
            collapsed,
            Term::BvAdd(Rc::new(x), Rc::new(y)),
            "machine-width addition must collapse to width-8 lane addition"
        );
    }

    #[test]
    fn trunc_distribution_is_exact_modular_arithmetic() {
        // Native-width operands narrow soundly too: trunc8(a32 + b32) is
        // trunc8(a32) +8 trunc8(b32) - a ring homomorphism, not a heuristic.
        let a = Term::var("a", crate::logic::Sort::Bv32);
        let b = Term::var("b", crate::logic::Sort::Bv32);
        let wide = Term::Trunc(
            crate::logic::Sort::Bv8,
            Rc::new(Term::BvAdd(Rc::new(a.clone()), Rc::new(b.clone()))),
        );
        let narrowed = simplify(&wide);
        let expect = Term::BvAdd(
            Rc::new(Term::Trunc(crate::logic::Sort::Bv8, Rc::new(a))),
            Rc::new(Term::Trunc(crate::logic::Sort::Bv8, Rc::new(b))),
        );
        assert_eq!(narrowed, expect, "truncation narrows operandwise exactly");
    }

    #[test]
    fn trunc_collapse_survives_zext64_wrapping() {
        // The machine shape: a 32-bit add zero-extended into the 64-bit
        // architectural register, then truncated for a byte store.
        // trunc8(zext64(add32(zext32(x8), zext32(y8)))) must collapse all
        // the way to x8 +8 y8 - the fixpoint iteration is what reaches
        // through the intermediate zext-collapse form.
        let x = Term::Load8("mem0", Rc::new(Term::NatLit(3)));
        let y = Term::Load8("mem0", Rc::new(Term::NatLit(4)));
        let machine_shape = Term::Trunc(
            crate::logic::Sort::Bv8,
            Rc::new(Term::Zext(
                crate::logic::Sort::Bv64,
                Rc::new(Term::BvAdd(
                    Rc::new(Term::Zext(crate::logic::Sort::Bv32, Rc::new(x.clone()))),
                    Rc::new(Term::Zext(crate::logic::Sort::Bv32, Rc::new(y.clone()))),
                )),
            )),
        );
        let collapsed = simplify(&machine_shape);
        // The width collapse is the pinned property; the commutative
        // operand order is the canonicalizer's choice (ordering keys are
        // structural hashes, not semantic), so accept either arrangement
        // of the two lanes.
        let either = collapsed == Term::BvAdd(Rc::new(x.clone()), Rc::new(y.clone()))
            || collapsed == Term::BvAdd(Rc::new(y.clone()), Rc::new(x.clone()));
        assert!(
            either,
            "the full machine shape must collapse to width-8 lane addition, got {collapsed:?}"
        );
        assert!(
            matches!(collapsed, Term::BvAdd(..)),
            "collapsed must be a lane addition"
        );
    }

    #[test]
    fn map_prefixes_forward_positional_content() {
        // A byte read provably inside a map prefix forwards the positional
        // content with the position variable bound to the offset - the
        // lane-recurrence readback.  Positions outside forward nothing.
        let mut state = State::entry("mem0");
        let k = Term::var("k", crate::logic::Sort::Nat);
        let dst = Term::var("dst", crate::logic::Sort::Nat);
        let src = Term::var("src", crate::logic::Sort::Nat);
        let content = Term::Load8(
            "mem0",
            Rc::new(Term::NatAdd(Rc::new(src.clone()), Rc::new(k.clone()))),
        );
        state.map_prefixes.push(PrefixMap {
            dst: dst.clone(),
            len: Term::var("n", crate::logic::Sort::Nat),
            var: "k",
            expr: content.clone(),
        });
        // Address dst+5 inside [dst, dst+n) under the hypothesis n > 5.
        let address = Term::NatAdd(Rc::new(dst.clone()), Rc::new(Term::NatLit(5)));
        let hyps = [crate::logic::NatCmp::Lt(
            Term::NatLit(5),
            Term::var("n", crate::logic::Sort::Nat),
        )];
        let forwarded = state.read_byte(&address, &hyps).expect("forwards");
        // Position is (dst+5)-dst = 5 after hypothesis-directed
        // cancellation - the content at position 5 is mem0[src+5].
        let expected = Term::Load8(
            "mem0",
            Rc::new(Term::NatAdd(Rc::new(src.clone()), Rc::new(Term::NatLit(5)))),
        );
        assert_eq!(forwarded, expected, "positional content at the offset");
        // Outside the prefix - an address provably before dst does not forward.
    }

    #[test]
    fn loads_from_initial_memory_are_indexed_exactly() {
        // movzx r8d, byte [rsi] with no prior store: mem0[bv2nat(entry_rsi)].
        let state = run(&[0x44, 0x0f, 0xb6, 0x06]);
        let rendered = format!("{}", state.regs[8]);
        assert!(
            rendered.contains("mem0[bv2nat(entry_rsi:BV<64>)]"),
            "initial-memory load must index the exact base register: {rendered}"
        );
    }

    #[test]
    fn distinct_literal_addresses_forward_correctly() {
        // store at [rdi], then load at [rdi+1]-equivalent distinct address:
        // use disp forms — store [rdi+0], load [rsi] where rsi=rdi+1 unknown
        // is undecidable; but two literal-different bases must not alias.
        let mut state = State::entry("mem0");
        state
            .step(&Insn::Mov64Imm32 { reg: 7, imm: 100 }, 0, &[])
            .unwrap();
        state
            .step(
                &Insn::Store8 {
                    base: 7,
                    disp: 0,
                    src8: 0,
                },
                7,
                &[],
            )
            .unwrap();
        // Load through a different register with a distinct literal value.
        state
            .step(&Insn::Mov64Imm32 { reg: 6, imm: 200 }, 9, &[])
            .unwrap();
        state
            .step(
                &Insn::MovzxLoad8 {
                    dst32: 8,
                    base: 6,
                    disp: 0,
                },
                16,
                &[],
            )
            .unwrap();
        let rendered = format!("{}", state.regs[8]);
        assert!(
            rendered.contains("mem0"),
            "provably distinct address must fall through to initial memory: {rendered}"
        );
    }

    #[test]
    fn byte_readback_truncation_joins_wide_lane_addition() {
        // The width half of the bpp>1 readback join: only the low byte of
        // the previous lane was stored, but adding it byte-modulo is the
        // same as adding the wide previous lane and truncating afterward.
        // This is the exact modular-collapse shape the strided machine's
        // movzx/add/store sequence relies on.
        let input = Term::Load8("mem0", Rc::new(Term::var("p", crate::logic::Sort::Nat)));
        let previous = Term::var("lane", crate::logic::Sort::Bv32);
        let sum = Term::BvAdd(
            Rc::new(Term::Zext(crate::logic::Sort::Bv32, Rc::new(input.clone()))),
            Rc::new(Term::Zext(
                crate::logic::Sort::Bv32,
                Rc::new(Term::Trunc(
                    crate::logic::Sort::Bv8,
                    Rc::new(previous.clone()),
                )),
            )),
        );
        let stored = Term::Trunc(crate::logic::Sort::Bv8, Rc::new(sum));
        let wide = Term::Trunc(
            crate::logic::Sort::Bv8,
            Rc::new(Term::BvAdd(
                Rc::new(Term::Zext(crate::logic::Sort::Bv32, Rc::new(input))),
                Rc::new(previous),
            )),
        );
        assert!(
            crate::proof::terms_congruent_under(&stored, &wide, &[]),
            "byte readback truncation must join the wide lane addition
stored: {stored:?}
wide: {wide:?}"
        );
    }

    #[test]
    fn strided_readback_joins_edge_forward_lane() {
        // The core bpp>1 positional join: reading output[i-4] through the
        // map prefix and adding input(i) must be exactly the positional
        // content at i.  This exercises map-prefix forwarding, hypothesis-
        // directed position normalization, one-step lane unfolding,
        // floor-shift division arithmetic, and byte truncation in one shape.
        let spec = crate::spec::parse_spec(
            "length 4..=64
             abi output-input-len
             def lane = fold(m, 0, k / 4 + 1, const32(0), add32(acc, zext32(input(k - (k / 4) * 4 + m * 4))))
             output[0..len] = map(k, trunc8(lane))",
        )
        .expect("strided spec parses");
        let derived = crate::spec_audit::derive(&spec).expect("strided spec derives");
        let fact = derived.map_postcondition.first().expect("map fact");
        let i = Term::var("i", crate::logic::Sort::Nat);
        let dst = Term::var("dst", crate::logic::Sort::Nat);
        let src = Term::var("src", crate::logic::Sort::Nat);
        let minus4 = Term::NatSub(Rc::new(i.clone()), Rc::new(Term::NatLit(4)));
        let hyps = [crate::logic::NatCmp::Le(Term::NatLit(4), i.clone())];

        let mut state = State::entry("mem0");
        state.map_prefixes.push(PrefixMap {
            dst: dst.clone(),
            len: i.clone(),
            var: fact.var,
            expr: fact.expr.clone(),
        });
        let read_address = Term::NatAdd(Rc::new(dst.clone()), Rc::new(minus4));
        let readback = state
            .read_byte(&read_address, &hyps)
            .expect("map readback forwards");
        let input = Term::Load8(
            "mem0",
            Rc::new(Term::NatAdd(Rc::new(src), Rc::new(i.clone()))),
        );
        let sum = Term::BvAdd(
            Rc::new(Term::Zext(crate::logic::Sort::Bv32, Rc::new(input.clone()))),
            Rc::new(Term::Zext(crate::logic::Sort::Bv32, Rc::new(readback))),
        );
        let stored = Term::Trunc(crate::logic::Sort::Bv8, Rc::new(sum));
        let expected = fact.expr.substitute(fact.var, crate::logic::Sort::Nat, &i);
        assert!(
            crate::proof::terms_congruent_under(&stored, &expected, &hyps),
            "readback sum must join the edge-forward lane
stored: {stored:?}
expected: {expected:?}"
        );
    }

    #[test]
    fn branchless_scanline_parity_uses_exact_xor_inverse() {
        // rows2 computes r11 = 1 when the scanline count is even and 0
        // when odd.  The branchy machine materializes that case split with
        // a forward merge; the branch-free machine shape is the exact bit
        // inverse r11d = 1 xor (r8d & 1), inside the already-supported
        // instruction vocabulary and requiring no conditional fragment.
        let mut state = State::entry("mem0");
        for (at, insn) in [
            Insn::Mov64 { dst: 1, src: 8 },
            Insn::And32Imm { reg: 1, imm: 1 },
            Insn::Mov32Imm { reg: 11, imm: 1 },
            Insn::Xor32 { dst: 11, src: 1 },
        ]
        .iter()
        .enumerate()
        {
            state.step(insn, at, &[]).expect("branchless parity step");
        }
        let parity = Term::BvAnd(
            Rc::new(Term::Trunc(
                Sort::Bv32,
                Rc::new(Term::var("entry_r8", Sort::Bv64)),
            )),
            Rc::new(Term::BvLit(Sort::Bv32, 1)),
        );
        let expected = Term::Zext(
            Sort::Bv64,
            Rc::new(Term::BvXor(
                Rc::new(Term::BvLit(Sort::Bv32, 1)),
                Rc::new(parity),
            )),
        );
        assert!(
            crate::proof::terms_congruent(&state.regs[11], &expected),
            "branchless parity must be exactly 1 xor (r8 & 1): {} vs {expected}",
            state.regs[11]
        );
    }

    #[test]
    fn commutative_constructor_order_is_stable_for_shift_mask_rounds() {
        // CRC-style rounds always pair a shifted accumulator with a mask.
        // Constructor rank must dominate the content hash: otherwise the
        // canonical operand order can alternate from round to round as the
        // mask contents grow, destroying the fixed machine/evidence shape.
        let x = Term::var("x", Sort::Bv32);
        let shifted = Term::BvShr(Rc::new(x.clone()), 1);
        let mask = Term::BvAnd(Rc::new(x), Rc::new(Term::BvLit(Sort::Bv32, 3988292384)));
        let forward = simplify(&Term::BvXor(
            Rc::new(shifted.clone()),
            Rc::new(mask.clone()),
        ));
        let backward = simplify(&Term::BvXor(Rc::new(mask), Rc::new(shifted)));
        assert_eq!(forward, backward, "constructor-stable canonical order");
        assert!(
            matches!(forward, Term::BvXor(ref a, ref b)
                if matches!(a.as_ref(), Term::BvAnd(..)) && matches!(b.as_ref(), Term::BvShr(..))),
            "the canonical order is fixed by constructor rank before content: {forward:?}"
        );
    }

    #[test]
    fn fold_step_raw_shape_is_preserved_while_bounds_simplify() {
        // Fold evidence is written in machine-matching form.  Simplifying
        // the still-bound step would canonicalize it away from that shape;
        // once unfolded, the exposed body is simplified as an ordinary term.
        let a = Term::var("a", Sort::Bv32);
        let b = Term::var("b", Sort::Bv32);
        let step = Term::BvXor(Rc::new(a), Rc::new(b));
        let fold = Term::Fold {
            recurrence: "probe",
            memory: "mem0",
            low: Rc::new(Term::NatAdd(
                Rc::new(Term::NatLit(0)),
                Rc::new(Term::NatLit(0)),
            )),
            high: Rc::new(Term::var("n", Sort::Nat)),
            init: Rc::new(Term::BvLit(Sort::Bv32, 0)),
            step_var: "j",
            acc_var: "acc",
            step: Rc::new(step.clone()),
        };
        let simplified = simplify(&fold);
        let Term::Fold {
            low,
            step: simplified_step,
            ..
        } = &simplified
        else {
            panic!("fold shape must survive simplification");
        };
        assert_eq!(**low, Term::NatLit(0), "fold bounds still simplify");
        assert_eq!(
            simplified_step.as_ref(),
            &step,
            "bound step body keeps its raw machine-matching shape"
        );
    }

    #[test]
    fn literal_natural_arithmetic_folds_only_when_defined() {
        let lit = Term::NatLit;
        assert_eq!(
            simplify(&Term::NatAdd(Rc::new(lit(2)), Rc::new(lit(3)))),
            lit(5)
        );
        assert_eq!(
            simplify(&Term::NatSub(Rc::new(lit(4)), Rc::new(lit(1)))),
            lit(3)
        );
        let undefined = Term::NatSub(Rc::new(lit(1)), Rc::new(lit(4)));
        assert_eq!(
            simplify(&undefined),
            undefined,
            "negative natural subtraction is partial and must not saturate silently"
        );
        assert_eq!(simplify(&Term::NatDiv(4, Rc::new(lit(3)))), lit(0));
    }

    #[test]
    fn cmovae_zero_extends_in_both_arms() {
        let mut state = State::entry("mem0");
        state.regs[0] = Term::BvLit(Sort::Bv64, 0xffff_ffff_0000_0007);
        state.regs[1] = Term::BvLit(Sort::Bv64, 0xffff_ffff_0000_0003);
        // cmp ecx, eax computes 3 - 7: borrow, so cmovae must not fire.
        // IA-32e mode still zeroes the upper half of the destination —
        // only the low 32 bits of the old value survive (SDM CMOVcc:
        // `ELSE DEST[63:32] := 0` for a 32-bit operand).
        state
            .step(&Insn::Cmp32 { left: 1, right: 0 }, 0, &[])
            .unwrap();
        state
            .step(
                &Insn::Cmov32 {
                    condition: CmovCondition::AboveEqual,
                    dst: 0,
                    src: 1,
                },
                2,
                &[],
            )
            .unwrap();
        assert_eq!(state.regs[0], Term::BvLit(Sort::Bv64, 7));

        // Reverse the comparison: no borrow.  The true move sees only the
        // low 32 bits of the source and zero-extends them.
        state
            .step(&Insn::Cmp32 { left: 0, right: 1 }, 4, &[])
            .unwrap();
        state
            .step(
                &Insn::Cmov32 {
                    condition: CmovCondition::AboveEqual,
                    dst: 0,
                    src: 1,
                },
                6,
                &[],
            )
            .unwrap();
        assert_eq!(state.regs[0], Term::BvLit(Sort::Bv64, 3));
    }

    #[test]
    fn test32_cmovnz_and_cmp32_cmovs_are_exact() {
        let mut state = State::entry("mem0");
        state.regs[0] = Term::BvLit(Sort::Bv64, 0);
        state.regs[1] = Term::BvLit(Sort::Bv64, 5);
        state.step(&Insn::Test32 { a: 1, b: 1 }, 0, &[]).unwrap();
        state
            .step(
                &Insn::Cmov32 {
                    condition: CmovCondition::Nonzero,
                    dst: 0,
                    src: 1,
                },
                2,
                &[],
            )
            .unwrap();
        assert_eq!(state.regs[0], Term::BvLit(Sort::Bv64, 5));

        state.regs[0] = Term::BvLit(Sort::Bv64, 0);
        state.regs[1] = Term::BvLit(Sort::Bv64, 3);
        state.regs[2] = Term::BvLit(Sort::Bv64, 7);
        state
            .step(&Insn::Cmp32 { left: 1, right: 2 }, 4, &[])
            .unwrap();
        state
            .step(
                &Insn::Cmov32 {
                    condition: CmovCondition::Sign,
                    dst: 0,
                    src: 1,
                },
                6,
                &[],
            )
            .unwrap();
        assert_eq!(state.regs[0], Term::BvLit(Sort::Bv64, 3));
    }

    #[test]
    fn unknown_carry_fails_closed_and_malformed_select_is_rejected() {
        let mut state = State::entry("mem0");
        let err = state
            .step(
                &Insn::Cmov32 {
                    condition: CmovCondition::AboveEqual,
                    dst: 0,
                    src: 1,
                },
                0,
                &[],
            )
            .unwrap_err();
        assert!(err.contains("unknown carry"), "{err}");

        let bad = Term::BvSelect(
            Rc::new(Term::BvLit(Sort::Bv32, 1)),
            Rc::new(Term::BvLit(Sort::Bv32, 1)),
            Rc::new(Term::BvLit(Sort::Bv64, 0)),
        );
        assert!(bad.check().is_err(), "select branches must share one width");
    }

    #[test]
    fn sub64_tracks_exact_natural_difference_and_select_condition_widths_collapse() {
        let mut state = State::entry("mem0");
        state.nats[9] = Some(Term::NatLit(49));
        state.nats[1] = Some(Term::NatLit(3));
        state.regs[9] = Term::BvLit(Sort::Bv64, 49);
        state.regs[1] = Term::BvLit(Sort::Bv64, 3);
        state.step(&Insn::Sub64 { dst: 9, src: 1 }, 0, &[]).unwrap();
        assert_eq!(state.regs[9], Term::BvLit(Sort::Bv64, 46));
        assert_eq!(
            state.nats[9],
            Some(Term::NatSub(
                Rc::new(Term::NatLit(49)),
                Rc::new(Term::NatLit(3))
            ))
        );

        let valid = Term::var("valid", Sort::Bv32);
        let widened = Term::Zext(Sort::Bv64, Rc::new(valid.clone()));
        let selected = simplify(&Term::BvSelect(
            Rc::new(widened),
            Rc::new(Term::BvLit(Sort::Bv32, 7)),
            Rc::new(Term::BvLit(Sort::Bv32, 0)),
        ));
        assert_eq!(
            selected,
            Term::BvSelect(
                Rc::new(valid),
                Rc::new(Term::BvLit(Sort::Bv32, 7)),
                Rc::new(Term::BvLit(Sort::Bv32, 0)),
            )
        );
    }

    #[test]
    fn arithmetic32_natural_correspondences_are_obligation_conditional() {
        let mut state = State::entry("mem0");
        state.nats[1] = Some(Term::var("x", Sort::Nat));
        state.regs[1] = Term::var("xbv", Sort::Bv64);
        state.step(&Insn::Sub32 { dst: 1, src: 2 }, 0, &[]).unwrap();
        assert!(
            state.nats[1].is_none(),
            "unknown right operand cannot produce a nat"
        );
        state.nats[1] = Some(Term::var("x", Sort::Nat));
        state.nats[2] = Some(Term::NatLit(4));
        state.step(&Insn::Sub32 { dst: 1, src: 2 }, 2, &[]).unwrap();
        assert!(
            state.nats[1].is_none(),
            "an undecided width guard drops the nat without blocking data arithmetic"
        );
        state.nats[1] = Some(Term::NatLit(9));
        state.step(&Insn::Sub32 { dst: 1, src: 2 }, 4, &[]).unwrap();
        assert_eq!(
            state.nats[1],
            Some(Term::NatSub(
                Rc::new(Term::NatLit(9)),
                Rc::new(Term::NatLit(4))
            )),
            "decidable small subtraction is exact"
        );

        let mut shifted = State::entry("mem0");
        shifted.nats[1] = Some(Term::NatLit(9));
        shifted
            .step(&Insn::Shr32 { reg: 1, imm: 1 }, 0, &[])
            .unwrap();
        assert_eq!(
            shifted.nats[1],
            Some(Term::NatDiv(2, Rc::new(Term::NatLit(9))))
        );
    }

    #[test]
    fn select_unsigned_comparison_complement_canonicalizes() {
        let x = Term::var("x", Sort::Bv32);
        let w = Term::var("w", Sort::Bv32);
        let then = Term::var("then", Sort::Bv32);
        let otherwise = Term::var("otherwise", Sort::Bv32);
        let machine = Term::BvSelect(
            Rc::new(Term::BvUle(Rc::new(w.clone()), Rc::new(x.clone()))),
            Rc::new(otherwise.clone()),
            Rc::new(then.clone()),
        );
        let spec = Term::BvSelect(
            Rc::new(Term::BvUlt(Rc::new(x), Rc::new(w))),
            Rc::new(then),
            Rc::new(otherwise),
        );
        assert_eq!(simplify(&machine), simplify(&spec));
    }

    #[test]
    fn load_access_records_write_before_read_provenance() {
        let mut state = State::entry("mem0");
        state
            .step(
                &Insn::Store8 {
                    base: 7,
                    disp: 0,
                    src8: 0,
                },
                0,
                &[],
            )
            .unwrap();
        state
            .step(
                &Insn::MovzxLoad8 {
                    dst32: 8,
                    base: 7,
                    disp: 0,
                },
                2,
                &[],
            )
            .unwrap();
        assert!(state.accesses[0].write);
        assert!(
            state.accesses[1].proven_written,
            "a load forwarded from the execution's own write is write-before-read"
        );

        let mut fresh = State::entry("mem0");
        fresh
            .step(
                &Insn::MovzxLoad8 {
                    dst32: 8,
                    base: 7,
                    disp: 0,
                },
                0,
                &[],
            )
            .unwrap();
        assert!(
            !fresh.accesses[0].proven_written,
            "a fallthrough initial-memory load must keep initialized-region discipline"
        );
    }
}
