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

use crate::arena::TermId;
use crate::arena_logic::{ANatCmp, normalize_nat_under_arena};
use crate::logic::{Decision, Sort};
use crate::x86::{CmovCondition, Insn};

/// The zero-flag state: ZF holds iff this bitvector term is zero.  Every
/// flag-writing instruction in the vocabulary sets ZF from its result, so
/// a single source term is exact.  `nat` is the natural interpretation of
/// the same value when one exists — branch decisions use it, because zero
/// tests on naturals are decidable in the linear fragment while bitvector
/// equality in general is not.
#[derive(Debug, Clone)]
pub struct ZfSource {
    pub bv: TermId,
    pub nat: Option<TermId>,
}

/// One recorded memory write: byte address (natural) and value (bv8).
#[derive(Debug, Clone)]
pub struct Write {
    pub address: TermId,
    pub value: TermId,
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
    pub address: TermId,
    pub length: TermId,
    pub write: bool,
    /// For a read, the exact load-resolution proof established that the
    /// byte comes from memory this execution previously wrote (directly,
    /// or inductively through a copy/map summary).  Such a read observes
    /// no uninitialized input state; it may be checked as write-before-read
    /// inside a writable region.  Reads falling through to initial memory
    /// leave this false and keep the ordinary initialized-region rule.
    pub proven_written: bool,
    /// Hypotheses in scope at the access point (loop-invariant bounds).
    pub hypotheses: Vec<ANatCmp>,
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
    pub condition: ANatCmp,
    /// Hypotheses in scope at the arithmetic point.
    pub hypotheses: Vec<ANatCmp>,
    pub at: usize,
}

/// A copy-prefix summary: bytes `[dst, dst+len)` of the current memory
/// equal bytes `[src, src+len)` of the initial memory.  This is the exact
/// summarization a copy loop invariant induces — memory contents over a
/// symbolic-length prefix cannot be enumerated, but their provenance is
/// exact.
#[derive(Debug, Clone)]
pub struct PrefixCopy {
    pub dst: TermId,
    pub src: TermId,
    pub len: TermId,
}

/// An in-scope pointwise map summary: bytes `[dst, dst+len)` of current
/// memory carry, position by position, the content expression with the
/// position variable bound.  Parallel to PrefixCopy so the copy-only
/// provenance machinery never encounters one.
#[derive(Debug, Clone)]
pub struct PrefixMap {
    pub dst: TermId,
    pub len: TermId,
    pub var: &'static str,
    pub expr: TermId,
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
    Written(TermId),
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

pub fn memory_ranges_of(arena: &crate::arena::Arena, term: TermId) -> Vec<(TermId, TermId)> {
    let mut ranges = Vec::new();
    collect_memory_ranges(arena, term, &mut ranges);
    ranges
}

fn collect_memory_ranges(
    arena: &crate::arena::Arena,
    term: TermId,
    ranges: &mut Vec<(TermId, TermId)>,
) {
    collect_memory_ranges_under(arena, term, ranges, None);
}

fn collect_memory_ranges_under(
    arena: &crate::arena::Arena,
    term: TermId,
    ranges: &mut Vec<(TermId, TermId)>,
    fold_binder: Option<crate::arena::SymbolId>,
) {
    match arena.node_cloned(term) {
        Node::Fold {
            low,
            high,
            step,
            init,
            step_var,
            ..
        } => {
            ranges.push((low, high));
            collect_memory_ranges_under(arena, step, ranges, Some(step_var));
            collect_memory_ranges_under(arena, init, ranges, fold_binder);
            collect_memory_ranges_under(arena, low, ranges, fold_binder);
            collect_memory_ranges_under(arena, high, ranges, fold_binder);
        }
        Node::Load8(_, index) => {
            // A load at the fold binder is the per-index read the range
            // already accounts for; every other load is a dependency of
            // its own.
            let at_binder = matches!(
                (fold_binder, arena.node_cloned(index)),
                (Some(name), Node::Var(var, Sort::Nat)) if var == name
            );
            if !at_binder {
                let one = arena.nat_lit(1);
                let end = arena.nat_add(index, one);
                ranges.push((index, end));
            }
            collect_memory_ranges_under(arena, index, ranges, fold_binder);
        }
        // Every other variant descends through the shared exhaustive
        // child enumeration: comparisons, selects, divisions and literals
        // cannot hide a memory dependency from the interference analysis.
        other => {
            for child in crate::arena::node_children(&other) {
                collect_memory_ranges_under(arena, child, ranges, fold_binder);
            }
        }
    }
}

/// Whether every free use of a fold index is exactly the address of a
/// load from the memory object being relocated.  Copy-prefix relocation
/// changes the absolute interval the index ranges over.  That is sound
/// for a positional memory scan - destination position j reads the same
/// byte as its source counterpart - but not for arithmetic or control
/// uses of the absolute index, nor for uses as an address expression
/// with a nontrivial offset.  Nested fold binders shadow the outer index
/// lexically, so their bodies are not uses of the outer position.
fn positional_memory_scan(
    arena: &crate::arena::Arena,
    id: TermId,
    index: crate::arena::SymbolId,
    memory: crate::arena::SymbolId,
) -> bool {
    match arena.node_cloned(id) {
        Node::Var(sym, Sort::Nat) => sym != index,
        Node::Load8(load_memory, address) => {
            if load_memory == memory
                && matches!(arena.node(address), Node::Var(sym, Sort::Nat) if sym == index)
            {
                true
            } else {
                positional_memory_scan(arena, address, index, memory)
            }
        }
        Node::Fold {
            low,
            high,
            init,
            step_var,
            acc_var,
            step,
            ..
        } => {
            positional_memory_scan(arena, low, index, memory)
                && positional_memory_scan(arena, high, index, memory)
                && positional_memory_scan(arena, init, index, memory)
                && (step_var == index
                    || acc_var == index
                    || positional_memory_scan(arena, step, index, memory))
        }
        other => crate::arena::node_children(&other)
            .into_iter()
            .all(|child| positional_memory_scan(arena, child, index, memory)),
    }
}

/// Ranges that the relocation pass will actually rewrite.  This scanner
/// must stay coupled to `relocate_folds`: a range merely matching a copy
/// prefix is not covered when the fold step is not a positional memory
/// scan, because then the fold remains a read of at-call destination
/// memory and the pristine-memory interference analysis must account for
/// it.
fn relocatable_memory_ranges(
    arena: &crate::arena::Arena,
    memory_object: crate::arena::SymbolId,
    term: TermId,
    prefixes: &[PrefixCopy],
    hypotheses: &[ANatCmp],
    out: &mut Vec<(TermId, TermId)>,
) -> Result<(), String> {
    match arena.node_cloned(term) {
        Node::Fold {
            low,
            high,
            init,
            step_var,
            memory,
            step,
            ..
        } => {
            for prefix in prefixes {
                let same_low = ANatCmp::Eq(low, prefix.dst).decide_under(arena, hypotheses)?;
                let prefix_high = arena.nat_add(prefix.dst, prefix.len);
                let same_high = ANatCmp::Eq(high, prefix_high).decide_under(arena, hypotheses)?;
                if same_low == Decision::True
                    && same_high == Decision::True
                    && memory == memory_object
                    && positional_memory_scan(arena, step, step_var, memory)
                {
                    out.push((low, high));
                    break;
                }
            }
            relocatable_memory_ranges(arena, memory_object, low, prefixes, hypotheses, out)?;
            relocatable_memory_ranges(arena, memory_object, high, prefixes, hypotheses, out)?;
            relocatable_memory_ranges(arena, memory_object, init, prefixes, hypotheses, out)?;
            // `relocate_folds` deliberately does not descend into a fold
            // body: the index there is positional, not a free memory
            // interval.  Nested folds inside the body therefore stay
            // pristine-memory dependencies even when their own ranges
            // match a prefix.
            Ok(())
        }
        other => {
            for child in crate::arena::node_children(&other) {
                relocatable_memory_ranges(arena, memory_object, child, prefixes, hypotheses, out)?;
            }
            Ok(())
        }
    }
}

/// Relocate positional memory-scan folds whose range exactly matches the
/// destination range of a copy prefix in scope: the bytes in that range
/// are byte-for-byte the prefix's source bytes of the initial memory, so
/// the fold over memory at the call instant equals the fold over the
/// initial memory at the source range.  The equality itself is inductive
/// - pointwise-equal ranges fold equally by induction on the range - and
/// is a trusted rule of the fold calculus here, exactly the status of the
/// unfold rules.  Anything short of an exact positional match in the
/// caller's memory object is left in place, where the interference
/// analysis treats it as at-call memory.
pub fn relocate_folds(
    arena: &crate::arena::Arena,
    memory_object: crate::arena::SymbolId,
    term: TermId,
    prefixes: &[PrefixCopy],
    hypotheses: &[ANatCmp],
) -> Result<TermId, String> {
    Ok(match arena.node_cloned(term) {
        Node::Fold {
            recurrence,
            memory,
            low,
            high,
            init,
            step_var,
            acc_var,
            step,
        } => {
            let mut relocated_low = low;
            let mut relocated_high = high;
            for prefix in prefixes {
                let same_low = ANatCmp::Eq(low, prefix.dst).decide_under(arena, hypotheses)?;
                let prefix_high = arena.nat_add(prefix.dst, prefix.len);
                let same_high = ANatCmp::Eq(high, prefix_high).decide_under(arena, hypotheses)?;
                if same_low == Decision::True
                    && same_high == Decision::True
                    && memory == memory_object
                    && positional_memory_scan(arena, step, step_var, memory)
                {
                    relocated_low = prefix.src;
                    relocated_high = arena.nat_add(prefix.src, prefix.len);
                    break;
                }
            }
            let rlow = relocate_folds(arena, memory_object, relocated_low, prefixes, hypotheses)?;
            let rhigh = relocate_folds(arena, memory_object, relocated_high, prefixes, hypotheses)?;
            let rinit = relocate_folds(arena, memory_object, init, prefixes, hypotheses)?;
            // The fold body is not descended into: byte references inside
            // the step are positional under the binder, exactly the legacy
            // discipline - and the names are positional in the arena too,
            // so the symbol ids are reused as-is.
            arena.fold_reuse(
                recurrence, memory, rlow, rhigh, rinit, step_var, acc_var, step,
            )
        }
        Node::Zext(sort, inner) => {
            let rx = relocate_folds(arena, memory_object, inner, prefixes, hypotheses)?;
            arena.zext(sort, rx)
        }
        Node::Trunc(sort, inner) => {
            let rx = relocate_folds(arena, memory_object, inner, prefixes, hypotheses)?;
            arena.trunc(sort, rx)
        }
        Node::NatToBv(sort, inner) => {
            let rx = relocate_folds(arena, memory_object, inner, prefixes, hypotheses)?;
            arena.nat_to_bv(sort, rx)
        }
        Node::BvToNat(inner) => {
            let rx = relocate_folds(arena, memory_object, inner, prefixes, hypotheses)?;
            arena.bv_to_nat(rx)
        }
        Node::BvShr(inner, k) => {
            let rx = relocate_folds(arena, memory_object, inner, prefixes, hypotheses)?;
            arena.bv_shr(rx, k)
        }
        Node::NatAdd(a, b) => {
            let ra = relocate_folds(arena, memory_object, a, prefixes, hypotheses)?;
            let rb = relocate_folds(arena, memory_object, b, prefixes, hypotheses)?;
            arena.nat_add(ra, rb)
        }
        Node::NatSub(a, b) => {
            let ra = relocate_folds(arena, memory_object, a, prefixes, hypotheses)?;
            let rb = relocate_folds(arena, memory_object, b, prefixes, hypotheses)?;
            arena.nat_sub(ra, rb)
        }
        Node::NatScale(k, inner) => {
            let rx = relocate_folds(arena, memory_object, inner, prefixes, hypotheses)?;
            arena.nat_scale(k, rx)
        }
        Node::NatDiv(k, inner) => {
            let rx = relocate_folds(arena, memory_object, inner, prefixes, hypotheses)?;
            arena.nat_div(k, rx)
        }
        Node::BvAdd(a, b) => {
            let ra = relocate_folds(arena, memory_object, a, prefixes, hypotheses)?;
            let rb = relocate_folds(arena, memory_object, b, prefixes, hypotheses)?;
            arena.bv_add(ra, rb)
        }
        Node::BvSub(a, b) => {
            let ra = relocate_folds(arena, memory_object, a, prefixes, hypotheses)?;
            let rb = relocate_folds(arena, memory_object, b, prefixes, hypotheses)?;
            arena.bv_sub(ra, rb)
        }
        Node::BvXor(a, b) => {
            let ra = relocate_folds(arena, memory_object, a, prefixes, hypotheses)?;
            let rb = relocate_folds(arena, memory_object, b, prefixes, hypotheses)?;
            arena.bv_xor(ra, rb)
        }
        Node::BvAnd(a, b) => {
            let ra = relocate_folds(arena, memory_object, a, prefixes, hypotheses)?;
            let rb = relocate_folds(arena, memory_object, b, prefixes, hypotheses)?;
            arena.bv_and(ra, rb)
        }
        Node::BvUlt(a, b) => {
            let ra = relocate_folds(arena, memory_object, a, prefixes, hypotheses)?;
            let rb = relocate_folds(arena, memory_object, b, prefixes, hypotheses)?;
            arena.bv_ult(ra, rb)
        }
        Node::BvUle(a, b) => {
            let ra = relocate_folds(arena, memory_object, a, prefixes, hypotheses)?;
            let rb = relocate_folds(arena, memory_object, b, prefixes, hypotheses)?;
            arena.bv_ule(ra, rb)
        }
        Node::BvSelect(c, t, e) => {
            let rc = relocate_folds(arena, memory_object, c, prefixes, hypotheses)?;
            let rt = relocate_folds(arena, memory_object, t, prefixes, hypotheses)?;
            let re = relocate_folds(arena, memory_object, e, prefixes, hypotheses)?;
            arena.bv_select(rc, rt, re)
        }
        // Leaves and byte loads carry no fold underneath them.
        Node::NatLit(_) | Node::BvLit(_, _) | Node::Var(_, _) | Node::Load8(_, _) => term,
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
    pub length: TermId,
}

impl LengthDomain {
    /// Exact arithmetic characterization of the declared domain in the
    /// linear-with-division fragment: min <= len <= max, and for stepped
    /// domains len = min + step*floor((len-min)/step).  The equality is
    /// exact for naturals; no modular logic or solver is involved.
    pub fn hypotheses(&self, arena: &crate::arena::Arena) -> Vec<ANatCmp> {
        let mut out = Vec::new();
        if self.min_len > 0 {
            out.push(ANatCmp::Le(arena.nat_lit(self.min_len), self.length));
        }
        out.push(ANatCmp::Le(self.length, arena.nat_lit(self.max_len)));
        if self.len_step > 1 {
            let offset = if self.min_len == 0 {
                self.length
            } else {
                let min_lit = arena.nat_lit(self.min_len);
                arena.nat_sub(self.length, min_lit)
            };
            let step_div = arena.nat_div(self.len_step, offset);
            let steps = arena.nat_scale(self.len_step, step_div);
            let reconstructed = if self.min_len == 0 {
                steps
            } else {
                let min_lit2 = arena.nat_lit(self.min_len);
                arena.nat_add(min_lit2, steps)
            };
            out.push(ANatCmp::Eq(self.length, reconstructed));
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
    pub result: Option<(u8, TermId)>,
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

/// Invalidate copy-prefix facts overlapping a written extent, returning
/// the expired facts.  Exact forwarding keeps a fact only when
/// disjointness is decidable; the caller archives the expired remainder
/// as write-interference history rather than treating absence as proof
/// that the write never happened.
pub fn invalidate_prefixes_overlapping_pub(
    arena: &crate::arena::Arena,
    prefixes: &mut Vec<PrefixCopy>,
    base: TermId,
    len: TermId,
    hypotheses: &[ANatCmp],
    separation: &[(TermId, TermId)],
) -> Vec<PrefixCopy> {
    let end_sum = arena.nat_add(base, len);
    let end = crate::arena_simplify::simplify_arena(arena, end_sum);
    // The write's own contract region, when the whole range is provably
    // inside one: distinct contract regions are disjoint allocations, so
    // a write inside one cannot alias a prefix inside another - the same
    // separation the read side's write-log scan already relies on.  This
    // is what lets a second loop's output writes leave the FIRST loop's
    // scratch prefixes in scope: output and scratch are different regions
    // even though no arithmetic relates their logical bases.
    let range_region = |rbase: TermId, rlen: TermId| -> Option<usize> {
        for (idx, (eb, el)) in separation.iter().enumerate() {
            let lo = ANatCmp::Le(*eb, rbase).decide_under(arena, hypotheses);
            let hi_end = arena.nat_add(rbase, rlen);
            let eend = arena.nat_add(*eb, *el);
            let hi = ANatCmp::Le(hi_end, eend).decide_under(arena, hypotheses);
            if matches!(lo, Ok(Decision::True)) && matches!(hi, Ok(Decision::True)) {
                return Some(idx);
            }
        }
        None
    };
    let write_region = range_region(base, len);
    let mut kept = Vec::new();
    let mut expired = Vec::new();
    for prefix in prefixes.drain(..) {
        let pend_sum = arena.nat_add(prefix.dst, prefix.len);
        let pend = crate::arena_simplify::simplify_arena(arena, pend_sum);
        // Disjoint when the write ends at or below the prefix start,
        // or starts at or above the prefix end.
        let below = ANatCmp::Le(end, prefix.dst).decide_under(arena, hypotheses);
        let above = ANatCmp::Le(pend, base).decide_under(arena, hypotheses);
        let disjoint = matches!(below, Ok(Decision::True)) || matches!(above, Ok(Decision::True));
        let region_disjoint = match (write_region, range_region(prefix.dst, prefix.len)) {
            (Some(w), Some(p)) => w != p,
            _ => false,
        };
        if disjoint || region_disjoint {
            kept.push(prefix);
        } else {
            expired.push(prefix);
        }
    }
    *prefixes = kept;
    expired
}

/// Invalidate map-prefix facts overlapping a written extent, the exact
/// discipline of the copy-prefix variant: exact forwarding drops uncertain
/// facts, while the returned expired facts remain write-interference
/// history for the caller to archive.
pub fn invalidate_map_prefixes_overlapping_pub(
    arena: &crate::arena::Arena,
    prefixes: &mut Vec<PrefixMap>,
    base: TermId,
    len: TermId,
    hypotheses: &[ANatCmp],
    separation: &[(TermId, TermId)],
) -> Vec<PrefixMap> {
    let end_sum = arena.nat_add(base, len);
    let end = crate::arena_simplify::simplify_arena(arena, end_sum);
    let range_region = |rbase: TermId, rlen: TermId| -> Option<usize> {
        for (idx, (eb, el)) in separation.iter().enumerate() {
            let lo = ANatCmp::Le(*eb, rbase).decide_under(arena, hypotheses);
            let hi_end = arena.nat_add(rbase, rlen);
            let eend = arena.nat_add(*eb, *el);
            let hi = ANatCmp::Le(hi_end, eend).decide_under(arena, hypotheses);
            if matches!(lo, Ok(Decision::True)) && matches!(hi, Ok(Decision::True)) {
                return Some(idx);
            }
        }
        None
    };
    let write_region = range_region(base, len);
    let mut kept = Vec::new();
    let mut expired = Vec::new();
    for prefix in prefixes.drain(..) {
        let pend_sum = arena.nat_add(prefix.dst, prefix.len);
        let pend = crate::arena_simplify::simplify_arena(arena, pend_sum);
        let below = ANatCmp::Le(end, prefix.dst).decide_under(arena, hypotheses);
        let above = ANatCmp::Le(pend, base).decide_under(arena, hypotheses);
        let disjoint = matches!(below, Ok(Decision::True)) || matches!(above, Ok(Decision::True));
        let region_disjoint = match (write_region, range_region(prefix.dst, prefix.len)) {
            (Some(w), Some(p)) => w != p,
            _ => false,
        };
        if disjoint || region_disjoint {
            kept.push(prefix);
        } else {
            expired.push(prefix);
        }
    }
    *prefixes = kept;
    expired
}

/// Invalidate exact write forwarding that opaque extents may overwrite.
/// Region-positive writes in a different contract allocation survive even
/// when point arithmetic cannot relate the symbolic bases.  Everything
/// invalidated moves to `expired_writes`: stale as a current memory value,
/// but still part of the interference history a later call-instant memory
/// read may observe.  This is a free function over the individual state
/// fields so callers holding a register-reader closure can mutate only the
/// memory fields.
pub fn invalidate_writes_overlapping_extents_pub(
    arena: &crate::arena::Arena,
    writes: &mut Vec<Write>,
    expired_writes: &mut Vec<Write>,
    separation: &[(TermId, TermId)],
    extents: &[(TermId, TermId)],
    hypotheses: &[ANatCmp],
) -> Result<(), String> {
    let range_region = |rbase: TermId, rlen: TermId| -> Option<usize> {
        for (idx, (eb, el)) in separation.iter().enumerate() {
            let low = ANatCmp::Le(*eb, rbase).decide_under(arena, hypotheses);
            if !matches!(low, Ok(Decision::True)) {
                continue;
            }
            let range_end = arena.nat_add(rbase, rlen);
            let extent_end = arena.nat_add(*eb, *el);
            let high = ANatCmp::Le(range_end, extent_end).decide_under(arena, hypotheses);
            if matches!(high, Ok(Decision::True)) {
                return Some(idx);
            }
        }
        None
    };
    let prior_writes = std::mem::take(writes);
    let mut kept = Vec::new();
    for prior in prior_writes {
        let mut shadowed = false;
        for (base, len) in extents {
            if let (Some(written), Some(written_to)) = (prior.region, range_region(*base, *len)) {
                if written != written_to {
                    continue;
                }
            }
            let inside_low = ANatCmp::Le(*base, prior.address).decide_under(arena, hypotheses)?;
            let end = arena.nat_add(*base, *len);
            let inside_high = ANatCmp::Lt(prior.address, end).decide_under(arena, hypotheses)?;
            match (inside_low, inside_high) {
                (Decision::False, _) | (_, Decision::False) => {}
                _ => shadowed = true,
            }
        }
        if shadowed {
            expired_writes.push(prior);
        } else {
            kept.push(prior);
        }
    }
    *writes = kept;
    Ok(())
}

/// The symbolic machine state.
#[derive(Debug, Clone)]
pub struct State {
    /// 64-bit register values as bitvector terms.
    pub regs: [TermId; 16],
    /// Natural interpretation per register: `Some(t)` asserts the
    /// register's unsigned value is exactly the natural `t`.
    pub nats: [Option<TermId>; 16],
    pub zf: Option<ZfSource>,
    /// SF provenance: the result term whose most significant bit is exactly SF.
    pub sf: Option<TermId>,
    /// CF-clear provenance: a bitvector term nonzero exactly when CF=0.
    /// None means unknown; conditional moves depending on it fail closed.
    pub cf_clear: Option<TermId>,
    /// Natural comparison provenance of CF: `(left, right)` means CF=1
    /// exactly when `left < right` as naturals and CF=0 exactly when
    /// `right <= left`.  This is attached only when the machine operands'
    /// natural readings are exact at the width the flag-writing
    /// instruction observes; otherwise the field is absent and unsigned
    /// branch outcomes carry no arithmetic hypothesis, never a guessed
    /// one.  inc/dec deliberately preserve it because they preserve CF.
    pub cf_comparison: Option<(TermId, TermId)>,
    /// Ordered write log, newest last.  Entries here are exact forwarding
    /// facts about current memory.
    pub writes: Vec<Write>,
    /// Copy-prefix summaries in scope (from assumed invariants).
    pub prefixes: Vec<PrefixCopy>,
    /// Map-prefix summaries in scope (from assumed invariants).
    pub map_prefixes: Vec<PrefixMap>,
    /// Expired write facts, retained forever as interference history.
    /// Invalidation means "not exact forwarding for current memory", never
    /// "this write did not happen": a byte the next opaque call fails to
    /// overwrite is still memory that a later callee reads on entry.  The
    /// union of the live vectors above and these expired vectors is the
    /// write-interference approximation used by strict provenance.
    pub expired_writes: Vec<Write>,
    /// Expired copy-prefix write footprints; see `expired_writes`.
    pub expired_prefixes: Vec<PrefixCopy>,
    /// Expired map-prefix write footprints; see `expired_writes`.
    pub expired_map_prefixes: Vec<PrefixMap>,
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
    pub shadows: Vec<(TermId, TermId)>,
    /// Crossing footprints: each loop summary application records its
    /// instantiated memory-fact extents here together with the
    /// hypotheses in scope at the crossing.  The transitive write-
    /// containment obligation reads them: writes a nested loop performs
    /// inside a crossed inner loop are bounded by the inner footprint,
    /// and that footprint must land in the outer loop's own facts or
    /// the outer crossing's shadow silently loses those writes.
    pub crossing_footprints: Vec<(TermId, TermId, Vec<crate::arena_logic::ANatCmp>)>,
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
    pub separation: Vec<(TermId, TermId)>,
}

/// Arena-native construction shorthand: one scoped borrow per
/// operation, the discipline documented in arena.rs.
use crate::arena::Node;

fn bv64_lit_a(arena: &crate::arena::Arena, value: u64) -> TermId {
    arena.bv_lit(Sort::Bv64, value)
}

/// low32 on arena terms: the exact same collapse discipline as the
/// legacy helper - trunc32(zext64(x)) is exactly x at width 32.
fn low32a(arena: &crate::arena::Arena, term: TermId) -> TermId {
    if let crate::arena::Node::Zext(Sort::Bv64, inner) = arena.node(term).clone() {
        if arena.sort(inner) == Sort::Bv32 {
            return inner;
        }
    }
    arena.trunc(Sort::Bv32, term)
}

fn zext64_32a(arena: &crate::arena::Arena, term: TermId) -> TermId {
    arena.zext(Sort::Bv64, term)
}

fn width_mask(width: u32) -> u64 {
    if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

impl State {
    /// Whether every byte of `[base, base+len)` is known to have been
    /// written before this point.  This is initialization history, not
    /// value forwarding: expired prefixes and byte writes count even when
    /// a newer opaque write makes their contents stale.  Copy/map prefixes
    /// are legitimate initialization evidence in this fragment because
    /// they are write-backed: initial output/scratch memory is universally
    /// quantified, the proof system has no trivial nonzero-prefix equality
    /// rule, and write containment is exactly what keeps the summarized
    /// footprint honest.  Coverage is deliberately exact and conservative -
    /// an undecided comparison is simply not proof of initialization.
    fn range_proven_written(
        &self,
        arena: &crate::arena::Arena,
        base: TermId,
        len: TermId,
        hypotheses: &[ANatCmp],
    ) -> Result<bool, String> {
        let covers = |fbase: TermId, flen: TermId| -> Result<bool, String> {
            let low = ANatCmp::Le(fbase, base).decide_under(arena, hypotheses)?;
            let end = arena.nat_add(base, len);
            let fend = arena.nat_add(fbase, flen);
            let high = ANatCmp::Le(end, fend).decide_under(arena, hypotheses)?;
            Ok(low == Decision::True && high == Decision::True)
        };
        for prefix in self.prefixes.iter().chain(&self.expired_prefixes) {
            if covers(prefix.dst, prefix.len)? {
                return Ok(true);
            }
        }
        for prefix in self.map_prefixes.iter().chain(&self.expired_map_prefixes) {
            if covers(prefix.dst, prefix.len)? {
                return Ok(true);
            }
        }
        // Byte writes are individual initialization facts.  Multi-byte
        // coverage by a set of adjacent byte writes is intentionally not
        // reconstructed here; prefix facts carry the composed shapes.
        let one = arena.nat_lit(1);
        if ANatCmp::Eq(len, one).decide_under(arena, hypotheses)? == Decision::True {
            for write in self.writes.iter().chain(&self.expired_writes) {
                if ANatCmp::Eq(write.address, base).decide_under(arena, hypotheses)?
                    == Decision::True
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// The entry state: every register is a fresh logical variable with no
    /// natural interpretation, flags unwritten, memory untouched.  The
    /// contract's preconditions constrain them — unconstrained registers
    /// are genuinely unknown, which is exact.
    pub fn entry(arena: &crate::arena::Arena, memory: &'static str) -> Self {
        static NAMES: [&str; 16] = [
            "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11",
            "r12", "r13", "r14", "r15",
        ];
        let regs: Vec<TermId> = NAMES
            .iter()
            .map(|name| arena.var(&format!("entry_{name}"), Sort::Bv64))
            .collect();
        Self {
            regs: regs.try_into().expect("16 registers"),
            nats: [const { None }; 16],
            zf: None,
            sf: None,
            cf_clear: None,
            cf_comparison: None,
            writes: Vec::new(),
            prefixes: Vec::new(),
            map_prefixes: Vec::new(),
            expired_writes: Vec::new(),
            expired_prefixes: Vec::new(),
            expired_map_prefixes: Vec::new(),
            strict_provenance: false,
            accesses: Vec::new(),
            arith: Vec::new(),
            shadows: Vec::new(),
            crossing_footprints: Vec::new(),
            calls: std::collections::BTreeMap::new(),
            memory,
            separation: Vec::new(),
        }
    }

    /// Write a 32-bit result into a register: the upper half is zeroed,
    /// exactly per the ISA.
    fn write32(&mut self, arena: &crate::arena::Arena, reg: u8, value32: TermId) {
        let zexted = zext64_32a(arena, value32);
        self.regs[reg as usize] = crate::arena_simplify::simplify_arena(arena, zexted);
        self.nats[reg as usize] = None;
    }

    fn write64(&mut self, arena: &crate::arena::Arena, reg: u8, value: TermId) {
        self.regs[reg as usize] = crate::arena_simplify::simplify_arena(arena, value);
    }

    /// Natural operands of a 32-bit unsigned comparison.  The register
    /// natural interpretation is for the full 64-bit register, while cmp/
    /// sub at width 32 observes only the low half; the correspondence is
    /// exact only when both values are proven to fit the low half under
    /// the path hypotheses.  An undecided fit is absence of provenance,
    /// never an assumption either way.
    fn comparison_nats32(
        &self,
        arena: &crate::arena::Arena,
        left: u8,
        right: u8,
        hypotheses: &[ANatCmp],
    ) -> Result<Option<(TermId, TermId)>, String> {
        let (Some(left_nat), Some(right_nat)) = (
            self.nats[left as usize].clone(),
            self.nats[right as usize].clone(),
        ) else {
            return Ok(None);
        };
        let width_max = arena.nat_lit(0xffff_ffff);
        for nat in [&left_nat, &right_nat] {
            if ANatCmp::Le(nat.clone(), width_max).decide_under(arena, hypotheses)?
                != Decision::True
            {
                return Ok(None);
            }
        }
        Ok(Some((left_nat, right_nat)))
    }

    /// Execute one instruction exactly.  `at` is the byte offset, used in
    /// diagnostics and obligations.  Branch instructions and ret are not
    /// executed here — the driver resolves them against the CFG; executing
    /// them here would be a category error.
    pub fn step(
        &mut self,
        arena: &crate::arena::Arena,
        insn: &Insn,
        at: usize,
        hypotheses: &[ANatCmp],
    ) -> Result<(), String> {
        match insn {
            Insn::Xor32 { dst, src } => {
                let value = crate::arena_simplify::simplify_arena(
                    arena,
                    arena.bv_xor(
                        low32a(arena, self.regs[*dst as usize]),
                        low32a(arena, self.regs[*src as usize]),
                    ),
                );
                self.write32(arena, *dst, value.clone());
                self.sf = Some(value.clone());
                self.cf_clear = Some(arena.bv_lit(Sort::Bv32, 1));
                self.cf_comparison = None;
                self.zf = Some(ZfSource {
                    bv: value.clone(),
                    nat: if matches!(arena.node_cloned(value), Node::BvLit(_, 0)) {
                        Some(arena.nat_lit(0))
                    } else {
                        None
                    },
                });
                // xor r,r is the zero idiom with an exact natural reading.
                if dst == src {
                    self.nats[*dst as usize] = Some(arena.nat_lit(0));
                }
            }
            Insn::Test64 { a, b } => {
                let value = crate::arena_simplify::simplify_arena(
                    arena,
                    arena.bv_and(self.regs[*a as usize], self.regs[*b as usize]),
                );
                let nat = if a == b {
                    self.nats[*a as usize].clone()
                } else {
                    None
                };
                self.sf = Some(value.clone());
                self.cf_clear = Some(arena.bv_lit(Sort::Bv64, 1));
                self.cf_comparison = None;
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
                    crate::arena_simplify::simplify_arena(
                        arena,
                        low32a(arena, self.regs[*a as usize]),
                    )
                } else {
                    crate::arena_simplify::simplify_arena(
                        arena,
                        arena.bv_and(
                            low32a(arena, self.regs[*a as usize]),
                            low32a(arena, self.regs[*b as usize]),
                        ),
                    )
                };
                self.sf = Some(value.clone());
                self.cf_clear = Some(arena.bv_lit(Sort::Bv32, 1));
                self.cf_comparison = None;
                self.zf = Some(ZfSource {
                    bv: value,
                    nat: None,
                });
            }
            Insn::Cmp32 { left, right } => {
                let leftv = low32a(arena, self.regs[*left as usize]);
                let rightv = low32a(arena, self.regs[*right as usize]);
                let value = crate::arena_simplify::simplify_arena(
                    arena,
                    arena.bv_sub(leftv.clone(), rightv.clone()),
                );
                self.cf_clear = Some(arena.bv_ule(rightv, leftv));
                self.cf_comparison = self.comparison_nats32(arena, *left, *right, hypotheses)?;
                self.sf = Some(value.clone());
                self.zf = Some(ZfSource {
                    bv: value,
                    nat: None,
                });
            }
            Insn::Sub32 { dst, src } => {
                let left = low32a(arena, self.regs[*dst as usize]);
                let right = low32a(arena, self.regs[*src as usize]);
                let value = crate::arena_simplify::simplify_arena(
                    arena,
                    arena.bv_sub(left.clone(), right.clone()),
                );
                self.cf_clear = Some(arena.bv_ule(right, left));
                self.cf_comparison = self.comparison_nats32(arena, *dst, *src, hypotheses)?;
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
                            ANatCmp::Le(left_nat.clone(), arena.nat_lit(0xffff_ffff)),
                            ANatCmp::Le(right_nat.clone(), arena.nat_lit(0xffff_ffff)),
                            ANatCmp::Le(right_nat.clone(), left_nat.clone()),
                        ];
                        let mut exact = true;
                        for condition in guards {
                            if condition.decide_under(arena, hypotheses)? != Decision::True {
                                exact = false;
                                break;
                            }
                        }
                        if exact {
                            Some(arena.nat_sub(left_nat, right_nat))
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
                self.write32(arena, *dst, value);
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
                        let width = arena
                            .sort(source)
                            .bv_width()
                            .ok_or("sign-flag source is not a bitvector")?;
                        arena.bv_shr(source, width - 1)
                    }
                };
                // IA-32e mode with a 32-bit operand zeroes the upper half
                // of the destination even when the condition is false —
                // the SDM operation is `ELSE DEST[63:32] := 0`, so the
                // select happens on the low halves and the 32-bit write
                // discipline zero-extends either arm exactly.
                let selected = arena.bv_select(
                    condition_term,
                    low32a(arena, self.regs[*src as usize]),
                    low32a(arena, self.regs[*dst as usize]),
                );
                self.write32(arena, *dst, selected);
            }
            Insn::MovzxLoad8 { dst32, base, disp } => {
                let base_address = self.nats[*base as usize].clone().unwrap_or_else(|| {
                    crate::arena_simplify::simplify_arena(
                        arena,
                        arena.bv_to_nat(self.regs[*base as usize]),
                    )
                });
                let address = if *disp == 0 {
                    base_address
                } else if *disp > 0 {
                    arena.nat_add(base_address, arena.nat_lit(*disp as u64))
                } else {
                    arena.nat_sub(base_address, arena.nat_lit((-*disp) as u64))
                };
                let (byte, proven_written) =
                    self.read_byte_provenance(arena, address, hypotheses)?;
                self.accesses.push(AccessObligation {
                    memory: self.memory,
                    address: address.clone(),
                    length: arena.nat_lit(1),
                    write: false,
                    proven_written,
                    hypotheses: hypotheses.to_vec(),
                    at,
                });
                let widened = crate::arena_simplify::simplify_arena(
                    arena,
                    arena.zext(Sort::Bv32, byte.clone()),
                );
                self.write32(arena, *dst32, widened);
                // A zero-extended byte is its own exact natural value.
                self.nats[*dst32 as usize] = Some(arena.bv_to_nat(byte));
                // movzx does not write flags.
            }
            Insn::Add32 { dst, src } => {
                let prior_dst = self.nats[*dst as usize].clone();
                let prior_src = self.nats[*src as usize].clone();
                let value = crate::arena_simplify::simplify_arena(
                    arena,
                    arena.bv_add(
                        low32a(arena, self.regs[*dst as usize]),
                        low32a(arena, self.regs[*src as usize]),
                    ),
                );
                self.write32(arena, *dst, value.clone());
                let nat = match (prior_dst, prior_src) {
                    (Some(left_nat), Some(right_nat)) => {
                        let sum = arena.nat_add(left_nat, right_nat);
                        if ANatCmp::Le(sum.clone(), arena.nat_lit(0xffff_ffff))
                            .decide_under(arena, hypotheses)?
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
                self.cf_comparison = None;
                self.zf = Some(ZfSource {
                    bv: arena.zext(Sort::Bv64, value),
                    nat: None,
                });
            }
            Insn::Inc64 { reg } | Insn::Dec64 { reg } => {
                let increment = matches!(insn, Insn::Inc64 { .. });
                let one = bv64_lit_a(arena, 1);
                let value = crate::arena_simplify::simplify_arena(
                    arena,
                    if increment {
                        arena.bv_add(self.regs[*reg as usize], one)
                    } else {
                        arena.bv_sub(self.regs[*reg as usize], one)
                    },
                );
                self.write64(arena, *reg, value.clone());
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
                        ANatCmp::Le(
                            arena.nat_add(nat.clone(), arena.nat_lit(1)),
                            arena.nat_lit(u64::MAX),
                        )
                    } else {
                        ANatCmp::Le(arena.nat_lit(1), nat.clone())
                    };
                    self.arith.push(ArithObligation {
                        condition,
                        hypotheses: hypotheses.to_vec(),
                        at,
                    });
                    self.nats[*reg as usize] = Some(if increment {
                        arena.nat_add(nat, arena.nat_lit(1))
                    } else {
                        arena.nat_sub(nat, arena.nat_lit(1))
                    });
                }
                self.sf = Some(value.clone());
                self.zf = Some(ZfSource {
                    bv: value,
                    nat: self.nats[*reg as usize].clone(),
                });
            }
            Insn::And32Imm { reg, imm } => {
                let value = crate::arena_simplify::simplify_arena(
                    arena,
                    arena.bv_and(
                        low32a(arena, self.regs[*reg as usize]),
                        arena.bv_lit(Sort::Bv32, u64::from(*imm)),
                    ),
                );
                self.write32(arena, *reg, value.clone());
                self.nats[*reg as usize] = None;
                self.sf = Some(value.clone());
                self.cf_clear = Some(arena.bv_lit(Sort::Bv32, 1));
                self.cf_comparison = None;
                self.zf = Some(ZfSource {
                    bv: arena.zext(Sort::Bv64, value),
                    nat: None,
                });
            }
            Insn::Mov32 { dst, src } => {
                let prior_src = self.nats[*src as usize].clone();
                let value = low32a(arena, self.regs[*src as usize]);
                self.write32(arena, *dst, value);
                // A 32-bit move truncates before zero-extending.  Carrying
                // the exact natural correspondence is sound only when the
                // source value already fits the low word; record that range
                // fact as an obligation instead of assuming it.
                if let Some(nat) = prior_src {
                    self.nats[*dst as usize] =
                        if ANatCmp::Le(nat.clone(), arena.nat_lit(0xffff_ffff))
                            .decide_under(arena, hypotheses)?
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
                self.write32(arena, *reg, arena.bv_lit(Sort::Bv32, u64::from(*imm)));
                // The value IS the immediate: an exact literal natural,
                // unconditionally below 2^32.
                self.nats[*reg as usize] = Some(arena.nat_lit(u64::from(*imm)));
                // mov writes no flags.
            }
            Insn::Neg32 { reg } => {
                let value = crate::arena_simplify::simplify_arena(
                    arena,
                    arena.bv_sub(
                        arena.bv_lit(Sort::Bv32, 0),
                        low32a(arena, self.regs[*reg as usize]),
                    ),
                );
                self.write32(arena, *reg, value.clone());
                self.nats[*reg as usize] = None;
                self.sf = Some(value.clone());
                self.cf_clear = None;
                self.cf_comparison = None;
                self.zf = Some(ZfSource {
                    bv: arena.zext(Sort::Bv64, value),
                    nat: None,
                });
            }
            Insn::Not32 { reg } => {
                let value = crate::arena_simplify::simplify_arena(
                    arena,
                    arena.bv_xor(
                        low32a(arena, self.regs[*reg as usize]),
                        arena.bv_lit(Sort::Bv32, 0xffff_ffff),
                    ),
                );
                self.write32(arena, *reg, value);
                self.nats[*reg as usize] = None;
                // not writes no flags.
            }
            Insn::Shr32 { reg, imm } => {
                let prior = self.nats[*reg as usize].clone();
                let value = crate::arena_simplify::simplify_arena(
                    arena,
                    arena.bv_shr(low32a(arena, self.regs[*reg as usize]), u32::from(*imm)),
                );
                self.write32(arena, *reg, value.clone());
                let nat = if let Some(nat) = prior {
                    if ANatCmp::Le(nat.clone(), arena.nat_lit(0xffff_ffff))
                        .decide_under(arena, hypotheses)?
                        == Decision::True
                    {
                        Some(arena.nat_div(1u64 << u32::from(*imm), nat))
                    } else {
                        None
                    }
                } else {
                    None
                };
                self.nats[*reg as usize] = nat.clone();
                self.sf = Some(value.clone());
                self.cf_clear = None;
                self.cf_comparison = None;
                self.zf = Some(ZfSource {
                    bv: arena.zext(Sort::Bv64, value),
                    nat,
                });
            }
            Insn::Shr64 { reg, imm } => {
                let value = crate::arena_simplify::simplify_arena(
                    arena,
                    arena.bv_shr(self.regs[*reg as usize], u32::from(*imm)),
                );
                self.write64(arena, *reg, value.clone());
                // The full-width shift carries an UNCONDITIONAL natural
                // correspondence: the tracked nat is the exact value of the
                // 64-bit register, always below 2^64 by typing, so floor
                // division by 2^imm is exact with no range obligation -
                // unlike the 32-bit shift, which truncates first and would
                // need the value to fit.
                if let Some(nat) = self.nats[*reg as usize].clone() {
                    self.nats[*reg as usize] = Some(arena.nat_div(1u64 << u32::from(*imm), nat));
                }
                self.sf = Some(value.clone());
                self.cf_clear = None;
                self.cf_comparison = None;
                self.zf = Some(ZfSource {
                    bv: value,
                    nat: self.nats[*reg as usize].clone(),
                });
            }
            Insn::Store8 { base, disp, src8 } => {
                let base_nat = self.nats[*base as usize].clone().unwrap_or_else(|| {
                    crate::arena_simplify::simplify_arena(
                        arena,
                        arena.bv_to_nat(self.regs[*base as usize]),
                    )
                });
                let address = if *disp == 0 {
                    base_nat
                } else if *disp > 0 {
                    arena.nat_add(base_nat, arena.nat_lit(*disp as u64))
                } else {
                    arena.nat_sub(base_nat, arena.nat_lit((-*disp) as u64))
                };
                self.accesses.push(AccessObligation {
                    memory: self.memory,
                    address: address.clone(),
                    length: arena.nat_lit(1),
                    write: true,
                    proven_written: false,
                    hypotheses: hypotheses.to_vec(),
                    at,
                });
                let value = arena.trunc(Sort::Bv8, self.regs[*src8 as usize]);
                let separation = self.separation.clone();
                let expired_copies = invalidate_prefixes_overlapping_pub(
                    arena,
                    &mut self.prefixes,
                    address,
                    arena.nat_lit(1),
                    hypotheses,
                    &separation,
                );
                self.expired_prefixes.extend(expired_copies);
                let expired_maps = invalidate_map_prefixes_overlapping_pub(
                    arena,
                    &mut self.map_prefixes,
                    address,
                    arena.nat_lit(1),
                    hypotheses,
                    &separation,
                );
                self.expired_map_prefixes.extend(expired_maps);
                let region = self.extent_index(arena, address, hypotheses)?;
                self.writes.push(Write {
                    address,
                    value,
                    region,
                });
                // Stores do not write flags.
            }
            Insn::Mov64Imm32 { reg, imm } => {
                let extended = *imm as i64 as u64;
                self.write64(arena, *reg, bv64_lit_a(arena, extended));
                if *imm >= 0 {
                    self.nats[*reg as usize] = Some(arena.nat_lit(*imm as u64));
                } else {
                    self.nats[*reg as usize] = None;
                }
                // mov imm does not write flags.
            }
            Insn::Mov64 { dst, src } => {
                let value = self.regs[*src as usize];
                self.write64(arena, *dst, value);
                // The exact natural correspondence carries over unchanged.
                self.nats[*dst as usize] = self.nats[*src as usize].clone();
                // mov writes no flags.
            }
            Insn::Add64 { dst, src } => {
                let prior = self.nats[*dst as usize].clone();
                let addend = self.nats[*src as usize].clone();
                let value = crate::arena_simplify::simplify_arena(
                    arena,
                    arena.bv_add(self.regs[*dst as usize], self.regs[*src as usize]),
                );
                self.write64(arena, *dst, value.clone());
                // Exact natural correspondence when both operands have
                // one — conditional on the recorded no-wrap obligation,
                // exactly as with inc/dec.
                self.nats[*dst as usize] = match (prior, addend) {
                    (Some(a), Some(b)) => {
                        self.arith.push(ArithObligation {
                            condition: ANatCmp::Le(
                                arena.nat_add(a.clone(), b.clone()),
                                arena.nat_lit(u64::MAX),
                            ),
                            hypotheses: hypotheses.to_vec(),
                            at,
                        });
                        Some(arena.nat_add(a, b))
                    }
                    _ => None,
                };
                self.sf = Some(value.clone());
                self.cf_clear = None;
                self.cf_comparison = None;
                self.zf = Some(ZfSource {
                    bv: value,
                    nat: self.nats[*dst as usize].clone(),
                });
            }
            Insn::Sub64 { dst, src } => {
                let prior = self.nats[*dst as usize].clone();
                let subtrahend = self.nats[*src as usize].clone();
                let left = self.regs[*dst as usize];
                let right = self.regs[*src as usize];
                let value = crate::arena_simplify::simplify_arena(
                    arena,
                    arena.bv_sub(left.clone(), right.clone()),
                );
                self.write64(arena, *dst, value.clone());
                // At full width the exact natural reading needs only the
                // no-underflow obligation; unlike a 32-bit write there is no
                // additional truncation fit condition.
                self.nats[*dst as usize] = match (prior, subtrahend) {
                    (Some(a), Some(b)) => {
                        self.arith.push(ArithObligation {
                            condition: ANatCmp::Le(b.clone(), a.clone()),
                            hypotheses: hypotheses.to_vec(),
                            at,
                        });
                        Some(arena.nat_sub(a, b))
                    }
                    _ => None,
                };
                self.sf = Some(value.clone());
                self.cf_clear = Some(arena.bv_ule(right, left));
                self.cf_comparison = match (prior, subtrahend) {
                    (Some(left_nat), Some(right_nat)) => Some((left_nat, right_nat)),
                    _ => None,
                };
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
                let nat_of = |reg: u8| -> TermId {
                    self.nats[reg as usize].clone().unwrap_or_else(|| {
                        crate::arena_simplify::simplify_arena(
                            arena,
                            arena.bv_to_nat(self.regs[reg as usize]),
                        )
                    })
                };
                // Contract variables form one simultaneous substitution.
                // Besides being capture-prone, repeated names have no
                // functional meaning; reject them before instantiation.
                let mut seen_params = std::collections::HashSet::new();
                for (_, name) in &contract.param_vars {
                    if !seen_params.insert(*name) {
                        return Err(format!(
                            "callee contract parameter variable {name} is bound more than once"
                        ));
                    }
                }
                let param_substs: Vec<(crate::arena::SymbolId, Sort, TermId)> = contract
                    .param_vars
                    .iter()
                    .map(|(reg, name)| (arena.intern_symbol(name), Sort::Nat, nat_of(*reg)))
                    .collect();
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
                    let address = nat_of(*base_reg);
                    let length = nat_of(*len_reg);
                    let proven_written =
                        self.range_proven_written(arena, address, length, hypotheses)?;
                    self.accesses.push(AccessObligation {
                        memory: self.memory,
                        address,
                        length,
                        write: false,
                        proven_written,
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
                // Memory at the call instant and memory after the call are
                // different states.  Copy/result contracts describe the
                // former; write-log invalidation describes the latter.
                // Snapshot every provenance input before invalidating:
                // dropping a post-call-stale write must not erase the fact
                // that the callee could have read that write on entry.
                let pre_call_writes = self.writes.clone();
                let pre_call_shadows = self.shadows.clone();
                let pre_call_prefixes = self.prefixes.clone();
                let pre_call_map_prefixes = self.map_prefixes.clone();
                let pre_call_expired_writes = self.expired_writes.clone();
                let pre_call_expired_prefixes = self.expired_prefixes.clone();
                let pre_call_expired_map_prefixes = self.expired_map_prefixes.clone();
                // 2. Invalidate write-log entries that may overlap the
                //    callee footprint — forwarding them after the call
                //    would be stale.  Only provably-disjoint writes keep
                //    their exact forwarding.
                let extents: Vec<(TermId, TermId)> = contract
                    .writes
                    .iter()
                    .map(|(base_reg, len_reg)| (nat_of(*base_reg), nat_of(*len_reg)))
                    .collect();
                invalidate_writes_overlapping_extents_pub(
                    arena,
                    &mut self.writes,
                    &mut self.expired_writes,
                    &self.separation,
                    &extents,
                    hypotheses,
                )?;
                // 3. Shadows make the footprint opaque: reads resolving
                //    neither in the write log nor in a prefix are
                //    unsupported rather than unsound.
                for (base, len) in &extents {
                    let separation = self.separation.clone();
                    let expired_copies = invalidate_prefixes_overlapping_pub(
                        arena,
                        &mut self.prefixes,
                        *base,
                        *len,
                        hypotheses,
                        &separation,
                    );
                    self.expired_prefixes.extend(expired_copies);
                    let expired_maps = invalidate_map_prefixes_overlapping_pub(
                        arena,
                        &mut self.map_prefixes,
                        *base,
                        *len,
                        hypotheses,
                        &separation,
                    );
                    self.expired_map_prefixes.extend(expired_maps);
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
                            crate::arena_simplify::simplify_arena(arena, arena.nat_add(dst, len));
                        let src_end =
                            crate::arena_simplify::simplify_arena(arena, arena.nat_add(src, len));
                        let dst_below =
                            ANatCmp::Le(dst_end, src).decide_under(arena, hypotheses)?;
                        let src_below =
                            ANatCmp::Le(src_end, dst).decide_under(arena, hypotheses)?;
                        if dst_below != Decision::True && src_below != Decision::True {
                            return Err(
                                "copy arguments are not provably disjoint - the callee's                                  disjointness precondition does not transfer to overlapping                                  actuals; arena layouts make this decidable"
                                    .into(),
                            );
                        }
                    }
                    let mut anchored = None;
                    for prefix in &pre_call_prefixes {
                        let same_base =
                            ANatCmp::Eq(src, prefix.dst).decide_under(arena, hypotheses)?;
                        let same_len =
                            ANatCmp::Eq(len, prefix.len).decide_under(arena, hypotheses)?;
                        if same_base == Decision::True && same_len == Decision::True {
                            anchored = Some(PrefixCopy {
                                dst,
                                src: prefix.src,
                                len,
                            });
                            break;
                        }
                    }
                    if anchored.is_none() && self.strict_provenance {
                        // The source must be provably pristine: disjoint
                        // from every byte store, every opaque call shadow
                        // and every prefix-described write since entry.
                        let src_end =
                            crate::arena_simplify::simplify_arena(arena, arena.nat_add(src, len));
                        let overlaps = |base: TermId, extent: TermId| -> Result<bool, String> {
                            let end = crate::arena_simplify::simplify_arena(
                                arena,
                                arena.nat_add(base, extent),
                            );
                            let below =
                                ANatCmp::Le(src_end, base).decide_under(arena, hypotheses)?;
                            let above = ANatCmp::Le(end, src).decide_under(arena, hypotheses)?;
                            Ok(below != Decision::True && above != Decision::True)
                        };
                        for write in pre_call_writes.iter().chain(&pre_call_expired_writes) {
                            if overlaps(write.address, arena.nat_lit(1))? {
                                return Err(
                                    "copy source may overlap a byte the caller wrote -                                      provenance cannot resolve it"
                                        .into(),
                                );
                            }
                        }
                        for (base, extent) in &pre_call_shadows {
                            if overlaps(*base, *extent)? {
                                return Err(
                                    "copy source may overlap memory a call wrote opaquely -                                      provenance cannot resolve it"
                                        .into(),
                                );
                            }
                        }
                        for prefix in pre_call_prefixes.iter().chain(&pre_call_expired_prefixes) {
                            if overlaps(prefix.dst, prefix.len)? {
                                return Err(
                                    "copy source overlaps a callee-written region the                                      composition does not cover exactly - provenance cannot                                      resolve it"
                                        .into(),
                                );
                            }
                        }
                        for prefix in pre_call_map_prefixes
                            .iter()
                            .chain(&pre_call_expired_map_prefixes)
                        {
                            if overlaps(prefix.dst, prefix.len)? {
                                return Err(
                                    "copy source overlaps a map-written region the                                      composition does not cover exactly - provenance cannot                                      resolve it"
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
                    let instantiated_length =
                        arena.substitute_many(domain.length, &param_substs)?;
                    let instantiated = LengthDomain {
                        min_len: domain.min_len,
                        max_len: domain.max_len,
                        len_step: domain.len_step,
                        length: instantiated_length,
                    };
                    for obligation in instantiated.hypotheses(arena) {
                        if !matches!(
                            obligation.decide_under(arena, hypotheses),
                            Ok(Decision::True)
                        ) {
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
                //    - a positional memory-scan fold whose range is exactly
                //    a copy prefix's destination range reads bytes that are
                //    initial-memory copies; relocation rewrites the fold to
                //    the source range, an exact equality of the fold calculus;
                //    - every remaining memory range the template reads must
                //    be provably untouched by byte stores, opaque call
                //    shadows and prefix-described writes - anything less is
                //    unsupported rather than an approximated read.
                let result_reg = if let Some((reg, template)) = &contract.result {
                    let substituted = arena.substitute_many(*template, &param_substs)?;
                    // Ranges the positional relocation rule actually rewrites
                    // are covered; the rest must be provably pristine.
                    let mut covered_ranges = Vec::new();
                    relocatable_memory_ranges(
                        arena,
                        arena.intern_symbol(self.memory),
                        substituted,
                        &pre_call_prefixes,
                        hypotheses,
                        &mut covered_ranges,
                    )?;
                    let pristine_required: Vec<(TermId, TermId)> =
                        memory_ranges_of(arena, substituted)
                            .into_iter()
                            .filter(|(low, high)| {
                                !covered_ranges
                                    .iter()
                                    .any(|(clow, chigh)| clow == low && chigh == high)
                            })
                            .collect();
                    for (low, high) in &pristine_required {
                        let threatens = |base: TermId,
                                         extent: TermId,
                                         what: &str|
                         -> Result<(), String> {
                            let end = crate::arena_simplify::simplify_arena(
                                arena,
                                arena.nat_add(base, extent),
                            );
                            let below = ANatCmp::Le(*high, base).decide_under(arena, hypotheses)?;
                            let above = ANatCmp::Le(end, *low).decide_under(arena, hypotheses)?;
                            if below != Decision::True && above != Decision::True {
                                return Err(format!(
                                    "memory the callee result reads at {low} may overlap {what} - \
                                     result instantiation over the initial memory is unsound here"
                                ));
                            }
                            Ok(())
                        };
                        for write in pre_call_writes.iter().chain(&pre_call_expired_writes) {
                            threatens(write.address, arena.nat_lit(1), "a byte the caller wrote")?;
                        }
                        for (base, extent) in &pre_call_shadows {
                            threatens(*base, *extent, "memory a call wrote opaquely")?;
                        }
                        for prefix in pre_call_prefixes.iter().chain(&pre_call_expired_prefixes) {
                            threatens(
                                prefix.dst,
                                prefix.len,
                                "a callee-written region outside the exact composition",
                            )?;
                        }
                        for prefix in pre_call_map_prefixes
                            .iter()
                            .chain(&pre_call_expired_map_prefixes)
                        {
                            threatens(
                                prefix.dst,
                                prefix.len,
                                "a map-written region the result relocation does not cover",
                            )?;
                        }
                    }
                    let relocated = relocate_folds(
                        arena,
                        arena.intern_symbol(self.memory),
                        substituted,
                        &pre_call_prefixes,
                        hypotheses,
                    )?;
                    let instantiated = crate::arena_simplify::simplify_arena(arena, relocated);
                    // A width-32 architectural register result zero-extends
                    // into the 64-bit register file exactly like the hardware.
                    self.regs[*reg as usize] = zext64_32a(arena, instantiated);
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
                    // The post-call value is an internal existential.  The
                    // historical havoc_r<reg>_<at> spelling was predictable
                    // input-controlled namespace: a certificate carrying
                    // that symbol could identify an arbitrary pre-existing
                    // variable with the unknown the call produces.  Choose
                    // a collision-free internal symbol instead (normally
                    // havoc_r<reg>_<at>_<serial> for readability).
                    let sym = arena.fresh_symbol(&format!("havoc_r{reg}_{at}_"));
                    self.regs[*reg as usize] = arena.var_by_symbol(sym, Sort::Bv64);
                    self.nats[*reg as usize] = None;
                }
                self.zf = None;
                self.sf = None;
                self.cf_clear = None;
                self.cf_comparison = None;
            }
            Insn::Jz { .. }
            | Insn::Jnz { .. }
            | Insn::Jb { .. }
            | Insn::Jae { .. }
            | Insn::Jmp { .. }
            | Insn::Ret => {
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
    #[cfg(test)]
    fn read_byte(
        &self,
        arena: &crate::arena::Arena,
        address: TermId,
        hypotheses: &[ANatCmp],
    ) -> Result<TermId, String> {
        Ok(self.read_byte_provenance(arena, address, hypotheses)?.0)
    }

    /// Load resolution together with initialization provenance.  The
    /// boolean is true exactly when the returned byte is justified by the
    /// current execution's own writes or by an inductive write summary -
    /// never for a fallthrough read of initial memory.
    /// Which separation extent a byte address is provably inside, if any.
    /// Membership is the length-one containment test under the hypotheses
    /// in scope; undecided is None, never a guess.
    fn extent_index(
        &self,
        arena: &crate::arena::Arena,
        address: TermId,
        hypotheses: &[ANatCmp],
    ) -> Result<Option<usize>, String> {
        for (idx, (base, len)) in self.separation.iter().enumerate() {
            let lower = ANatCmp::Le(*base, address).decide_under(arena, hypotheses)?;
            if lower != Decision::True {
                continue;
            }
            let end = arena.nat_add(*base, *len);
            if ANatCmp::Lt(address, end).decide_under(arena, hypotheses)? == Decision::True {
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
        arena: &crate::arena::Arena,
        address: TermId,
        hypotheses: &[ANatCmp],
    ) -> Result<ByteResolution, String> {
        // The read's own region is decided once per load, not once per
        // write in the scan.  A write provably inside a DIFFERENT contract
        // region cannot alias at all - distinct regions are disjoint
        // allocations (the ambient domain condition copy provenance
        // already relies on) - so those writes skip with no arithmetic.
        let read_region = self.extent_index(arena, address, hypotheses)?;
        for write in self.writes.iter().rev() {
            if let (Some(read), Some(written)) = (read_region, write.region) {
                if read != written {
                    continue;
                }
            }
            let equality = ANatCmp::Eq(write.address, address).decide_under(arena, hypotheses)?;
            match equality {
                // Newest-first: the first exact match is the newest write
                // to this address - exact forwarding.
                Decision::True => return Ok(ByteResolution::Written(write.value)),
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
                self.range_extent_index(arena, prefix.dst, prefix.len, hypotheses)?;
            if let (Some(read), Some(pfx)) = (read_region, prefix_region) {
                if read != pfx {
                    continue;
                }
            }
            let inside_low = ANatCmp::Le(prefix.dst, address).decide_under(arena, hypotheses)?;
            let end = arena.nat_add(prefix.dst.clone(), prefix.len.clone());
            let inside_high = ANatCmp::Lt(address, end).decide_under(arena, hypotheses)?;
            match (inside_low, inside_high) {
                (Decision::True, Decision::True) => {
                    let back = arena.nat_sub(address.clone(), prefix.dst.clone());
                    let shifted = arena.nat_add(prefix.src.clone(), back);
                    return Ok(ByteResolution::Written(arena.load8(self.memory, shifted)));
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
                self.range_extent_index(arena, prefix.dst, prefix.len, hypotheses)?;
            if let (Some(read), Some(pfx)) = (read_region, prefix_region) {
                if read != pfx {
                    continue;
                }
            }
            let inside_low = ANatCmp::Le(prefix.dst, address).decide_under(arena, hypotheses)?;
            let end = arena.nat_add(prefix.dst.clone(), prefix.len.clone());
            let inside_high = ANatCmp::Lt(address, end).decide_under(arena, hypotheses)?;
            match (inside_low, inside_high) {
                (Decision::True, Decision::True) => {
                    let raw_position = arena.nat_sub(address, prefix.dst);
                    // Canonicalize before capture-avoiding substitution:
                    // the raw address arithmetic often is
                    // `(dst + (i-bpp)) - dst`.  Substituting that noise
                    // through every quotient and load index of a lane fold
                    // makes structural congruence needlessly fail; the
                    // guarded linear normalization computes the same
                    // position once, at the boundary.
                    let position = normalize_nat_under_arena(arena, raw_position, hypotheses);
                    let var_sym = arena.intern_symbol(prefix.var);
                    return Ok(ByteResolution::Written(arena.substitute(
                        prefix.expr,
                        var_sym,
                        crate::logic::Sort::Nat,
                        position,
                    )));
                }
                (Decision::False, _) | (_, Decision::False) => {}
                _ => undecided_membership = true,
            }
        }
        // Shadowed extents are opaque: a read provably inside one (and not
        // resolved above) is genuinely unknown.
        for (base, len) in &self.shadows {
            // Allocation separation first, exactly as with the prefixes:
            // a shadow provably inside a different contract region than
            // the read cannot cover it - distinct regions are disjoint
            // allocations, and arithmetic alone cannot relate addresses
            // rooted in different logical bases (a nested loop's output
            // footprint against a read of the pristine input is exactly
            // that shape).
            let shadow_region = self.range_extent_index(arena, *base, *len, hypotheses)?;
            if let (Some(read), Some(shd)) = (read_region, shadow_region) {
                if read != shd {
                    continue;
                }
            }
            let inside_low = ANatCmp::Le(*base, address).decide_under(arena, hypotheses)?;
            let end = arena.nat_add(*base, *len);
            let inside_high = ANatCmp::Lt(address, end).decide_under(arena, hypotheses)?;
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
        arena: &crate::arena::Arena,
        base: TermId,
        len: TermId,
        hypotheses: &[ANatCmp],
    ) -> Result<Option<usize>, String> {
        for (idx, (rbase, rlen)) in self.separation.iter().enumerate() {
            let low = ANatCmp::Le(rbase.clone(), base.clone()).decide_under(arena, hypotheses)?;
            if low != Decision::True {
                continue;
            }
            let range_end = arena.nat_add(base, len);
            let extent_end = arena.nat_add(*rbase, *rlen);
            let high = ANatCmp::Le(range_end, extent_end).decide_under(arena, hypotheses)?;
            if high == Decision::True {
                return Ok(Some(idx));
            }
        }
        Ok(None)
    }

    fn read_byte_provenance(
        &self,
        arena: &crate::arena::Arena,
        address: TermId,
        hypotheses: &[ANatCmp],
    ) -> Result<(TermId, bool), String> {
        match self.resolve_byte(arena, address, hypotheses)? {
            ByteResolution::Written(value) => Ok((value, true)),
            ByteResolution::Initial => Ok((arena.load8(self.memory, address), false)),
            ByteResolution::Shadowed => Err(format!(
                "load reads memory written opaquely by a call - unsupported"
            )),
            ByteResolution::Unresolvable => Err(format!(
                "load has undecidable aliasing or membership - unsupported"
            )),
        }
    }

    /// Decide whether ZF is set, using the natural interpretation when one
    /// exists.  Three-valued: `Unknown` means the driver cannot resolve the
    /// branch and must treat the shape as unsupported (never guessing).
    pub fn decide_zf(
        &self,
        arena: &crate::arena::Arena,
        hypotheses: &[ANatCmp],
    ) -> Result<Decision, String> {
        let Some(zf) = &self.zf else {
            return Ok(Decision::Unknown);
        };
        if let Node::BvLit(sort, value) = arena.node_cloned(zf.bv) {
            return Ok(if value & width_mask(sort.bv_width().unwrap_or(64)) == 0 {
                Decision::True
            } else {
                Decision::False
            });
        }
        if let Some(nat) = &zf.nat {
            let zero = arena.nat_lit(0);
            return ANatCmp::Eq(*nat, zero).decide_under(arena, hypotheses);
        }
        Ok(Decision::Unknown)
    }
}

/// Linear equality of two natural terms under hypotheses — the workhorse
/// the driver uses for register-value agreement checks.
pub fn nats_agree(
    arena: &crate::arena::Arena,
    a: TermId,
    b: TermId,
    hypotheses: &[ANatCmp],
) -> Result<Decision, String> {
    ANatCmp::Eq(a, b).decide_under(arena, hypotheses)
}

/// Exact bitvector equality for the fragment the checker needs: identical
/// structure after simplification, or both literal.  Anything else is
/// Unknown — never guessed.
pub fn bvs_agree(arena: &crate::arena::Arena, a: TermId, b: TermId) -> Decision {
    let sa = crate::arena_simplify::simplify_arena(arena, a);
    let sb = crate::arena_simplify::simplify_arena(arena, b);
    if sa == sb {
        return Decision::True;
    }
    if let (Node::BvLit(s, x), Node::BvLit(_, y)) = (arena.node_cloned(sa), arena.node_cloned(sb)) {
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
    use crate::arena::{
        gbv_add, gbv_and, gbv_lit, gbv_select, gbv_shr, gbv_sub, gbv_to_nat, gbv_ule, gbv_ult,
        gbv_xor, gload8, gnat_add, gnat_div, gnat_lit, gnat_sub, gnat_to_bv, gsimplify, gtrunc,
        gvar, gzext,
    };
    /// A region the callee both reads and writes is two distinct
    /// preconditions at the call site: the read requires initialized,
    /// readable memory (the callee's own proof assumed exactly that when
    /// it read initial contents), the write requires write permission.
    /// Classifying obligations by write-set membership typed both as
    /// writes and silently dropped the initialization requirement.
    #[test]
    fn call_site_read_write_region_emits_read_and_write_obligations() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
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
            .step(
                &crate::arena::garena(),
                &crate::x86::Insn::Call { target: 0 },
                0,
                &[],
            )
            .expect("call steps");
        let reads = state.accesses.iter().filter(|a| !a.write).count();
        let writes = state.accesses.iter().filter(|a| a.write).count();
        assert_eq!(
            reads, 1,
            "the read aspect of a read-write region is a read obligation"
        );
        assert_eq!(writes, 1, "the write aspect is a write obligation");
    }

    /// A callee read of memory already covered by an in-scope copy prefix
    /// is read-after-write from the caller's perspective.  That matters for
    /// existential scratch: the region starts uninitialized, so a chain
    /// copy(input -> scratch); sum(scratch) may read it only because the
    /// first callee's verified write footprint covers the second callee's
    /// read extent.
    #[test]
    fn call_read_covered_by_copy_prefix_is_proven_written() {
        let arena = crate::arena::Arena::new();
        let len = arena.nat_lit(10);
        let scratch = arena.nat_lit(32);
        let mut state = State::entry(&arena, "mem0");
        state.nats[6] = Some(len);
        state.nats[8] = Some(scratch);
        state.prefixes.push(PrefixCopy {
            dst: scratch,
            src: arena.nat_lit(0),
            len,
        });
        state.calls.insert(
            0usize,
            crate::symexec::CallContract {
                reads: vec![(8, 6)],
                writes: vec![],
                copy_effect: None,
                clobber: vec![],
                result: None,
                param_vars: vec![(6, "n"), (8, "src")],
                length_domain: None,
            },
        );
        state
            .step(&arena, &crate::x86::Insn::Call { target: 0 }, 0, &[])
            .expect("call steps");
        let read = state
            .accesses
            .iter()
            .find(|access| !access.write)
            .expect("read obligation");
        assert!(
            read.proven_written,
            "a read range fully covered by a copy prefix must satisfy initialization"
        );
    }

    /// Strict copy-source provenance must be evaluated against memory as
    /// it stood at the CALL instant.  Invalidating the post-call write log
    /// first is the wrong order: a pre-call byte store that the callee may
    /// overwrite is no longer exact post-call forwarding, but it is still
    /// exactly what the callee read before it started.  Dropping it before
    /// the pristine-source scan would make an unknown caller write invisible.
    #[test]
    fn copy_source_provenance_uses_the_pre_call_write_log() {
        let arena = crate::arena::Arena::new();
        let len = arena.nat_lit(10);
        let dst = arena.nat_lit(100);
        let src = arena.nat_lit(0);
        let unknown_write = arena.var("q", Sort::Nat);
        let mut state = State::entry(&arena, "mem0");
        state.strict_provenance = true;
        state.nats[6] = Some(len);
        state.nats[7] = Some(dst);
        state.nats[8] = Some(src);
        state.writes.push(Write {
            address: unknown_write,
            value: arena.bv_lit(Sort::Bv8, 7),
            region: None,
        });
        state.calls.insert(
            0usize,
            crate::symexec::CallContract {
                reads: vec![(8, 6)],
                writes: vec![(7, 6)],
                copy_effect: Some((7, 8, 6)),
                clobber: vec![],
                result: None,
                param_vars: vec![(6, "n"), (7, "dst"), (8, "src")],
                length_domain: None,
            },
        );
        let error = state
            .step(&arena, &crate::x86::Insn::Call { target: 0 }, 0, &[])
            .expect_err("an unresolved pre-call write must not vanish from source provenance");
        assert!(
            error.contains("copy source") && error.contains("caller wrote"),
            "unexpected diagnostic: {error}"
        );
    }

    /// Invalidation must not erase interference history.  The first call
    /// may overwrite the unknown byte, so exact forwarding correctly drops
    /// it; if the byte actually lay outside that footprint it is still the
    /// memory a LATER callee reads on entry.  Source provenance needs the
    /// union of live exact writes and expired writes, not either half alone.
    #[test]
    fn expired_writes_remain_copy_source_interference() {
        let arena = crate::arena::Arena::new();
        let len = arena.nat_lit(10);
        let src = arena.nat_lit(0);
        let first_write = arena.nat_lit(10);
        let dst = arena.nat_lit(100);
        let unknown_write = arena.var("q", Sort::Nat);
        let mut state = State::entry(&arena, "mem0");
        state.strict_provenance = true;
        state.nats[6] = Some(len);
        state.nats[7] = Some(first_write);
        state.nats[8] = Some(src);
        state.nats[9] = Some(dst);
        state.writes.push(Write {
            address: unknown_write,
            value: arena.bv_lit(Sort::Bv8, 7),
            region: None,
        });
        state.calls.insert(
            0usize,
            crate::symexec::CallContract {
                reads: vec![],
                writes: vec![(7, 6)],
                copy_effect: None,
                clobber: vec![],
                result: None,
                param_vars: vec![(6, "n"), (7, "first")],
                length_domain: None,
            },
        );
        state
            .step(&arena, &crate::x86::Insn::Call { target: 0 }, 0, &[])
            .expect("the first opaque call steps");
        state.calls.insert(
            1usize,
            crate::symexec::CallContract {
                reads: vec![(8, 6)],
                writes: vec![(9, 6)],
                copy_effect: Some((9, 8, 6)),
                clobber: vec![],
                result: None,
                param_vars: vec![(6, "n"), (8, "src"), (9, "dst")],
                length_domain: None,
            },
        );
        let error = state
            .step(&arena, &crate::x86::Insn::Call { target: 1 }, 1, &[])
            .expect_err("the expired pre-call write must still count as source interference");
        assert!(
            error.contains("copy source") && error.contains("caller wrote"),
            "unexpected diagnostic: {error}"
        );
    }

    /// Call footprints use the same allocation separation as the read/write
    /// scans.  A byte store already proven inside a different contract
    /// region cannot be overwritten by the callee, even when pointwise
    /// arithmetic cannot relate the two symbolic bases; dropping it would
    /// make post-call memory fall through to stale initial contents.
    #[test]
    fn call_write_invalidation_respects_allocation_separation() {
        let arena = crate::arena::Arena::new();
        let len = arena.nat_lit(10);
        let src = arena.nat_lit(0);
        let dst = arena.nat_lit(100);
        let write_at = arena.var("q", Sort::Nat);
        let mut state = State::entry(&arena, "mem0");
        state.separation = vec![(src, len), (dst, len)];
        state.nats[6] = Some(len);
        state.nats[7] = Some(dst);
        state.writes.push(Write {
            address: write_at,
            value: arena.bv_lit(Sort::Bv8, 3),
            region: Some(0),
        });
        state.calls.insert(
            0usize,
            crate::symexec::CallContract {
                reads: vec![],
                writes: vec![(7, 6)],
                copy_effect: None,
                clobber: vec![],
                result: None,
                param_vars: vec![(6, "n"), (7, "dst")],
                length_domain: None,
            },
        );
        state
            .step(&arena, &crate::x86::Insn::Call { target: 0 }, 0, &[])
            .expect("call steps");
        assert_eq!(
            state.writes.len(),
            1,
            "a write proven inside the disjoint input region must survive the output-region call"
        );
    }

    /// Havoc'd post-call registers are internal existentials.  A
    /// certificate may already control the historical havoc_r0_0 spelling;
    /// it must never be identified with the unknown the call produces.
    #[test]
    fn call_havoc_registers_are_collision_free_internal_existentials() {
        let arena = crate::arena::Arena::new();
        let preexisting = arena.intern_symbol("havoc_r0_0");
        let mut state = State::entry(&arena, "mem0");
        state.calls.insert(
            0usize,
            crate::symexec::CallContract {
                reads: vec![],
                writes: vec![],
                copy_effect: None,
                clobber: vec![0],
                result: None,
                param_vars: vec![],
                length_domain: None,
            },
        );
        state
            .step(&arena, &crate::x86::Insn::Call { target: 0 }, 0, &[])
            .expect("call steps");
        let crate::arena::Node::Var(symbol, crate::logic::Sort::Bv64) = arena.node(state.regs[0])
        else {
            panic!("a clobbered register must become one fresh bitvector variable")
        };
        assert_ne!(
            symbol, preexisting,
            "input-controlled spellings must not capture the post-call unknown"
        );
    }

    /// Copy-prefix relocation of a result fold is sound only when the fold
    /// index is used positionally as the memory address being copied.  A
    /// step that also uses the index as a number observes the absolute
    /// position; rewriting the range to the source would change that value.
    #[test]
    fn fold_relocation_rejects_nonpositional_index_use() {
        let arena = crate::arena::Arena::new();
        let dst = arena.nat_lit(100);
        let src = arena.nat_lit(0);
        let len = arena.nat_lit(2);
        let high = arena.nat_lit(102);
        let j = arena.var("j", Sort::Nat);
        let step = arena.bv_add(
            arena.bv_add(
                arena.var("acc", Sort::Bv32),
                arena.zext(Sort::Bv32, arena.load8("mem0", j)),
            ),
            arena.nat_to_bv(Sort::Bv32, j),
        );
        let fold = arena.fold(
            "sum",
            "mem0",
            dst,
            high,
            arena.bv_lit(Sort::Bv32, 0),
            "j",
            "acc",
            step,
        );
        let prefix = PrefixCopy { dst, src, len };
        let relocated = relocate_folds(
            &arena,
            arena.intern_symbol("mem0"),
            fold,
            std::slice::from_ref(&prefix),
            &[],
        )
        .expect("relocation runs");
        assert_eq!(
            relocated, fold,
            "a numeric use of the absolute index must prevent source-range relocation"
        );
        let mut covered = Vec::new();
        relocatable_memory_ranges(
            &arena,
            arena.intern_symbol("mem0"),
            fold,
            std::slice::from_ref(&prefix),
            &[],
            &mut covered,
        )
        .expect("coverage scan runs");
        assert!(
            covered.is_empty(),
            "an unrelocated fold range must remain a pristine-memory dependency"
        );
    }

    /// The accepted positive fragment of the relocation guard: a pure
    /// positional memory scan relocates to the copy source range exactly.
    #[test]
    fn fold_relocation_accepts_positional_memory_scan() {
        let arena = crate::arena::Arena::new();
        let dst = arena.nat_lit(100);
        let src = arena.nat_lit(0);
        let len = arena.nat_lit(2);
        let high = arena.nat_lit(102);
        let j = arena.var("j", Sort::Nat);
        let step = arena.bv_add(
            arena.var("acc", Sort::Bv32),
            arena.zext(Sort::Bv32, arena.load8("mem0", j)),
        );
        let fold = arena.fold(
            "sum",
            "mem0",
            dst,
            high,
            arena.bv_lit(Sort::Bv32, 0),
            "j",
            "acc",
            step,
        );
        let prefix = PrefixCopy { dst, src, len };
        let relocated = relocate_folds(
            &arena,
            arena.intern_symbol("mem0"),
            fold,
            std::slice::from_ref(&prefix),
            &[],
        )
        .expect("relocation runs");
        let crate::arena::Node::Fold {
            low: rlow,
            high: rhigh,
            ..
        } = arena.node(relocated)
        else {
            panic!("relocation must preserve the fold head")
        };
        assert_eq!(rlow, src);
        assert_eq!(rhigh, arena.nat_add(src, len));
        let mut covered = Vec::new();
        relocatable_memory_ranges(
            &arena,
            arena.intern_symbol("mem0"),
            fold,
            std::slice::from_ref(&prefix),
            &[],
            &mut covered,
        )
        .expect("coverage scan runs");
        assert_eq!(covered, vec![(dst, high)]);
    }

    /// Copy prefixes summarize the state's one memory object.  A fold over
    /// any other memory object must not be relocated through them, even if
    /// its step is positional within that object.
    #[test]
    fn fold_relocation_rejects_a_different_memory_object() {
        let arena = crate::arena::Arena::new();
        let dst = arena.nat_lit(100);
        let src = arena.nat_lit(0);
        let len = arena.nat_lit(2);
        let high = arena.nat_lit(102);
        let j = arena.var("j", Sort::Nat);
        let step = arena.bv_add(
            arena.var("acc", Sort::Bv32),
            arena.zext(Sort::Bv32, arena.load8("mem1", j)),
        );
        let fold = arena.fold(
            "sum",
            "mem1",
            dst,
            high,
            arena.bv_lit(Sort::Bv32, 0),
            "j",
            "acc",
            step,
        );
        let prefix = PrefixCopy { dst, src, len };
        let relocated = relocate_folds(
            &arena,
            arena.intern_symbol("mem0"),
            fold,
            std::slice::from_ref(&prefix),
            &[],
        )
        .expect("relocation runs");
        assert_eq!(
            relocated, fold,
            "copy-prefix provenance for mem0 must not rewrite a mem1 recurrence"
        );
    }

    /// Contract parameter instantiation is simultaneous.  If one actual is
    /// itself spelled like another contract variable, substituting the
    /// first parameter textually must not capture that actual when the
    /// second parameter is instantiated.
    #[test]
    fn result_instantiation_substitutes_contract_parameters_simultaneously() {
        let arena = crate::arena::Arena::new();
        let y = arena.var("y", Sort::Nat);
        let zero = arena.nat_lit(0);
        let template = arena.bv_add(
            arena.nat_to_bv(Sort::Bv32, arena.var("x", Sort::Nat)),
            arena.nat_to_bv(Sort::Bv32, y),
        );
        let mut state = State::entry(&arena, "mem0");
        state.nats[7] = Some(y);
        state.nats[8] = Some(zero);
        state.calls.insert(
            0usize,
            crate::symexec::CallContract {
                reads: vec![],
                writes: vec![],
                copy_effect: None,
                clobber: vec![],
                result: Some((0, template)),
                param_vars: vec![(7, "x"), (8, "y")],
                length_domain: None,
            },
        );
        state
            .step(&arena, &crate::x86::Insn::Call { target: 0 }, 0, &[])
            .expect("call steps");
        let expected = zext64_32a(&arena, arena.nat_to_bv(Sort::Bv32, y));
        assert_eq!(
            state.regs[0], expected,
            "the x actual y must survive the later instantiation of contract variable y"
        );
    }

    /// Map summaries are writes too: if a callee result template reads a
    /// range a caller-side map may have overwritten, instantiation over
    /// initial memory is unsound unless the interference scan rejects it.
    #[test]
    fn result_instantiation_rejects_overlap_with_map_written_memory() {
        let arena = crate::arena::Arena::new();
        let x = arena.var("x", Sort::Nat);
        let one = arena.nat_lit(1);
        let byte = arena.load8("mem0", arena.var("src", Sort::Nat));
        let template = arena.zext(Sort::Bv32, byte);
        let mut state = State::entry(&arena, "mem0");
        state.nats[7] = Some(x);
        state.map_prefixes.push(PrefixMap {
            dst: x,
            len: one,
            var: "i",
            expr: arena.bv_lit(Sort::Bv8, 0),
        });
        state.calls.insert(
            0usize,
            crate::symexec::CallContract {
                reads: vec![],
                writes: vec![],
                copy_effect: None,
                clobber: vec![],
                result: Some((0, template)),
                param_vars: vec![(7, "src")],
                length_domain: None,
            },
        );
        let outcome = state.step(&arena, &crate::x86::Insn::Call { target: 0 }, 0, &[]);
        assert!(
            outcome.is_err(),
            "a result read overlapping a map-written byte must not instantiate over initial memory"
        );
    }

    /// A byte store falsifies a positional map fact as a region fact even
    /// though newest-first byte forwarding still answers the overwritten
    /// byte exactly.  The stale summary must not survive for postcondition
    /// or containment reasoning.
    #[test]
    fn byte_store_invalidates_overlapping_map_facts() {
        let arena = crate::arena::Arena::new();
        let dst = arena.var("dst", Sort::Nat);
        let mut state = State::entry(&arena, "mem0");
        state.nats[7] = Some(dst);
        state.map_prefixes.push(PrefixMap {
            dst,
            len: arena.nat_lit(4),
            var: "i",
            expr: arena.bv_lit(Sort::Bv8, 0),
        });
        state
            .step(
                &arena,
                &Insn::Store8 {
                    base: 7,
                    disp: 0,
                    src8: 0,
                },
                0,
                &[],
            )
            .expect("store steps");
        assert!(
            state.map_prefixes.is_empty(),
            "an overlapping byte store must invalidate the map fact as a region-level summary"
        );
    }

    /// Memory dependencies must surface through every transparent
    /// constructor: a callee result template whose load hides inside a
    /// comparison, a select arm, or a division is still a memory
    /// dependency, and the instantiation-time pristine-range check can
    /// only protect what this enumeration returns.  Each variant below
    /// was a drop-out in the original hand-rolled traversal.
    #[test]
    fn memory_ranges_reach_under_comparisons_selects_and_divisions() {
        let load = gload8("mem0", gvar("addr", Sort::Nat));
        let cases: Vec<TermId> = vec![
            // under BvUlt / BvUle comparisons
            gbv_select(
                gbv_ult(gzext(Sort::Bv32, load.clone()), gbv_lit(Sort::Bv32, 9)),
                gbv_lit(Sort::Bv32, 1),
                gbv_lit(Sort::Bv32, 0),
            ),
            gbv_select(
                gbv_ule(gzext(Sort::Bv32, load.clone()), gbv_lit(Sort::Bv32, 9)),
                gbv_lit(Sort::Bv32, 1),
                gbv_lit(Sort::Bv32, 0),
            ),
            // inside a select arm
            gbv_select(
                gbv_lit(Sort::Bv32, 1),
                gzext(Sort::Bv32, load.clone()),
                gbv_lit(Sort::Bv32, 0),
            ),
            // underneath a natural division: the loaded byte reaches the
            // nat fragment through the conversion, and the division must
            // not hide it
            gzext(
                Sort::Bv32,
                gtrunc(
                    Sort::Bv8,
                    gnat_to_bv(
                        Sort::Bv64,
                        gnat_div(2, gbv_to_nat(gzext(Sort::Bv64, load.clone()))),
                    ),
                ),
            ),
        ];
        for (i, case) in cases.iter().enumerate() {
            assert!(
                !memory_ranges_of(&crate::arena::garena(), *case).is_empty(),
                "case {i}: memory dependency must be enumerated"
            );
        }
        // Literals-only comparisons and selects carry no memory
        // dependency - the enumeration must not over-approximate either.
        let pure = gbv_select(
            gbv_ult(gbv_lit(Sort::Bv32, 1), gbv_lit(Sort::Bv32, 2)),
            gbv_lit(Sort::Bv32, 3),
            gbv_lit(Sort::Bv32, 4),
        );
        assert!(memory_ranges_of(&crate::arena::garena(), pure).is_empty());
    }

    use super::*;
    use crate::x86::decode_all;

    fn run(bytes: &[u8]) -> State {
        let placed = decode_all(bytes).expect("decode");
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        for p in &placed {
            if matches!(
                p.insn,
                Insn::Ret | Insn::Jz { .. } | Insn::Jnz { .. } | Insn::Jmp { .. }
            ) {
                continue;
            }
            state
                .step(&crate::arena::garena(), &p.insn, p.offset, &[])
                .expect("step");
        }
        state
    }

    #[test]
    fn simplify_canonicalizes_commutative_operand_order() {
        // Addition, xor and conjunction are commutative: the operand
        // order a program accumulates in must not affect congruence, so
        // simplification normalizes both directions to one canonical
        // operand order.
        let a = gvar("x", Sort::Bv32);
        let b = gvar("y", Sort::Bv32);
        for build in [gbv_add as fn(TermId, TermId) -> TermId, gbv_xor, gbv_and] {
            let forward = gsimplify(build(a.clone(), b.clone()));
            let backward = gsimplify(build(b.clone(), a.clone()));
            assert_eq!(forward, backward, "commutative operands must canonicalize");
        }
        // Subtraction is not commutative and keeps its operand order.
        let forward = gsimplify(gbv_sub(a.clone(), b.clone()));
        let backward = gsimplify(gbv_sub(b, a));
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
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        let x = gzext(Sort::Bv64, gvar("x", Sort::Bv32));
        state.write32(&crate::arena::garena(), 0, gvar("x", Sort::Bv32));
        let _ = x;
        let placed = decode_all(&[0xf7, 0xd8]).expect("decode neg eax");
        state
            .step(&crate::arena::garena(), &placed[0].insn, 0, &[])
            .expect("step");
        let expected = gzext(
            Sort::Bv64,
            gbv_sub(gbv_lit(Sort::Bv32, 0), gvar("x", Sort::Bv32)),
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
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state.nats[1] = Some(gvar("n", Sort::Nat));
        let placed = decode_all(&[0x48, 0xff, 0xc1]).expect("decode inc rcx");
        state
            .step(&crate::arena::garena(), &placed[0].insn, 0, &[])
            .expect("step");
        assert_eq!(state.arith.len(), 1, "one no-wrap obligation per increment");
        let obligation = &state.arith[0];
        assert_eq!(
            obligation
                .condition
                .decide_under_global(&[])
                .expect("decide"),
            Decision::Unknown,
            "an unbounded increment cannot prove its own no-wrap"
        );
        let bounded = [ANatCmp::Lt(gvar("n", Sort::Nat), gnat_lit(10))];
        assert_eq!(
            obligation
                .condition
                .decide_under_global(&bounded)
                .expect("decide"),
            Decision::True,
            "the same obligation discharges once the parameter is bounded"
        );
    }

    #[test]
    fn dec_records_nonzero_obligation() {
        // dec requires the prior value nonzero — underflow wraps the word.
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state.nats[1] = Some(gvar("n", Sort::Nat));
        let placed = decode_all(&[0x48, 0xff, 0xc9]).expect("decode dec rcx");
        state
            .step(&crate::arena::garena(), &placed[0].insn, 0, &[])
            .expect("step");
        assert_eq!(state.arith.len(), 1);
        assert_eq!(
            state.arith[0]
                .condition
                .decide_under_global(&[])
                .expect("decide"),
            Decision::Unknown,
        );
        let positive = [ANatCmp::Le(gnat_lit(1), gvar("n", Sort::Nat))];
        assert_eq!(
            state.arith[0]
                .condition
                .decide_under_global(&positive)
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
        assert_eq!(state.regs[0], gbv_lit(Sort::Bv64, 0));
        assert_eq!(state.nats[0], Some(gnat_lit(0)));
        assert_eq!(
            state.decide_zf(&crate::arena::garena(), &[]).unwrap(),
            Decision::True
        );
    }

    #[test]
    fn thirty_two_bit_writes_zero_the_upper_half() {
        // mov rdx, imm32(-1 as positive) then xor eax,eax must leave rax 0
        // regardless of prior upper bits — write32 is zext-only.
        let state = run(&[0x31, 0xc0]);
        assert_eq!(state.regs[0], gbv_lit(Sort::Bv64, 0));
    }

    #[test]
    fn inc_dec_natural_correspondence() {
        // mov rsi, 5 (c7 imm32) ; inc rsi ; dec rsi — nat corr is exact.
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(
                &crate::arena::garena(),
                &Insn::Mov64Imm32 { reg: 6, imm: 5 },
                0,
                &[],
            )
            .unwrap();
        state
            .step(&crate::arena::garena(), &Insn::Inc64 { reg: 6 }, 7, &[])
            .unwrap();
        assert_eq!(state.nats[6], Some(gnat_add(gnat_lit(5), gnat_lit(1))));
        state
            .step(&crate::arena::garena(), &Insn::Dec64 { reg: 6 }, 10, &[])
            .unwrap();
        // dec of (5+1): the natural reading is exact arithmetic.
        let nat = state.nats[6].clone().unwrap();
        assert_eq!(
            ANatCmp::Eq(nat, gnat_lit(5))
                .decide_under_global(&[])
                .unwrap(),
            Decision::True,
            "inc/dec round trip must normalize to exactly 5"
        );
    }

    #[test]
    fn test_same_register_zero_decision() {
        // xor eax,eax (ZF=1) then test rdx,rdx with rdx unknown: unknown.
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(
                &crate::arena::garena(),
                &Insn::Test64 { a: 2, b: 2 },
                0,
                &[],
            )
            .unwrap();
        assert_eq!(
            state.decide_zf(&crate::arena::garena(), &[]).unwrap(),
            Decision::Unknown
        );
        // With rdx set to zero first, the test decides true exactly.
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(
                &crate::arena::garena(),
                &Insn::Mov64Imm32 { reg: 2, imm: 0 },
                0,
                &[],
            )
            .unwrap();
        state
            .step(
                &crate::arena::garena(),
                &Insn::Test64 { a: 2, b: 2 },
                7,
                &[],
            )
            .unwrap();
        assert_eq!(
            state.decide_zf(&crate::arena::garena(), &[]).unwrap(),
            Decision::True
        );
    }

    #[test]
    fn store_load_forwarding_is_exact() {
        // mov byte [rdi], al then movzx r8d, byte [rdi]: forwards al exactly.
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(
                &crate::arena::garena(),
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
                &crate::arena::garena(),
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
        let rendered = crate::arena_logic::gdisplay_render(state.regs[8]);
        assert!(
            rendered.contains("entry_rax"),
            "forwarded byte must be the stored value: {rendered}"
        );
        assert_eq!(state.accesses.len(), 2, "both accesses are obligations");
        assert!(state.accesses[0].write);
        assert!(!state.accesses[1].write);
    }

    #[test]
    fn trunc_distributes_over_zext_addition() {
        // trunc8(zext32(x) + zext32(y)) collapses to x +8 y - the lane-
        // arithmetic collapse byte filters rely on.  The operands here are
        // width-8 loads, so the inner truncations collapse exactly.
        let x = gload8("mem0", gnat_lit(3));
        let y = gload8("mem0", gnat_lit(4));
        let wide = gtrunc(
            crate::logic::Sort::Bv8,
            gbv_add(
                gzext(crate::logic::Sort::Bv32, x.clone()),
                gzext(crate::logic::Sort::Bv32, y.clone()),
            ),
        );
        let collapsed = gsimplify(wide);
        // The comparison baseline is the SIMPLIFIED lane addition:
        // canonicalization orders commutative operands, so the raw
        // construction order is not the normal form to compare against.
        assert_eq!(
            collapsed,
            gsimplify(gbv_add(x, y)),
            "machine-width addition must collapse to width-8 lane addition"
        );
    }

    #[test]
    fn trunc_distribution_is_exact_modular_arithmetic() {
        // Native-width operands narrow soundly too: trunc8(a32 + b32) is
        // trunc8(a32) +8 trunc8(b32) - a ring homomorphism, not a heuristic.
        let a = gvar("a", crate::logic::Sort::Bv32);
        let b = gvar("b", crate::logic::Sort::Bv32);
        let wide = gtrunc(crate::logic::Sort::Bv8, gbv_add(a.clone(), b.clone()));
        let narrowed = gsimplify(wide);
        let expect = gbv_add(
            gtrunc(crate::logic::Sort::Bv8, a),
            gtrunc(crate::logic::Sort::Bv8, b),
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
        let x = gload8("mem0", gnat_lit(3));
        let y = gload8("mem0", gnat_lit(4));
        let machine_shape = gtrunc(
            crate::logic::Sort::Bv8,
            gzext(
                crate::logic::Sort::Bv64,
                gbv_add(
                    gzext(crate::logic::Sort::Bv32, x.clone()),
                    gzext(crate::logic::Sort::Bv32, y.clone()),
                ),
            ),
        );
        let collapsed = gsimplify(machine_shape);
        // The width collapse is the pinned property; the commutative
        // operand order is the canonicalizer's choice (ordering keys are
        // structural hashes, not semantic), so accept either arrangement
        // of the two lanes.
        let either = collapsed == gbv_add(x.clone(), y.clone())
            || collapsed == gbv_add(y.clone(), x.clone());
        assert!(
            either,
            "the full machine shape must collapse to width-8 lane addition, got {collapsed:?}"
        );
        assert!(
            matches!(
                crate::arena::gnode(collapsed),
                crate::arena::Node::BvAdd(..)
            ),
            "collapsed must be a lane addition"
        );
    }

    #[test]
    fn map_prefixes_forward_positional_content() {
        // A byte read provably inside a map prefix forwards the positional
        // content with the position variable bound to the offset - the
        // lane-recurrence readback.  Positions outside forward nothing.
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        let k = gvar("k", crate::logic::Sort::Nat);
        let dst = gvar("dst", crate::logic::Sort::Nat);
        let src = gvar("src", crate::logic::Sort::Nat);
        let content = gload8("mem0", gnat_add(src.clone(), k.clone()));
        state.map_prefixes.push(PrefixMap {
            dst: dst.clone(),
            len: gvar("n", crate::logic::Sort::Nat),
            var: "k",
            expr: content.clone(),
        });
        // Address dst+5 inside [dst, dst+n) under the hypothesis n > 5.
        let address = gnat_add(dst.clone(), gnat_lit(5));
        let hyps = [ANatCmp::Lt(gnat_lit(5), gvar("n", crate::logic::Sort::Nat))];
        let forwarded = state
            .read_byte(&crate::arena::garena(), address, &hyps)
            .expect("forwards");
        // Position is (dst+5)-dst = 5 after hypothesis-directed
        // cancellation - the content at position 5 is mem0[src+5].
        let expected = gload8("mem0", gnat_add(src.clone(), gnat_lit(5)));
        assert_eq!(forwarded, expected, "positional content at the offset");
        // Outside the prefix - an address provably before dst does not forward.
    }

    #[test]
    fn loads_from_initial_memory_are_indexed_exactly() {
        // movzx r8d, byte [rsi] with no prior store: mem0[bv2nat(entry_rsi)].
        let state = run(&[0x44, 0x0f, 0xb6, 0x06]);
        let rendered = crate::arena_logic::gdisplay_render(state.regs[8]);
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
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(
                &crate::arena::garena(),
                &Insn::Mov64Imm32 { reg: 7, imm: 100 },
                0,
                &[],
            )
            .unwrap();
        state
            .step(
                &crate::arena::garena(),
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
            .step(
                &crate::arena::garena(),
                &Insn::Mov64Imm32 { reg: 6, imm: 200 },
                9,
                &[],
            )
            .unwrap();
        state
            .step(
                &crate::arena::garena(),
                &Insn::MovzxLoad8 {
                    dst32: 8,
                    base: 6,
                    disp: 0,
                },
                16,
                &[],
            )
            .unwrap();
        let rendered = crate::arena_logic::gdisplay_render(state.regs[8]);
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
        let input = gload8("mem0", gvar("p", crate::logic::Sort::Nat));
        let previous = gvar("lane", crate::logic::Sort::Bv32);
        let sum = gbv_add(
            gzext(crate::logic::Sort::Bv32, input.clone()),
            gzext(
                crate::logic::Sort::Bv32,
                gtrunc(crate::logic::Sort::Bv8, previous.clone()),
            ),
        );
        let stored = gtrunc(crate::logic::Sort::Bv8, sum);
        let wide = gtrunc(
            crate::logic::Sort::Bv8,
            gbv_add(gzext(crate::logic::Sort::Bv32, input), previous),
        );
        assert!(
            crate::arena_proof::terms_congruent_under_global(stored, wide, &[]),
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
        let derived = crate::spec_audit::derive(&crate::arena::garena(), &spec)
            .expect("strided spec derives");
        let fact = derived.map_postcondition.first().expect("map fact");
        let i = gvar("i", crate::logic::Sort::Nat);
        let dst = gvar("dst", crate::logic::Sort::Nat);
        let src = gvar("src", crate::logic::Sort::Nat);
        let minus4 = gnat_sub(i.clone(), gnat_lit(4));
        let hyps = [ANatCmp::Le(gnat_lit(4), i.clone())];

        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state.map_prefixes.push(PrefixMap {
            dst,
            len: i,
            var: fact.var,
            expr: fact.expr,
        });
        let read_address = gnat_add(dst.clone(), minus4);
        let readback = state
            .read_byte(&crate::arena::garena(), read_address, &hyps)
            .expect("map readback forwards");
        let input = gload8("mem0", gnat_add(src, i.clone()));
        let sum = gbv_add(
            gzext(crate::logic::Sort::Bv32, input.clone()),
            gzext(crate::logic::Sort::Bv32, readback),
        );
        let stored = gtrunc(crate::logic::Sort::Bv8, sum);
        // The fact expression is arena-side; the position variable is
        // substituted directly in the shared arena.
        let expected = crate::arena::gsubstitute(
            fact.expr,
            crate::arena::gintern_symbol(fact.var),
            crate::logic::Sort::Nat,
            i,
        );
        assert!(
            crate::arena_proof::terms_congruent_under_global(stored, expected, &hyps),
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
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        for (at, insn) in [
            Insn::Mov64 { dst: 1, src: 8 },
            Insn::And32Imm { reg: 1, imm: 1 },
            Insn::Mov32Imm { reg: 11, imm: 1 },
            Insn::Xor32 { dst: 11, src: 1 },
        ]
        .iter()
        .enumerate()
        {
            state
                .step(&crate::arena::garena(), insn, at, &[])
                .expect("branchless parity step");
        }
        let parity = gbv_and(
            gtrunc(Sort::Bv32, gvar("entry_r8", Sort::Bv64)),
            gbv_lit(Sort::Bv32, 1),
        );
        let expected = gzext(Sort::Bv64, gbv_xor(gbv_lit(Sort::Bv32, 1), parity));
        assert!(
            crate::arena_proof::terms_congruent_global(state.regs[11], expected),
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
        let x = gvar("x", Sort::Bv32);
        let shifted = gbv_shr(x.clone(), 1);
        let mask = gbv_and(x, gbv_lit(Sort::Bv32, 3988292384));
        let forward = gsimplify(gbv_xor(shifted.clone(), mask.clone()));
        let backward = gsimplify(gbv_xor(mask, shifted));
        assert_eq!(forward, backward, "constructor-stable canonical order");
        let canonical_order = match crate::arena::gnode(forward) {
            crate::arena::Node::BvXor(a, b) => {
                matches!(crate::arena::gnode(a), crate::arena::Node::BvAnd(..))
                    && matches!(crate::arena::gnode(b), crate::arena::Node::BvShr(..))
            }
            _ => false,
        };
        assert!(
            canonical_order,
            "the canonical order is fixed by constructor rank before content: {forward:?}"
        );
    }

    #[test]
    fn fold_step_raw_shape_is_preserved_while_bounds_simplify() {
        // Fold evidence is written in machine-matching form.  Simplifying
        // the still-bound step would canonicalize it away from that shape;
        // once unfolded, the exposed body is simplified as an ordinary term.
        let a = gvar("a", Sort::Bv32);
        let b = gvar("b", Sort::Bv32);
        let step = gbv_xor(a, b);
        let fold = crate::arena::gfold(
            "probe",
            "mem0",
            gnat_add(gnat_lit(0), gnat_lit(0)),
            gvar("n", Sort::Nat),
            gbv_lit(Sort::Bv32, 0),
            "j",
            "acc",
            step,
        );
        let simplified = gsimplify(fold);
        // Hash-consing makes id equality exact structural equality, so
        // the shape assertions compare ids directly.
        match crate::arena::gnode(simplified) {
            crate::arena::Node::Fold {
                low,
                step: simplified_step,
                ..
            } => {
                assert_eq!(low, gnat_lit(0), "fold bounds still simplify");
                assert_eq!(
                    simplified_step, step,
                    "bound step body keeps its raw machine-matching shape"
                );
            }
            _ => panic!("fold shape must survive simplification"),
        }
    }

    #[test]
    fn literal_natural_arithmetic_folds_only_when_defined() {
        let lit = gnat_lit;
        assert_eq!(gsimplify(gnat_add(lit(2), lit(3))), lit(5));
        assert_eq!(gsimplify(gnat_sub(lit(4), lit(1))), lit(3));
        let undefined = gnat_sub(lit(1), lit(4));
        assert_eq!(
            gsimplify(undefined),
            undefined,
            "negative natural subtraction is partial and must not saturate silently"
        );
        assert_eq!(gsimplify(gnat_div(4, lit(3))), lit(0));
    }

    #[test]
    fn cmp32_unsigned_branch_provenance_requires_exact_low32_nats() {
        let arena = crate::arena::garena();
        let mut state = State::entry(&arena, "mem0");
        state.nats[1] = Some(gnat_lit(7));
        state.nats[3] = Some(gnat_lit(3));
        state
            .step(&arena, &Insn::Cmp32 { left: 1, right: 3 }, 0, &[])
            .expect("cmp steps");
        assert_eq!(
            state.cf_comparison,
            Some((gnat_lit(7), gnat_lit(3))),
            "proven in-range natural operands are the unsigned comparison"
        );

        // inc/dec do not write CF architecturally, so the comparison
        // provenance survives them exactly.
        state
            .step(&arena, &Insn::Inc64 { reg: 2 }, 2, &[])
            .expect("inc steps");
        assert_eq!(state.cf_comparison, Some((gnat_lit(7), gnat_lit(3))));

        // A flag-writing add is not a comparison: provenance disappears
        // rather than going stale.
        state
            .step(&arena, &Insn::Add32 { dst: 0, src: 0 }, 5, &[])
            .expect("add steps");
        assert_eq!(state.cf_comparison, None);

        // Without a decision that both full-register naturals fit the low
        // 32 bits, the branch gets no arithmetic meaning.  The machine
        // semantics is still exact; only the natural hypothesis is absent.
        let mut wide = State::entry(&arena, "mem0");
        wide.nats[1] = Some(gvar("wide_left", Sort::Nat));
        wide.nats[3] = Some(gvar("wide_right", Sort::Nat));
        wide.step(&arena, &Insn::Cmp32 { left: 1, right: 3 }, 0, &[])
            .expect("cmp steps");
        assert_eq!(wide.cf_comparison, None);
    }

    #[test]
    fn cmovae_zero_extends_in_both_arms() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state.regs[0] = gbv_lit(Sort::Bv64, 0xffff_ffff_0000_0007);
        state.regs[1] = gbv_lit(Sort::Bv64, 0xffff_ffff_0000_0003);
        // cmp ecx, eax computes 3 - 7: borrow, so cmovae must not fire.
        // IA-32e mode still zeroes the upper half of the destination —
        // only the low 32 bits of the old value survive (SDM CMOVcc:
        // `ELSE DEST[63:32] := 0` for a 32-bit operand).
        state
            .step(
                &crate::arena::garena(),
                &Insn::Cmp32 { left: 1, right: 0 },
                0,
                &[],
            )
            .unwrap();
        state
            .step(
                &crate::arena::garena(),
                &Insn::Cmov32 {
                    condition: CmovCondition::AboveEqual,
                    dst: 0,
                    src: 1,
                },
                2,
                &[],
            )
            .unwrap();
        assert_eq!(state.regs[0], gbv_lit(Sort::Bv64, 7));

        // Reverse the comparison: no borrow.  The true move sees only the
        // low 32 bits of the source and zero-extends them.
        state
            .step(
                &crate::arena::garena(),
                &Insn::Cmp32 { left: 0, right: 1 },
                4,
                &[],
            )
            .unwrap();
        state
            .step(
                &crate::arena::garena(),
                &Insn::Cmov32 {
                    condition: CmovCondition::AboveEqual,
                    dst: 0,
                    src: 1,
                },
                6,
                &[],
            )
            .unwrap();
        assert_eq!(state.regs[0], gbv_lit(Sort::Bv64, 3));
    }

    #[test]
    fn test32_cmovnz_and_cmp32_cmovs_are_exact() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state.regs[0] = gbv_lit(Sort::Bv64, 0);
        state.regs[1] = gbv_lit(Sort::Bv64, 5);
        state
            .step(
                &crate::arena::garena(),
                &Insn::Test32 { a: 1, b: 1 },
                0,
                &[],
            )
            .unwrap();
        state
            .step(
                &crate::arena::garena(),
                &Insn::Cmov32 {
                    condition: CmovCondition::Nonzero,
                    dst: 0,
                    src: 1,
                },
                2,
                &[],
            )
            .unwrap();
        assert_eq!(state.regs[0], gbv_lit(Sort::Bv64, 5));

        state.regs[0] = gbv_lit(Sort::Bv64, 0);
        state.regs[1] = gbv_lit(Sort::Bv64, 3);
        state.regs[2] = gbv_lit(Sort::Bv64, 7);
        state
            .step(
                &crate::arena::garena(),
                &Insn::Cmp32 { left: 1, right: 2 },
                4,
                &[],
            )
            .unwrap();
        state
            .step(
                &crate::arena::garena(),
                &Insn::Cmov32 {
                    condition: CmovCondition::Sign,
                    dst: 0,
                    src: 1,
                },
                6,
                &[],
            )
            .unwrap();
        assert_eq!(state.regs[0], gbv_lit(Sort::Bv64, 3));
    }

    #[test]
    fn unknown_carry_fails_closed_and_malformed_select_is_rejected() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        let err = state
            .step(
                &crate::arena::garena(),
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

        // Width-discipline validation retired with the legacy checker:
        // malformed selections are rejected at the certificate wire
        // boundary (certcbor validate_sorts), not at construction -
        // arena construction is unvalidated hash-consing by design.
    }

    #[test]
    fn sub64_tracks_exact_natural_difference_and_select_condition_widths_collapse() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state.nats[9] = Some(gnat_lit(49));
        state.nats[1] = Some(gnat_lit(3));
        state.regs[9] = gbv_lit(Sort::Bv64, 49);
        state.regs[1] = gbv_lit(Sort::Bv64, 3);
        state
            .step(
                &crate::arena::garena(),
                &Insn::Sub64 { dst: 9, src: 1 },
                0,
                &[],
            )
            .unwrap();
        assert_eq!(state.regs[9], gbv_lit(Sort::Bv64, 46));
        assert_eq!(state.nats[9], Some(gnat_sub(gnat_lit(49), gnat_lit(3))));

        let valid = gvar("valid", Sort::Bv32);
        let widened = gzext(Sort::Bv64, valid.clone());
        let selected = gsimplify(gbv_select(
            widened,
            gbv_lit(Sort::Bv32, 7),
            gbv_lit(Sort::Bv32, 0),
        ));
        assert_eq!(
            selected,
            gbv_select(valid, gbv_lit(Sort::Bv32, 7), gbv_lit(Sort::Bv32, 0),)
        );
    }

    #[test]
    fn arithmetic32_natural_correspondences_are_obligation_conditional() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state.nats[1] = Some(gvar("x", Sort::Nat));
        state.regs[1] = gvar("xbv", Sort::Bv64);
        state
            .step(
                &crate::arena::garena(),
                &Insn::Sub32 { dst: 1, src: 2 },
                0,
                &[],
            )
            .unwrap();
        assert!(
            state.nats[1].is_none(),
            "unknown right operand cannot produce a nat"
        );
        state.nats[1] = Some(gvar("x", Sort::Nat));
        state.nats[2] = Some(gnat_lit(4));
        state
            .step(
                &crate::arena::garena(),
                &Insn::Sub32 { dst: 1, src: 2 },
                2,
                &[],
            )
            .unwrap();
        assert!(
            state.nats[1].is_none(),
            "an undecided width guard drops the nat without blocking data arithmetic"
        );
        state.nats[1] = Some(gnat_lit(9));
        state
            .step(
                &crate::arena::garena(),
                &Insn::Sub32 { dst: 1, src: 2 },
                4,
                &[],
            )
            .unwrap();
        assert_eq!(
            state.nats[1],
            Some(gnat_sub(gnat_lit(9), gnat_lit(4))),
            "decidable small subtraction is exact"
        );

        let mut shifted = State::entry(&crate::arena::garena(), "mem0");
        shifted.nats[1] = Some(gnat_lit(9));
        shifted
            .step(
                &crate::arena::garena(),
                &Insn::Shr32 { reg: 1, imm: 1 },
                0,
                &[],
            )
            .unwrap();
        assert_eq!(shifted.nats[1], Some(gnat_div(2, gnat_lit(9))));
    }

    #[test]
    fn select_unsigned_comparison_complement_canonicalizes() {
        let x = gvar("x", Sort::Bv32);
        let w = gvar("w", Sort::Bv32);
        let then = gvar("then", Sort::Bv32);
        let otherwise = gvar("otherwise", Sort::Bv32);
        let machine = gbv_select(
            gbv_ule(w.clone(), x.clone()),
            otherwise.clone(),
            then.clone(),
        );
        let spec = gbv_select(gbv_ult(x, w), then, otherwise);
        assert_eq!(gsimplify(machine), gsimplify(spec));
    }

    #[test]
    fn load_access_records_write_before_read_provenance() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(
                &crate::arena::garena(),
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
                &crate::arena::garena(),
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

        let mut fresh = State::entry(&crate::arena::garena(), "mem0");
        fresh
            .step(
                &crate::arena::garena(),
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
