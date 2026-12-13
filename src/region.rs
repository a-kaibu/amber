//! Region model for memory permissions, initialization and splitting
//! (Stage 3, item B1).
//!
//! A region is a base+length extent in a memory object with permissions and
//! initialization tracking.  All arithmetic on bases, lengths and offsets
//! is natural arithmetic in the typed logic (`logic.rs`), so legality
//! checks are solver-less linear-arithmetic decisions.  Invalid splits and
//! permission violations are rejected at the API boundary — the completion
//! condition of B1.

use crate::arena::{Arena, TermId};
use crate::arena_logic::{ALinearForm, ANatCmp};
use crate::logic::{Decision, Sort};

/// Access permissions of a region.  Read and write are independent; write
/// implies exclusive ownership for the purposes of this model (shared
/// mutable memory is explicitly out of the initial scope).
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub struct Permissions {
    pub readable: bool,
    pub writable: bool,
}

impl Permissions {
    pub const NONE: Self = Self {
        readable: false,
        writable: false,
    };
    pub const READ: Self = Self {
        readable: true,
        writable: false,
    };
    pub const WRITE: Self = Self {
        readable: false,
        writable: true,
    };
    pub const READ_WRITE: Self = Self {
        readable: true,
        writable: true,
    };

    pub fn permits(self, required: Permissions) -> bool {
        (!required.readable || self.readable) && (!required.writable || self.writable)
    }
}

/// A contiguous extent `[base, base + length)` in a named memory object.
/// Base and length are natural-sorted logical terms; for concrete
/// execution-layout regions they are literals, while contract regions use
/// symbolic bases (e.g. the `src` parameter) so obligations quantify over
/// every permitted layout.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct Region {
    /// Memory object identity (address space + allocation).  Distinct names
    /// are distinct objects: two regions in different memories are disjoint
    /// by construction.
    pub memory: &'static str,
    pub base: TermId,
    pub length: TermId,
    pub permissions: Permissions,
    /// Whether the contents are initialized at region granularity.  The
    /// refinement to per-range initialization is a later addition; the
    /// boolean model is exact for the copy/sum deliverable because inputs
    /// arrive fully initialized and outputs are written before being read.
    pub initialized: bool,
}

impl Region {
    pub fn new(
        arena: &Arena,
        memory: &'static str,
        base: TermId,
        length: TermId,
        permissions: Permissions,
        initialized: bool,
    ) -> Result<Self, String> {
        for term in [base, length] {
            if arena.sort(term) != Sort::Nat {
                return Err("region base/length must be naturals".into());
            }
        }
        if permissions.writable && initialized {
            // Not an error in general — but flag nothing; initialized
            // writable regions are ordinary output buffers.
        }
        Ok(Self {
            memory,
            base,
            length,
            permissions,
            initialized,
        })
    }

    /// End of the region as a natural term.
    pub fn end(&self, arena: &mut Arena) -> TermId {
        arena.nat_add(self.base, self.length)
    }
}

/// A byte-range access to be checked against regions: `[base, base + len)`.
#[derive(Debug, Clone)]
pub struct Access {
    pub memory: &'static str,
    pub base: TermId,
    pub length: TermId,
    pub required: Permissions,
    pub must_be_initialized: bool,
}

/// Solver-less legality check: the access must lie within the region and
/// the region must carry the required permissions.  Returns the
/// three-valued decision — `Unknown` means the linear fragment could not
/// settle the arithmetic, which is always sound to treat as unproved.
pub fn access_within(
    arena: &mut Arena,
    region: &Region,
    access: &Access,
) -> Result<Decision, String> {
    access_within_under(arena, region, access, &[])
}

/// Hypothesis-scoped variant — see `split_under`.
pub fn access_within_under(
    arena: &mut Arena,
    region: &Region,
    access: &Access,
    hypotheses: &[ANatCmp],
) -> Result<Decision, String> {
    if region.memory != access.memory {
        return Ok(Decision::False);
    }
    if !region.permissions.permits(access.required) {
        return Ok(Decision::False);
    }
    if access.must_be_initialized && !region.initialized && access.required.readable {
        return Ok(Decision::False);
    }
    // base(region) <= base(access)  ∧  end(access) <= end(region)
    let lower = ANatCmp::Le(region.base, access.base).decide_under(arena, hypotheses)?;
    if lower != Decision::True {
        return Ok(lower);
    }
    let access_end = arena.nat_add(access.base, access.length);
    let region_end = region.end(arena);
    ANatCmp::Le(access_end, region_end).decide_under(arena, hypotheses)
}

/// Disjointness of two regions.  Decidable exactly when one of the linear
/// end/base comparisons settles; otherwise `Unknown`.
pub fn disjoint(arena: &mut Arena, a: &Region, b: &Region) -> Result<Decision, String> {
    if a.memory != b.memory {
        return Ok(Decision::True);
    }
    // a.end <= b.base  ∨  b.end <= a.base
    for (x, y) in [(a, b), (b, a)] {
        let x_end = x.end(arena);
        if ANatCmp::Le(x_end, y.base).decide_under(arena, &[])? == Decision::True {
            return Ok(Decision::True);
        }
    }
    // Overlap is only positively decidable when both orders are refuted;
    // in the linear fragment with symbolic bases we report Unknown rather
    // than guessing.
    Ok(Decision::Unknown)
}

/// Split a region at `offset` bytes from its base, producing
/// `[base, base+offset)` and `[base+offset, base+length)`.  The split is
/// rejected unless `offset <= length` is decidable-true in the linear
/// fragment — invalid permission splits are a hard error, per B1.
pub fn split(
    arena: &mut Arena,
    region: &Region,
    offset: TermId,
) -> Result<(Region, Region), String> {
    split_under(arena, region, offset, &[])
}

/// Hypothesis-scoped split: obligations arising inside a loop carry the
/// invariant bounds as hypotheses (e.g. `i < n`), and the split legality
/// may depend on them.
pub fn split_under(
    arena: &mut Arena,
    region: &Region,
    offset: TermId,
    hypotheses: &[ANatCmp],
) -> Result<(Region, Region), String> {
    if arena.sort(offset) != Sort::Nat {
        return Err("split offset must be a natural".into());
    }
    if ANatCmp::Le(offset, region.length).decide_under(arena, hypotheses)? != Decision::True {
        return Err(format!(
            "split offset {} is not provably within region length {}",
            crate::arena_logic::display_render(arena, offset),
            crate::arena_logic::display_render(arena, region.length),
        ));
    }
    let lower = Region::new(
        arena,
        region.memory,
        region.base,
        offset,
        region.permissions,
        region.initialized,
    )?;
    let upper_base = arena.nat_add(region.base, offset);
    let upper_len = arena.nat_sub(region.length, offset);
    let upper = Region::new(
        arena,
        region.memory,
        upper_base,
        upper_len,
        region.permissions,
        region.initialized,
    )?;
    Ok((lower, upper))
}

/// Soundness property used by the checker and exercised in tests: a split
/// followed by length recombination is the identity, and the two halves are
/// disjoint with the upper starting exactly at the lower's end.
pub fn recombined_length_is_identity(
    arena: &mut Arena,
    region: &Region,
    offset: TermId,
    hypotheses: &[ANatCmp],
) -> Result<bool, String> {
    let (lower, upper) = split_under(arena, region, offset, hypotheses)?;
    let combined = arena.nat_add(lower.length, upper.length);
    ALinearForm::equal(arena, combined, region.length)
}

/// A set of regions asserted pairwise disjoint, the shape of a contract's
/// memory footprint.  Construction checks every pair; pairs that are not
/// decidable-true disjoint are rejected, so a `RegionSet` is a proof object
/// for its own disjointness invariant.
#[derive(Debug, Clone)]
pub struct RegionSet {
    pub regions: Vec<Region>,
}

impl RegionSet {
    pub fn new(arena: &mut Arena, regions: Vec<Region>) -> Result<Self, String> {
        for i in 0..regions.len() {
            for j in (i + 1)..regions.len() {
                match disjoint(arena, &regions[i], &regions[j])? {
                    Decision::True => {}
                    decision => {
                        return Err(format!(
                            "regions {} and {} are not provably disjoint ({decision:?}): \
                             cannot construct a sound footprint",
                            crate::arena_logic::display_render(arena, regions[i].base),
                            crate::arena_logic::display_render(arena, regions[j].base)
                        ));
                    }
                }
            }
        }
        Ok(Self { regions })
    }

    /// Check an access against every region: legal exactly when at least
    /// one region contains it.
    pub fn check_access(&self, arena: &mut Arena, access: &Access) -> Result<Decision, String> {
        self.check_access_under(arena, access, &[])
    }

    /// Hypothesis-scoped variant — see `split_under`.
    pub fn check_access_under(
        &self,
        arena: &mut Arena,
        access: &Access,
        hypotheses: &[ANatCmp],
    ) -> Result<Decision, String> {
        let mut unknown = false;
        for region in &self.regions {
            match access_within_under(arena, region, access, hypotheses)? {
                Decision::True => return Ok(Decision::True),
                Decision::Unknown => unknown = true,
                Decision::False => {}
            }
        }
        Ok(if unknown {
            Decision::Unknown
        } else {
            Decision::False
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Test-local construction arena: session isolation in miniature -
    /// every test owns its arena rather than sharing the thread-global
    /// one, which is exactly the discipline the verification-session
    /// design generalizes.
    fn nat_var(arena: &mut Arena, name: &'static str) -> TermId {
        arena.var(name, Sort::Nat)
    }

    fn sym_region(
        arena: &mut Arena,
        memory: &'static str,
        base: &'static str,
        len: TermId,
        perm: Permissions,
    ) -> Region {
        let base = nat_var(arena, base);
        Region::new(arena, memory, base, len, perm, true).unwrap()
    }

    #[test]
    fn access_within_symbolic_cursor() {
        let mut arena = Arena::new();
        // Region src[base, base+n); access one byte at base+i with i < n
        // is linear-arithmetic decidable: base <= base+i cancels base.
        let n = nat_var(&mut arena, "n");
        let i = nat_var(&mut arena, "i");
        let region = sym_region(&mut arena, "mem", "src", n, Permissions::READ);
        let src = nat_var(&mut arena, "src");
        let access_base = arena.nat_add(src, i);
        let access = Access {
            memory: "mem",
            base: access_base,
            length: arena.nat_lit(1),
            required: Permissions::READ,
            must_be_initialized: true,
        };
        // Lower bound decides true exactly; the upper bound needs the
        // hypothesis i + 1 <= n, which the linear fragment cannot decide
        // without it - soundly Unknown.
        let src2 = nat_var(&mut arena, "src");
        let base_i = arena.nat_add(src2, i);
        let one = arena.nat_lit(1);
        let lo_plus = arena.nat_add(base_i, one);
        let src3 = nat_var(&mut arena, "src");
        let hi = arena.nat_add(src3, n);
        let upper_only = ANatCmp::Le(lo_plus, hi);
        assert_eq!(
            upper_only.decide_under(&mut arena, &[]).unwrap(),
            Decision::Unknown
        );
        // With the loop invariant i < n as a hypothesis, the same check is
        // decidable through slack introduction - this is how obligations
        // will invoke it.
        let hypotheses = [ANatCmp::Lt(i, n)];
        assert_eq!(
            upper_only.decide_under(&mut arena, &hypotheses).unwrap(),
            Decision::True
        );
        // And the region access check itself is legal under the invariant.
        assert_eq!(
            access_within_under(&mut arena, &region, &access, &hypotheses).unwrap(),
            Decision::True
        );
    }

    #[test]
    fn invalid_split_is_rejected() {
        let mut arena = Arena::new();
        let n = nat_var(&mut arena, "n");
        let region = sym_region(&mut arena, "mem", "base", n, Permissions::READ_WRITE);
        // Splitting at n + 1 when the length is n must be a hard error.
        let n2 = nat_var(&mut arena, "n");
        let one = arena.nat_lit(1);
        let too_far = arena.nat_add(n2, one);
        let bad = split(&mut arena, &region, too_far);
        assert!(bad.is_err(), "oversized split must be rejected");
        // Splitting at exactly n is legal.
        let n3 = nat_var(&mut arena, "n");
        let good = split(&mut arena, &region, n3);
        assert!(good.is_ok(), "split at the full length is valid");
    }

    #[test]
    fn split_recombines_to_identity() {
        let mut arena = Arena::new();
        let n = nat_var(&mut arena, "n");
        let region = sym_region(&mut arena, "mem", "base", n, Permissions::READ);
        // k <= n does not hold unconditionally, so splitting at k requires
        // the hypothesis - exactly as loop-carried obligations do.
        let k = nat_var(&mut arena, "k");
        assert!(recombined_length_is_identity(&mut arena, &region, k, &[]).is_err());
        let k2 = nat_var(&mut arena, "k");
        let n2 = nat_var(&mut arena, "n");
        let hypotheses = [ANatCmp::Le(k2, n2)];
        let k3 = nat_var(&mut arena, "k");
        assert!(
            recombined_length_is_identity(&mut arena, &region, k3, &hypotheses).unwrap(),
            "split halves must sum to the original length"
        );
    }

    #[test]
    fn concrete_disjointness_and_overlap() {
        let mut arena = Arena::new();
        let z = arena.nat_lit(0);
        let s16 = arena.nat_lit(16);
        let a = Region::new(&arena, "mem", z, s16, Permissions::READ, true).unwrap();
        let b = Region::new(&arena, "mem", s16, s16, Permissions::WRITE, false).unwrap();
        assert_eq!(disjoint(&mut arena, &a, &b).unwrap(), Decision::True);
        let eight = arena.nat_lit(8);
        let c = Region::new(&arena, "mem", eight, s16, Permissions::READ, true).unwrap();
        assert_eq!(
            disjoint(&mut arena, &a, &c).unwrap(),
            Decision::Unknown,
            "concrete overlap in the linear fragment is conservatively Unknown, never wrongly disjoint"
        );
        // Different memory objects are disjoint by construction.
        let d = Region::new(&arena, "other", z, s16, Permissions::READ, true).unwrap();
        assert_eq!(disjoint(&mut arena, &a, &d).unwrap(), Decision::True);
    }

    #[test]
    fn region_set_rejects_overlap_and_checks_access() {
        let mut arena = Arena::new();
        let z = arena.nat_lit(0);
        let s64 = arena.nat_lit(64);
        let a = Region::new(&arena, "mem", z, s64, Permissions::READ, true).unwrap();
        let b = Region::new(&arena, "mem", s64, s64, Permissions::WRITE, false).unwrap();
        let set =
            RegionSet::new(&mut arena, vec![a, b]).expect("disjoint concrete regions form a set");
        let legal = Access {
            memory: "mem",
            base: arena.nat_lit(100),
            length: arena.nat_lit(4),
            required: Permissions::WRITE,
            must_be_initialized: false,
        };
        assert_eq!(
            set.check_access(&mut arena, &legal).unwrap(),
            Decision::True
        );
        let illegal = Access {
            memory: "mem",
            base: arena.nat_lit(126),
            length: arena.nat_lit(4),
            required: Permissions::WRITE,
            must_be_initialized: false,
        };
        assert_eq!(
            set.check_access(&mut arena, &illegal).unwrap(),
            Decision::False,
            "write past the end must be rejected"
        );
        // Reading the uninitialized output region is rejected when
        // initialization is required.
        let uninit_read = Access {
            memory: "mem",
            base: arena.nat_lit(64),
            length: arena.nat_lit(1),
            required: Permissions::READ,
            must_be_initialized: true,
        };
        assert_eq!(
            set.check_access(&mut arena, &uninit_read).unwrap(),
            Decision::False
        );
    }
}

// ---------------------------------------------------------------------------
// Transition surface - thread-global shims with the pre-conversion
// signatures.  Every argument is an already-constructed TermId, so the
// scoped borrow never nests inside caller-side construction.  These die
// one by one as the caller conversion campaign reaches each site, and
// the module conversion is complete when none remain.
// ---------------------------------------------------------------------------

impl Region {
    /// Transitional thread-global variant of `new` - see module docs.
    pub fn new_global(
        memory: &'static str,
        base: TermId,
        length: TermId,
        permissions: Permissions,
        initialized: bool,
    ) -> Result<Self, String> {
        crate::arena::with_global(|arena| {
            Self::new(arena, memory, base, length, permissions, initialized)
        })
    }

    /// Transitional thread-global variant of `end`.
    pub fn end_global(&self) -> TermId {
        crate::arena::with_global(|arena| self.end(arena))
    }
}

/// Transitional thread-global variant of `access_within`.
pub fn access_within_global(region: &Region, access: &Access) -> Result<Decision, String> {
    crate::arena::with_global(|arena| access_within(arena, region, access))
}

/// Transitional thread-global variant of `access_within_under`.
pub fn access_within_under_global(
    region: &Region,
    access: &Access,
    hypotheses: &[ANatCmp],
) -> Result<Decision, String> {
    crate::arena::with_global(|arena| access_within_under(arena, region, access, hypotheses))
}

/// Transitional thread-global variant of `disjoint`.
pub fn disjoint_global(a: &Region, b: &Region) -> Result<Decision, String> {
    crate::arena::with_global(|arena| disjoint(arena, a, b))
}

/// Transitional thread-global variant of `split`.
pub fn split_global(region: &Region, offset: TermId) -> Result<(Region, Region), String> {
    crate::arena::with_global(|arena| split(arena, region, offset))
}

/// Transitional thread-global variant of `split_under`.
pub fn split_under_global(
    region: &Region,
    offset: TermId,
    hypotheses: &[ANatCmp],
) -> Result<(Region, Region), String> {
    crate::arena::with_global(|arena| split_under(arena, region, offset, hypotheses))
}

/// Transitional thread-global variant of `recombined_length_is_identity`.
pub fn recombined_length_is_identity_global(
    region: &Region,
    offset: TermId,
    hypotheses: &[ANatCmp],
) -> Result<bool, String> {
    crate::arena::with_global(|arena| {
        recombined_length_is_identity(arena, region, offset, hypotheses)
    })
}

impl RegionSet {
    /// Transitional thread-global variant of `new`.
    pub fn new_global(regions: Vec<Region>) -> Result<Self, String> {
        crate::arena::with_global(|arena| Self::new(arena, regions))
    }

    /// Transitional thread-global variant of `check_access`.
    pub fn check_access_global(&self, access: &Access) -> Result<Decision, String> {
        crate::arena::with_global(|arena| self.check_access(arena, access))
    }

    /// Transitional thread-global variant of `check_access_under`.
    pub fn check_access_under_global(
        &self,
        access: &Access,
        hypotheses: &[ANatCmp],
    ) -> Result<Decision, String> {
        crate::arena::with_global(|arena| self.check_access_under(arena, access, hypotheses))
    }
}
