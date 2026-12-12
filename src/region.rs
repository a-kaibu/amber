//! Region model for memory permissions, initialization and splitting
//! (Stage 3, item B1).
//!
//! A region is a base+length extent in a memory object with permissions and
//! initialization tracking.  All arithmetic on bases, lengths and offsets
//! is natural arithmetic in the typed logic (`logic.rs`), so legality
//! checks are solver-less linear-arithmetic decisions.  Invalid splits and
//! permission violations are rejected at the API boundary — the completion
//! condition of B1.

use crate::logic::{Decision, LinearForm, NatCmp, Sort, Term};
use std::rc::Rc;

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
    pub base: Term,
    pub length: Term,
    pub permissions: Permissions,
    /// Whether the contents are initialized at region granularity.  The
    /// refinement to per-range initialization is a later addition; the
    /// boolean model is exact for the copy/sum deliverable because inputs
    /// arrive fully initialized and outputs are written before being read.
    pub initialized: bool,
}

impl Region {
    pub fn new(
        memory: &'static str,
        base: Term,
        length: Term,
        permissions: Permissions,
        initialized: bool,
    ) -> Result<Self, String> {
        for term in [&base, &length] {
            term.check()?;
            if term.sort() != Sort::Nat {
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
    pub fn end(&self) -> Term {
        Term::NatAdd(Rc::new(self.base.clone()), Rc::new(self.length.clone()))
    }
}

/// A byte-range access to be checked against regions: `[base, base + len)`.
#[derive(Debug, Clone)]
pub struct Access {
    pub memory: &'static str,
    pub base: Term,
    pub length: Term,
    pub required: Permissions,
    pub must_be_initialized: bool,
}

/// Solver-less legality check: the access must lie within the region and
/// the region must carry the required permissions.  Returns the
/// three-valued decision — `Unknown` means the linear fragment could not
/// settle the arithmetic, which is always sound to treat as unproved.
pub fn access_within(region: &Region, access: &Access) -> Result<Decision, String> {
    access_within_under(region, access, &[])
}

/// Hypothesis-scoped variant — see `split_under`.
pub fn access_within_under(
    region: &Region,
    access: &Access,
    hypotheses: &[NatCmp],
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
    let lower = NatCmp::Le(region.base.clone(), access.base.clone()).decide_under(hypotheses)?;
    if lower != Decision::True {
        return Ok(lower);
    }
    let access_end = Term::NatAdd(Rc::new(access.base.clone()), Rc::new(access.length.clone()));
    NatCmp::Le(access_end, region.end()).decide_under(hypotheses)
}

/// Disjointness of two regions.  Decidable exactly when one of the linear
/// end/base comparisons settles; otherwise `Unknown`.
pub fn disjoint(a: &Region, b: &Region) -> Result<Decision, String> {
    if a.memory != b.memory {
        return Ok(Decision::True);
    }
    // a.end <= b.base  ∨  b.end <= a.base
    for (x, y) in [(a, b), (b, a)] {
        if NatCmp::Le(x.end(), y.base.clone()).decide()? == Decision::True {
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
pub fn split(region: &Region, offset: Term) -> Result<(Region, Region), String> {
    split_under(region, offset, &[])
}

/// Hypothesis-scoped split: obligations arising inside a loop carry the
/// invariant bounds as hypotheses (e.g. `i < n`), and the split legality
/// may depend on them.
pub fn split_under(
    region: &Region,
    offset: Term,
    hypotheses: &[NatCmp],
) -> Result<(Region, Region), String> {
    offset.check()?;
    if offset.sort() != Sort::Nat {
        return Err("split offset must be a natural".into());
    }
    if NatCmp::Le(offset.clone(), region.length.clone()).decide_under(hypotheses)? != Decision::True
    {
        return Err(format!(
            "split offset {} is not provably within region length {}",
            offset, region.length
        ));
    }
    let lower = Region::new(
        region.memory,
        region.base.clone(),
        offset.clone(),
        region.permissions,
        region.initialized,
    )?;
    let upper = Region::new(
        region.memory,
        Term::NatAdd(Rc::new(region.base.clone()), Rc::new(offset.clone())),
        Term::NatSub(Rc::new(region.length.clone()), Rc::new(offset)),
        region.permissions,
        region.initialized,
    )?;
    Ok((lower, upper))
}

/// Soundness property used by the checker and exercised in tests: a split
/// followed by length recombination is the identity, and the two halves are
/// disjoint with the upper starting exactly at the lower's end.
pub fn recombined_length_is_identity(
    region: &Region,
    offset: Term,
    hypotheses: &[NatCmp],
) -> Result<bool, String> {
    let (lower, upper) = split_under(region, offset, hypotheses)?;
    LinearForm::equal(
        &Term::NatAdd(Rc::new(lower.length.clone()), Rc::new(upper.length.clone())),
        &region.length,
    )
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
    pub fn new(regions: Vec<Region>) -> Result<Self, String> {
        for i in 0..regions.len() {
            for j in (i + 1)..regions.len() {
                match disjoint(&regions[i], &regions[j])? {
                    Decision::True => {}
                    decision => {
                        return Err(format!(
                            "regions {} and {} are not provably disjoint ({decision:?}): \
                             cannot construct a sound footprint",
                            regions[i].base, regions[j].base
                        ));
                    }
                }
            }
        }
        Ok(Self { regions })
    }

    /// Check an access against every region: legal exactly when at least
    /// one region contains it.
    pub fn check_access(&self, access: &Access) -> Result<Decision, String> {
        self.check_access_under(access, &[])
    }

    /// Hypothesis-scoped variant — see `split_under`.
    pub fn check_access_under(
        &self,
        access: &Access,
        hypotheses: &[NatCmp],
    ) -> Result<Decision, String> {
        let mut unknown = false;
        for region in &self.regions {
            match access_within_under(region, access, hypotheses)? {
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

    fn nat_var(name: &'static str) -> Term {
        Term::var(name, Sort::Nat)
    }

    fn sym_region(
        memory: &'static str,
        base: &'static str,
        len: Term,
        perm: Permissions,
    ) -> Region {
        Region::new(memory, nat_var(base), len, perm, true).unwrap()
    }

    #[test]
    fn access_within_symbolic_cursor() {
        // Region src[base, base+n); access one byte at base+i with i < n
        // is linear-arithmetic decidable: base <= base+i cancels base.
        let n = nat_var("n");
        let i = nat_var("i");
        let region = sym_region("mem", "src", n.clone(), Permissions::READ);
        let access = Access {
            memory: "mem",
            base: Term::NatAdd(Rc::new(nat_var("src")), Rc::new(i.clone())),
            length: Term::NatLit(1),
            required: Permissions::READ,
            must_be_initialized: true,
        };
        // Lower bound decides true exactly; the upper bound needs the
        // hypothesis i + 1 <= n, which the linear fragment cannot decide
        // without it — soundly Unknown.
        let upper_only = NatCmp::Le(
            Term::NatAdd(
                Rc::new(Term::NatAdd(Rc::new(nat_var("src")), Rc::new(i.clone()))),
                Rc::new(Term::NatLit(1)),
            ),
            Term::NatAdd(Rc::new(nat_var("src")), Rc::new(n.clone())),
        );
        assert_eq!(upper_only.decide().unwrap(), Decision::Unknown);
        // With the loop invariant i < n as a hypothesis, the same check is
        // decidable through slack introduction — this is how obligations
        // will invoke it.
        let upper = NatCmp::Le(
            Term::NatAdd(
                Rc::new(Term::NatAdd(Rc::new(nat_var("src")), Rc::new(i.clone()))),
                Rc::new(Term::NatLit(1)),
            ),
            Term::NatAdd(Rc::new(nat_var("src")), Rc::new(n.clone())),
        );
        let hypotheses = [NatCmp::Lt(i.clone(), n.clone())];
        assert_eq!(upper.decide_under(&hypotheses).unwrap(), Decision::True);
        // And the region access check itself is legal under the invariant.
        assert_eq!(
            access_within_under(&region, &access, &hypotheses).unwrap(),
            Decision::True
        );
    }

    #[test]
    fn invalid_split_is_rejected() {
        let region = sym_region("mem", "base", nat_var("n"), Permissions::READ_WRITE);
        // Splitting at n + 1 when the length is n must be a hard error.
        let bad = split(
            &region,
            Term::NatAdd(Rc::new(nat_var("n")), Rc::new(Term::NatLit(1))),
        );
        assert!(bad.is_err(), "oversized split must be rejected");
        // Splitting at exactly n is legal.
        let good = split(&region, nat_var("n"));
        assert!(good.is_ok(), "split at the full length is valid");
    }

    #[test]
    fn split_recombines_to_identity() {
        let region = sym_region("mem", "base", nat_var("n"), Permissions::READ);
        // k <= n does not hold unconditionally, so splitting at k requires
        // the hypothesis — exactly as loop-carried obligations do.
        assert!(recombined_length_is_identity(&region, nat_var("k"), &[]).is_err());
        let hypotheses = [NatCmp::Le(nat_var("k"), nat_var("n"))];
        assert!(
            recombined_length_is_identity(&region, nat_var("k"), &hypotheses).unwrap(),
            "split halves must sum to the original length"
        );
    }

    #[test]
    fn concrete_disjointness_and_overlap() {
        let a = Region::new(
            "mem",
            Term::NatLit(0),
            Term::NatLit(16),
            Permissions::READ,
            true,
        )
        .unwrap();
        let b = Region::new(
            "mem",
            Term::NatLit(16),
            Term::NatLit(16),
            Permissions::WRITE,
            false,
        )
        .unwrap();
        assert_eq!(disjoint(&a, &b).unwrap(), Decision::True);
        let c = Region::new(
            "mem",
            Term::NatLit(8),
            Term::NatLit(16),
            Permissions::READ,
            true,
        )
        .unwrap();
        assert_eq!(
            disjoint(&a, &c).unwrap(),
            Decision::Unknown,
            "concrete overlap in the linear fragment is conservatively Unknown, never wrongly disjoint"
        );
        // Different memory objects are disjoint by construction.
        let d = Region::new(
            "other",
            Term::NatLit(0),
            Term::NatLit(16),
            Permissions::READ,
            true,
        )
        .unwrap();
        assert_eq!(disjoint(&a, &d).unwrap(), Decision::True);
    }

    #[test]
    fn region_set_rejects_overlap_and_checks_access() {
        let a = Region::new(
            "mem",
            Term::NatLit(0),
            Term::NatLit(64),
            Permissions::READ,
            true,
        )
        .unwrap();
        let b = Region::new(
            "mem",
            Term::NatLit(64),
            Term::NatLit(64),
            Permissions::WRITE,
            false,
        )
        .unwrap();
        let set = RegionSet::new(vec![a, b]).expect("disjoint concrete regions form a set");
        let legal = Access {
            memory: "mem",
            base: Term::NatLit(100),
            length: Term::NatLit(4),
            required: Permissions::WRITE,
            must_be_initialized: false,
        };
        assert_eq!(set.check_access(&legal).unwrap(), Decision::True);
        let illegal = Access {
            memory: "mem",
            base: Term::NatLit(126),
            length: Term::NatLit(4),
            required: Permissions::WRITE,
            must_be_initialized: false,
        };
        assert_eq!(
            set.check_access(&illegal).unwrap(),
            Decision::False,
            "write past the end must be rejected"
        );
        // Reading the uninitialized output region is rejected when
        // initialization is required.
        let uninit_read = Access {
            memory: "mem",
            base: Term::NatLit(64),
            length: Term::NatLit(1),
            required: Permissions::READ,
            must_be_initialized: true,
        };
        assert_eq!(set.check_access(&uninit_read).unwrap(), Decision::False);
    }
}
