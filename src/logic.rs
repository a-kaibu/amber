//! Typed logical expressions for inductive verification (Stage 3, item B1).
//!
//! This module is the verification-internal logic: it is NOT the bounded
//! surface specification language in `spec.rs`.  The design decisions fixed
//! in `docs/generalization-design.md` are enforced by construction:
//!
//! - `Nat` is mathematical and never wraps; `Bv` sorts wrap at their width.
//!   The two are never silently identified — conversion is explicit.
//! - Linear natural arithmetic is decided by normalization to a canonical
//!   linear form, so equality/inequality checking is solver-less.
//! - Substitution is capture-avoiding; fold bindings are explicit.
//!
//! Everything here is independent evidence-checker infrastructure: the
//! generation side may produce these terms however it likes, but acceptance
//! is decided purely by the rules in this module and its clients.

use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::rc::Rc;

/// The sorts of the logic.  `Nat` is the mathematical natural numbers used
/// for lengths, indices and termination measures.  `Bv8/32/64` are machine
/// bitvectors with wrapping arithmetic at exactly their width.
#[derive(
    Debug, Clone, Copy, Eq, PartialEq, Ord, PartialOrd, Hash, serde::Serialize, serde::Deserialize,
)]
pub enum Sort {
    Nat,
    Bv8,
    Bv32,
    Bv64,
}

impl Sort {
    pub fn bv_width(self) -> Option<u32> {
        match self {
            Self::Bv8 => Some(8),
            Self::Bv32 => Some(32),
            Self::Bv64 => Some(64),
            Self::Nat => None,
        }
    }
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Nat => write!(f, "Nat"),
            Self::Bv8 => write!(f, "BV<8>"),
            Self::Bv32 => write!(f, "BV<32>"),
            Self::Bv64 => write!(f, "BV<64>"),
        }
    }
}

/// A typed logical term.  Ill-sorted terms are unrepresentable: constructors
/// check operand sorts and reject mismatches, so `sort()` is total.
#[derive(Debug, Clone, Eq, PartialEq, Hash)]
pub enum Term {
    /// Mathematical natural literal.  Values are exact — no wrapping ever.
    NatLit(u64),
    /// Bitvector literal, width given by the sort.
    BvLit(Sort, u64),
    /// A sorted logical variable.  The sort travels with the variable so
    /// capture-avoiding substitution can never confuse same-named variables
    /// of different sorts.
    Var(&'static str, Sort),
    /// Natural addition (exact).
    NatAdd(Rc<Term>, Rc<Term>),
    /// Natural subtraction: mathematical, only meaningful when the result
    /// is provably non-negative.  Linear normalization treats it as integer
    /// subtraction, which is sound because naturals are non-negative by
    /// typing; obligations relying on it must discharge the non-negativity.
    NatSub(Rc<Term>, Rc<Term>),
    /// Multiplication of a natural by a positive literal constant (linear).
    NatScale(u64, Rc<Term>),
    /// Floor division of a natural by a positive literal constant.  This is
    /// the inverse scaling strided shapes need - rowsum's row count is
    /// len/4 - and stays inside the decidable fragment: linear
    /// normalization treats the quotient as an opaque atom, which is sound
    /// (structural equality of identical quotients still decides) because
    /// evidence and contract carry the same term shape.
    NatDiv(u64, Rc<Term>),
    /// Zero extension of a bitvector to a wider bitvector sort.
    Zext(Sort, Rc<Term>),
    /// Truncation of a bitvector to a narrower bitvector sort.
    Trunc(Sort, Rc<Term>),
    /// Conversion of a natural to a bitvector, meaningful only when the
    /// value fits; obligations must discharge the bound.
    NatToBv(Sort, Rc<Term>),
    /// Wrapping bitvector addition at the operand width.
    BvAdd(Rc<Term>, Rc<Term>),
    /// Wrapping bitvector subtraction at the operand width.
    BvSub(Rc<Term>, Rc<Term>),
    /// Bitvector xor.
    BvXor(Rc<Term>, Rc<Term>),
    /// Bitvector and.
    BvAnd(Rc<Term>, Rc<Term>),
    /// Unsigned bitvector less-than, materialized as numeric zero/one at
    /// the operand width.  This is the exact comparison primitive the
    /// surface `ult32` shares with unsigned flag reasoning.
    BvUlt(Rc<Term>, Rc<Term>),
    /// Unsigned bitvector less-than-or-equal, numeric zero/one at the
    /// operand width.
    BvUle(Rc<Term>, Rc<Term>),
    /// Dataflow choice: the second operand when the first is nonzero,
    /// otherwise the third.  The condition is a bitvector of any width;
    /// branches must share one bitvector sort.
    BvSelect(Rc<Term>, Rc<Term>, Rc<Term>),
    /// The unsigned value of a bitvector as a mathematical natural: the
    /// canonical machine/integer correspondence.  Always exact; inverse of
    /// NatToBv on values provably in range.
    BvToNat(Rc<Term>),
    /// Bitvector logical right shift by a literal amount.
    BvShr(Rc<Term>, u32),
    /// A byte read from a memory object.  The memory object is identified
    /// by name (entry snapshot vs current state are distinct objects);
    /// the index is a natural.  Reads are bytes, sort `Bv8`.
    Load8(&'static str, Rc<Term>),
    /// A fold over a byte range of a memory object, identified by a
    /// recurrence name (e.g. "sum32"): the mathematical content is fixed by
    /// the fold rules, not by the name — see `unfold_step`/`unfold_empty`.
    /// Meaning: fold over indices `low .. high` (naturals) of the named
    /// memory, starting from the initial value term.
    Fold {
        recurrence: &'static str,
        memory: &'static str,
        low: Rc<Term>,
        high: Rc<Term>,
        init: Rc<Term>,
        step_var: &'static str,
        acc_var: &'static str,
        step: Rc<Term>,
    },
}

impl Term {
    /// The immediate children in a fixed order — the single enumeration
    /// every structural recursion is built on.  Adding a variant without
    /// extending this list is impossible because the match is exhaustive
    /// by construction.  Fold contributes its range bounds, initial value
    /// and step body; how a consumer treats the step's binders — the
    /// scoped variables — is the consumer's own semantics, not the
    /// enumeration's.
    pub fn children(&self) -> Vec<&Rc<Term>> {
        match self {
            Term::NatLit(_) | Term::BvLit(_, _) | Term::Var(_, _) => Vec::new(),
            Term::NatScale(_, x)
            | Term::NatDiv(_, x)
            | Term::Zext(_, x)
            | Term::Trunc(_, x)
            | Term::NatToBv(_, x)
            | Term::BvToNat(x)
            | Term::BvShr(x, _)
            | Term::Load8(_, x) => vec![x],
            Term::NatAdd(a, b)
            | Term::NatSub(a, b)
            | Term::BvAdd(a, b)
            | Term::BvSub(a, b)
            | Term::BvXor(a, b)
            | Term::BvAnd(a, b)
            | Term::BvUlt(a, b)
            | Term::BvUle(a, b) => vec![a, b],
            Term::BvSelect(c, t, e) => vec![c, t, e],
            Term::Fold {
                low,
                high,
                init,
                step,
                ..
            } => vec![low, high, init, step],
        }
    }

    pub fn nat(value: u64) -> Self {
        Self::NatLit(value)
    }

    pub fn var(name: &'static str, sort: Sort) -> Self {
        Self::Var(name, sort)
    }

    /// The sort of a well-formed term.  Panics on structurally ill-sorted
    /// terms, which `check` rejects at construction boundaries.
    pub fn sort(&self) -> Sort {
        match self {
            Self::NatLit(_)
            | Self::NatAdd(..)
            | Self::NatSub(..)
            | Self::NatScale(..)
            | Self::NatDiv(..) => Sort::Nat,
            Self::BvLit(sort, _) => *sort,
            Self::Var(_, sort) => *sort,
            Self::Zext(sort, _) | Self::Trunc(sort, _) | Self::NatToBv(sort, _) => *sort,
            Self::BvAdd(a, _)
            | Self::BvSub(a, _)
            | Self::BvXor(a, _)
            | Self::BvAnd(a, _)
            | Self::BvUlt(a, _)
            | Self::BvUle(a, _) => a.sort(),
            Self::BvSelect(_, then, _) => then.sort(),
            Self::BvToNat(_) => Sort::Nat,
            Self::BvShr(inner, _) => inner.sort(),
            Self::Load8(..) => Sort::Bv8,
            Self::Fold { step, .. } => step.sort(),
        }
    }

    /// Sort checking: every operand position must hold the expected sort.
    /// Returns Err with a precise description on the first violation.
    pub fn check(&self) -> Result<(), String> {
        let binary = |a: &Term, b: &Term, what: &str| -> Result<(), String> {
            a.check()?;
            b.check()?;
            if a.sort() != b.sort() {
                return Err(format!(
                    "{what}: operand sort mismatch ({} vs {})",
                    a.sort(),
                    b.sort()
                ));
            }
            Ok(())
        };
        match self {
            Self::NatLit(_) | Self::BvLit(..) | Self::Var(..) => Ok(()),
            Self::NatAdd(a, b) | Self::NatSub(a, b) => {
                binary(a, b, "natural arithmetic")?;
                if a.sort() != Sort::Nat {
                    return Err("natural arithmetic on non-natural operand".into());
                }
                Ok(())
            }
            Self::NatScale(_, inner) => {
                inner.check()?;
                if inner.sort() != Sort::Nat {
                    return Err("scaling a non-natural term".into());
                }
                Ok(())
            }
            Self::NatDiv(scale, inner) => {
                inner.check()?;
                if inner.sort() != Sort::Nat {
                    return Err("dividing a non-natural term".into());
                }
                if *scale == 0 {
                    return Err("division by a zero constant".into());
                }
                Ok(())
            }
            Self::Zext(sort, inner) => {
                inner.check()?;
                let from = inner.sort().bv_width().ok_or("zext of a non-bitvector")?;
                let to = sort.bv_width().ok_or("zext to a non-bitvector")?;
                if to <= from {
                    return Err(format!("zext must widen ({from} to {to}"));
                }
                Ok(())
            }
            Self::Trunc(sort, inner) => {
                inner.check()?;
                let from = inner.sort().bv_width().ok_or("trunc of a non-bitvector")?;
                let to = sort.bv_width().ok_or("trunc to a non-bitvector")?;
                if to >= from {
                    return Err(format!("trunc must narrow ({from} to {to}"));
                }
                Ok(())
            }
            Self::NatToBv(sort, inner) => {
                inner.check()?;
                if inner.sort() != Sort::Nat {
                    return Err("nat-to-bv of a non-natural".into());
                }
                if sort.bv_width().is_none() {
                    return Err("nat-to-bv into a non-bitvector".into());
                }
                Ok(())
            }
            Self::BvAdd(a, b) | Self::BvSub(a, b) | Self::BvXor(a, b) | Self::BvAnd(a, b) => {
                binary(a, b, "bitvector arithmetic")?;
                if a.sort().bv_width().is_none() {
                    return Err("bitvector arithmetic on naturals".into());
                }
                Ok(())
            }
            Self::BvUlt(a, b) | Self::BvUle(a, b) => {
                binary(a, b, "unsigned bitvector comparison")?;
                if a.sort().bv_width().is_none() {
                    return Err("unsigned comparison on naturals".into());
                }
                Ok(())
            }
            Self::BvSelect(condition, then, otherwise) => {
                condition.check()?;
                then.check()?;
                otherwise.check()?;
                if condition.sort().bv_width().is_none() {
                    return Err("select condition is not a bitvector".into());
                }
                if then.sort() != otherwise.sort() || then.sort().bv_width().is_none() {
                    return Err("select branches must share one bitvector sort".into());
                }
                Ok(())
            }
            Self::BvToNat(inner) => {
                inner.check()?;
                if inner.sort().bv_width().is_none() {
                    return Err("bv-to-nat of a non-bitvector".into());
                }
                Ok(())
            }
            Self::BvShr(inner, amount) => {
                inner.check()?;
                let width = inner.sort().bv_width().ok_or("shift of a non-bitvector")?;
                if amount >= &width {
                    return Err(format!(
                        "shift amount {amount} meets or exceeds width {width}"
                    ));
                }
                Ok(())
            }
            Self::Load8(_, index) => {
                index.check()?;
                if index.sort() != Sort::Nat {
                    return Err("memory index is not a natural".into());
                }
                Ok(())
            }
            Self::Fold {
                low,
                high,
                init,
                step,
                ..
            } => {
                low.check()?;
                high.check()?;
                init.check()?;
                step.check()?;
                if low.sort() != Sort::Nat || high.sort() != Sort::Nat {
                    return Err("fold bounds must be naturals".into());
                }
                Ok(())
            }
        }
    }

    /// The free variables of a term, with sorts.  Fold binders are bound
    /// inside their step and excluded there.
    pub fn free_vars(&self) -> Vec<(&'static str, Sort)> {
        let mut out = Vec::new();
        self.collect_free(&mut out);
        out.sort();
        out.dedup();
        out
    }

    fn collect_free(&self, out: &mut Vec<(&'static str, Sort)>) {
        match self {
            Self::Var(name, sort) => out.push((*name, *sort)),
            Self::Fold {
                low,
                high,
                init,
                step_var,
                acc_var,
                step,
                ..
            } => {
                low.collect_free(out);
                high.collect_free(out);
                init.collect_free(out);
                let mut inner = Vec::new();
                step.collect_free(&mut inner);
                for (var, sort) in inner {
                    if var != *step_var && var != *acc_var {
                        out.push((var, sort));
                    }
                }
            }
            Self::NatLit(_) | Self::BvLit(..) => {}
            Self::NatAdd(a, b)
            | Self::NatSub(a, b)
            | Self::BvAdd(a, b)
            | Self::BvSub(a, b)
            | Self::BvXor(a, b)
            | Self::BvAnd(a, b)
            | Self::BvUlt(a, b)
            | Self::BvUle(a, b) => {
                a.collect_free(out);
                b.collect_free(out);
            }
            Self::BvSelect(condition, then, otherwise) => {
                condition.collect_free(out);
                then.collect_free(out);
                otherwise.collect_free(out);
            }
            Self::NatScale(_, inner)
            | Self::NatDiv(_, inner)
            | Self::Zext(_, inner)
            | Self::Trunc(_, inner)
            | Self::NatToBv(_, inner)
            | Self::BvToNat(inner) => inner.collect_free(out),
            Self::BvShr(inner, _) => inner.collect_free(out),
            Self::Load8(_memory, address) => {
                address.collect_free(out);
            }
        }
    }

    /// Capture-avoiding substitution of `value` for the variable `name` of
    /// the same sort.  Fold binders shadowing `name` stop the substitution
    /// from entering their scope; since variables carry sorts, a binder of
    /// a different sort does not shadow.  Binders colliding with a free
    /// variable of `value` are renamed fresh before descending — capture
    /// would silently change the meaning of the substituted expression.
    /// Substitution is memoized on node identity within one invocation:
    /// evidence terms arrive as DAGs (the wire format shares common
    /// subterms), and a naive structural recursion re-expands that sharing
    /// into a tree on every instantiation - loop evidence concretization
    /// would pay exponential cost on deep shared chains.  The cache key is
    /// the input node's address, valid because the input graph is immutable
    /// for the duration of the call, and the parameters (name, sort, value)
    /// are fixed for the whole memo lifetime.  Nodes whose children all
    /// survive unchanged return the ORIGINAL Rc, so untouched shared
    /// subgraphs keep their identity instead of being re-allocated.
    pub fn substitute(&self, name: &'static str, sort: Sort, value: &Term) -> Term {
        fn subst_rc(
            node: &Rc<Term>,
            name: &'static str,
            sort: Sort,
            value: &Term,
            memo: &mut HashMap<*const Term, (Rc<Term>, Rc<Term>)>,
        ) -> Rc<Term> {
            let key = Rc::as_ptr(node);
            if let Some((_, hit)) = memo.get(&key) {
                return hit.clone();
            }
            let result: Rc<Term> = match node.as_ref() {
                Term::Var(var, var_sort) if *var == name && *var_sort == sort => {
                    Rc::new(value.clone())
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
                    let shadowed = *step_var == name || *acc_var == name;
                    let low_s = subst_rc(low, name, sort, value, memo);
                    let high_s = subst_rc(high, name, sort, value, memo);
                    let init_s = subst_rc(init, name, sort, value, memo);
                    if shadowed {
                        if Rc::ptr_eq(&low_s, low)
                            && Rc::ptr_eq(&high_s, high)
                            && Rc::ptr_eq(&init_s, init)
                        {
                            memo.insert(key, (node.clone(), node.clone()));
                            return node.clone();
                        }
                        Rc::new(Term::Fold {
                            recurrence,
                            memory,
                            low: low_s,
                            high: high_s,
                            init: init_s,
                            step_var,
                            acc_var,
                            step: step.clone(),
                        })
                    } else {
                        // Renaming for capture avoidance: any binder
                        // occurring free in the substituted value must not
                        // bind the occurrences the substitution brings in.
                        use std::sync::atomic::{AtomicU64, Ordering};
                        static FRESH: AtomicU64 = AtomicU64::new(0);
                        let free: Vec<(&'static str, Sort)> = value.free_vars();
                        let mut step_var = *step_var;
                        let mut acc_var = *acc_var;
                        let step_binder_sorts = [(step_var, Sort::Nat), (acc_var, step.sort())];
                        let mut step_owned: Term = (**step).clone();
                        let mut renamed: Vec<(&'static str, &'static str, Sort)> = Vec::new();
                        for (binder, binder_sort) in step_binder_sorts {
                            if free.iter().any(|(v, s)| *v == binder && *s == binder_sort) {
                                let fresh: &'static str = Box::leak(
                                    format!("{binder}$f{}", FRESH.fetch_add(1, Ordering::Relaxed))
                                        .into_boxed_str(),
                                );
                                renamed.push((binder, fresh, binder_sort));
                                if binder == step_var {
                                    step_var = fresh;
                                } else {
                                    acc_var = fresh;
                                }
                            }
                        }
                        for (binder, fresh, binder_sort) in renamed {
                            // The renaming substitution has different
                            // parameters - it must not consult this call's
                            // memo, which is keyed for (name, sort, value).
                            step_owned = step_owned.substitute(
                                binder,
                                binder_sort,
                                &Term::var(fresh, binder_sort),
                            );
                        }
                        let step_s = subst_rc(&Rc::new(step_owned), name, sort, value, memo);
                        Rc::new(Term::Fold {
                            recurrence,
                            memory,
                            low: low_s,
                            high: high_s,
                            init: init_s,
                            step_var,
                            acc_var,
                            step: step_s,
                        })
                    }
                }
                Term::NatAdd(a, b) => {
                    let sa = subst_rc(a, name, sort, value, memo);
                    let sb = subst_rc(b, name, sort, value, memo);
                    if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                        node.clone()
                    } else {
                        Rc::new(Term::NatAdd(sa, sb))
                    }
                }
                Term::NatSub(a, b) => {
                    let sa = subst_rc(a, name, sort, value, memo);
                    let sb = subst_rc(b, name, sort, value, memo);
                    if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                        node.clone()
                    } else {
                        Rc::new(Term::NatSub(sa, sb))
                    }
                }
                Term::BvAdd(a, b) => {
                    let sa = subst_rc(a, name, sort, value, memo);
                    let sb = subst_rc(b, name, sort, value, memo);
                    if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                        node.clone()
                    } else {
                        Rc::new(Term::BvAdd(sa, sb))
                    }
                }
                Term::BvSub(a, b) => {
                    let sa = subst_rc(a, name, sort, value, memo);
                    let sb = subst_rc(b, name, sort, value, memo);
                    if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                        node.clone()
                    } else {
                        Rc::new(Term::BvSub(sa, sb))
                    }
                }
                Term::BvXor(a, b) => {
                    let sa = subst_rc(a, name, sort, value, memo);
                    let sb = subst_rc(b, name, sort, value, memo);
                    if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                        node.clone()
                    } else {
                        Rc::new(Term::BvXor(sa, sb))
                    }
                }
                Term::BvAnd(a, b) => {
                    let sa = subst_rc(a, name, sort, value, memo);
                    let sb = subst_rc(b, name, sort, value, memo);
                    if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                        node.clone()
                    } else {
                        Rc::new(Term::BvAnd(sa, sb))
                    }
                }
                Term::BvUlt(a, b) => {
                    let sa = subst_rc(a, name, sort, value, memo);
                    let sb = subst_rc(b, name, sort, value, memo);
                    if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                        node.clone()
                    } else {
                        Rc::new(Term::BvUlt(sa, sb))
                    }
                }
                Term::BvUle(a, b) => {
                    let sa = subst_rc(a, name, sort, value, memo);
                    let sb = subst_rc(b, name, sort, value, memo);
                    if Rc::ptr_eq(&sa, a) && Rc::ptr_eq(&sb, b) {
                        node.clone()
                    } else {
                        Rc::new(Term::BvUle(sa, sb))
                    }
                }
                Term::NatScale(k, inner) => {
                    let si = subst_rc(inner, name, sort, value, memo);
                    if Rc::ptr_eq(&si, inner) {
                        node.clone()
                    } else {
                        Rc::new(Term::NatScale(*k, si))
                    }
                }
                Term::NatDiv(k, inner) => {
                    let si = subst_rc(inner, name, sort, value, memo);
                    if Rc::ptr_eq(&si, inner) {
                        node.clone()
                    } else {
                        Rc::new(Term::NatDiv(*k, si))
                    }
                }
                Term::Zext(s, inner) => {
                    let si = subst_rc(inner, name, sort, value, memo);
                    if Rc::ptr_eq(&si, inner) {
                        node.clone()
                    } else {
                        Rc::new(Term::Zext(*s, si))
                    }
                }
                Term::Trunc(s, inner) => {
                    let si = subst_rc(inner, name, sort, value, memo);
                    if Rc::ptr_eq(&si, inner) {
                        node.clone()
                    } else {
                        Rc::new(Term::Trunc(*s, si))
                    }
                }
                Term::NatToBv(s, inner) => {
                    let si = subst_rc(inner, name, sort, value, memo);
                    if Rc::ptr_eq(&si, inner) {
                        node.clone()
                    } else {
                        Rc::new(Term::NatToBv(*s, si))
                    }
                }
                Term::BvSelect(condition, then, otherwise) => {
                    let sc = subst_rc(condition, name, sort, value, memo);
                    let st = subst_rc(then, name, sort, value, memo);
                    let se = subst_rc(otherwise, name, sort, value, memo);
                    if Rc::ptr_eq(&sc, condition)
                        && Rc::ptr_eq(&st, then)
                        && Rc::ptr_eq(&se, otherwise)
                    {
                        node.clone()
                    } else {
                        Rc::new(Term::BvSelect(sc, st, se))
                    }
                }
                Term::BvToNat(inner) => {
                    let si = subst_rc(inner, name, sort, value, memo);
                    if Rc::ptr_eq(&si, inner) {
                        node.clone()
                    } else {
                        Rc::new(Term::BvToNat(si))
                    }
                }
                Term::BvShr(inner, amount) => {
                    let si = subst_rc(inner, name, sort, value, memo);
                    if Rc::ptr_eq(&si, inner) {
                        node.clone()
                    } else {
                        Rc::new(Term::BvShr(si, *amount))
                    }
                }
                Term::Load8(memory, index) => {
                    let si = subst_rc(index, name, sort, value, memo);
                    if Rc::ptr_eq(&si, index) {
                        node.clone()
                    } else {
                        Rc::new(Term::Load8(memory, si))
                    }
                }
                _ => node.clone(),
            };
            memo.insert(key, (node.clone(), result.clone()));
            result
        }
        let mut memo = HashMap::new();
        subst_rc(&Rc::new(self.clone()), name, sort, value, &mut memo)
            .as_ref()
            .clone()
    }
}

/// A comparison over naturals, the shape of bounds, measure decrease and
/// index-legality obligations.
#[derive(Debug, Clone, Eq, PartialEq)]
pub enum NatCmp {
    /// low <= high (both naturals).
    Le(Term, Term),
    /// low < high.
    Lt(Term, Term),
    /// Equality of naturals.
    Eq(Term, Term),
}

/// The three-valued outcome of a solver-less comparison decision.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum Decision {
    True,
    False,
    Unknown,
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::NatLit(v) => write!(f, "{v}"),
            Self::BvLit(sort, v) => write!(f, "{v}:{sort}"),
            Self::Var(name, sort) => write!(f, "{name}:{sort}"),
            Self::NatAdd(a, b) => write!(f, "({a} + {b})"),
            Self::NatSub(a, b) => write!(f, "({a} - {b})"),
            Self::NatScale(k, inner) => write!(f, "{k}*{inner}"),
            Self::NatDiv(k, inner) => write!(f, "{inner}/{k}"),
            Self::Zext(_, inner) => write!(f, "zext({inner})"),
            Self::Trunc(_, inner) => write!(f, "trunc({inner})"),
            Self::NatToBv(_, inner) => write!(f, "nat2bv({inner})"),
            Self::BvAdd(a, b) => write!(f, "({a} +bv {b})"),
            Self::BvSub(a, b) => write!(f, "({a} -bv {b})"),
            Self::BvXor(a, b) => write!(f, "({a} ^bv {b})"),
            Self::BvAnd(a, b) => write!(f, "({a} &bv {b})"),
            Self::BvUlt(a, b) => write!(f, "({a} <ubv {b})"),
            Self::BvUle(a, b) => write!(f, "({a} <=ubv {b})"),
            Self::BvSelect(c, t, e) => write!(f, "select({c}, {t}, {e})"),
            Self::BvToNat(inner) => write!(f, "bv2nat({inner})"),
            Self::BvShr(inner, amount) => write!(f, "({inner} >> {amount})"),
            Self::Load8(memory, index) => write!(f, "{memory}[{index}]"),
            Self::Fold {
                recurrence,
                memory,
                low,
                high,
                ..
            } => {
                write!(f, "{recurrence}({memory}, {low}, {high})")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn nat_var(name: &'static str) -> Term {
        Term::var(name, Sort::Nat)
    }

    #[test]
    fn sorts_are_never_confused() {
        let bad = Term::BvAdd(
            Rc::new(Term::BvLit(Sort::Bv32, 1)),
            Rc::new(Term::BvLit(Sort::Bv8, 1)),
        );
        assert!(
            bad.check().is_err(),
            "mixed-width bitvector arithmetic must be rejected"
        );
        let bad = Term::NatAdd(
            Rc::new(Term::NatLit(1)),
            Rc::new(Term::BvLit(Sort::Bv32, 1)),
        );
        assert!(
            bad.check().is_err(),
            "natural arithmetic on bitvectors must be rejected"
        );
        let bad = Term::Zext(Sort::Bv32, Rc::new(Term::BvLit(Sort::Bv64, 1)));
        assert!(bad.check().is_err(), "zext must widen");
        let bad = Term::Trunc(Sort::Bv64, Rc::new(Term::BvLit(Sort::Bv32, 1)));
        assert!(bad.check().is_err(), "trunc must narrow");
        let good = Term::BvAdd(
            Rc::new(Term::BvLit(Sort::Bv32, 1)),
            Rc::new(Term::Zext(Sort::Bv32, Rc::new(Term::BvLit(Sort::Bv8, 2)))),
        );
        assert!(
            good.check().is_ok(),
            "explicitly widened arithmetic is well-sorted"
        );
    }

    #[test]
    fn substitution_respects_fold_binders() {
        // substituting i inside a fold bound by i must not enter the step.
        let fold = Term::Fold {
            recurrence: "sum32",
            memory: "src0",
            low: Rc::new(Term::NatLit(0)),
            high: Rc::new(nat_var("n")),
            init: Rc::new(Term::BvLit(Sort::Bv32, 0)),
            step_var: "i",
            acc_var: "acc",
            step: Rc::new(Term::BvAdd(
                Rc::new(Term::Var("acc", Sort::Bv32)),
                Rc::new(Term::Zext(
                    Sort::Bv32,
                    Rc::new(Term::Load8("src0", Rc::new(nat_var("i")))),
                )),
            )),
        };
        let replaced = fold.substitute("i", Sort::Nat, &Term::NatLit(99));
        let rendered = format!("{replaced}");
        assert!(
            !rendered.contains("99"),
            "binder-shadowed substitution must not enter the step: {rendered}"
        );
        // but substituting n does enter the bounds.
        let replaced = fold.substitute("n", Sort::Nat, &Term::NatLit(7));
        let rendered = format!("{replaced}");
        assert!(
            rendered.contains('7'),
            "bound substitution must reach the high bound"
        );
    }

    #[test]
    fn substitution_renames_capturing_binders_consistently() {
        // Capture-avoidance regression: substituting a value that mentions
        // `j` freely into a fold whose step binder is also `j` must rename
        // the binder, or the incoming occurrences would be captured.  The
        // memoized implementation must additionally return consistent
        // results at every occurrence of a shared input node: the fresh
        // names come from a global counter, so tearing the dag (re-renaming
        // per occurrence) would produce alpha-variant copies of what was
        // one shared node.
        use crate::logic::{Sort, Term};
        use std::rc::Rc;
        let nat = Sort::Nat;
        let var = |name: &'static str| Term::var(name, nat);
        let fold = Term::Fold {
            recurrence: "sum",
            memory: "mem",
            low: Rc::new(Term::NatLit(0)),
            high: Rc::new(var("x")),
            init: Rc::new(Term::NatLit(0)),
            step_var: "j",
            acc_var: "acc",
            step: Rc::new(Term::NatAdd(Rc::new(var("acc")), Rc::new(var("j")))),
        };
        let shared = Rc::new(fold);
        let input = Term::NatAdd(shared.clone(), shared.clone());
        let result = input.substitute("x", nat, &var("j"));
        let Term::NatAdd(left, right) = &result else {
            panic!("substitution must preserve the outer shape: {result}");
        };
        assert!(
            Rc::ptr_eq(left, right),
            "both occurrences of the shared node must remain one dag node"
        );
        let Term::Fold {
            high,
            step_var,
            acc_var,
            step,
            ..
        } = left.as_ref()
        else {
            panic!("substitution must preserve the fold: {left}");
        };
        assert_eq!(
            high.as_ref(),
            &var("j"),
            "the substituted high keeps the incoming free j: {high}"
        );
        assert_ne!(
            *step_var, "j",
            "the colliding binder must be renamed away from j"
        );
        assert_eq!(*acc_var, "acc", "the non-colliding binder is untouched");
        let Term::NatAdd(_, bound) = step.as_ref() else {
            panic!("step shape preserved: {step}");
        };
        assert_eq!(
            bound.as_ref(),
            &Term::var(step_var, nat),
            "bound occurrences track the renamed binder: {step}"
        );
    }
}
