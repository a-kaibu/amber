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

/// A normalized linear natural-arithmetic form: constant plus a linear
/// combination of atoms (non-arithmetic subterms) with integer coefficients.
/// Naturals are non-negative by typing, so deciding equality over this form
/// is exact for the linear fragment.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct LinearForm {
    pub constant: i128,
    /// Atom key is the canonical rendering of the opaque subterm (fully
    /// parenthesized and sort-annotated, so distinct structures render
    /// distinctly); coefficients are exact integers.
    pub coefficients: BTreeMap<String, i128>,
}

impl LinearForm {
    fn zero() -> Self {
        Self {
            constant: 0,
            coefficients: BTreeMap::new(),
        }
    }

    /// Identity key for a nonlinear residue.  Plain variables keep the
    /// readable `name:Sort` shape the substitution machinery recognizes;
    /// every other term keys on its full typed structure (Debug covers
    /// every constructor field, conversion widths included) — display
    /// strings omit widths and collapse distinct terms into one atom.
    fn atom_key(term: &Term) -> String {
        match term {
            Term::Var(..) => term.to_string(),
            other => format!("{other:?}"),
        }
    }

    fn atom(term: &Term) -> Self {
        let mut form = Self::zero();
        form.coefficients.insert(Self::atom_key(term), 1);
        form
    }

    /// Checked addition: returns false when any coefficient or the
    /// constant overflows i128.  Overflow can never be tolerated
    /// silently — evidence terms are adversarial input, and a wrapped
    /// coefficient would make the arithmetic simply wrong.  Every caller
    /// treats false as "no information", the sound direction.
    pub fn add(&mut self, other: &LinearForm) -> bool {
        let mut exact = true;
        match self.constant.checked_add(other.constant) {
            Some(value) => self.constant = value,
            None => exact = false,
        }
        for (atom, coefficient) in &other.coefficients {
            let entry = self.coefficients.entry(atom.clone()).or_insert(0);
            match entry.checked_add(*coefficient) {
                Some(value) => *entry = value,
                None => exact = false,
            }
        }
        self.coefficients.retain(|_, c| *c != 0);
        exact
    }

    /// Checked scaling, same overflow discipline as `add`.
    pub fn scale(&mut self, factor: i128) -> bool {
        let mut exact = true;
        match self.constant.checked_mul(factor) {
            Some(value) => self.constant = value,
            None => exact = false,
        }
        for coefficient in self.coefficients.values_mut() {
            match coefficient.checked_mul(factor) {
                Some(value) => *coefficient = value,
                None => exact = false,
            }
        }
        self.coefficients.retain(|_, c| *c != 0);
        exact
    }

    /// Normalize a natural-sorted term into linear form; non-linear residue
    /// (e.g. folds, loads, conversions) becomes an atom.
    pub fn of(term: &Term) -> Result<LinearForm, String> {
        if term.sort() != Sort::Nat {
            return Err(format!(
                "linear form of a non-natural (sort {})",
                term.sort()
            ));
        }
        Ok(match term {
            Term::NatLit(value) => LinearForm {
                constant: i128::from(*value),
                coefficients: BTreeMap::new(),
            },
            Term::NatAdd(a, b) => {
                let mut form = Self::of(a)?;
                if !form.add(&Self::of(b)?) {
                    return Err("linear form overflow in addition".to_string());
                }
                form
            }
            Term::NatSub(a, b) => {
                let mut form = Self::of(a)?;
                let mut neg = Self::of(b)?;
                if !neg.scale(-1) || !form.add(&neg) {
                    return Err("linear form overflow in subtraction".to_string());
                }
                form
            }
            Term::NatScale(k, inner) => {
                let mut form = Self::of(inner)?;
                if !form.scale(i128::from(*k)) {
                    return Err("linear form overflow in scaling".to_string());
                }
                form
            }
            other => LinearForm::atom(other),
        })
    }

    /// Decides equality of two natural terms in the linear fragment:
    /// normalize the difference and check it is identically zero.
    /// This raw normalization treats subtraction linearly; callers needing
    /// a semantic answer must go through `NatCmp::decide_under`, which
    /// discharges every subtraction non-negativity guard first.
    pub fn equal(a: &Term, b: &Term) -> Result<bool, String> {
        let mut difference = Self::of(a)?;
        let mut neg = Self::of(b)?;
        if !neg.scale(-1) || !difference.add(&neg) {
            return Ok(false);
        }
        Ok(difference.constant == 0 && difference.coefficients.is_empty())
    }
}

/// Collect the natural-sorted opaque atoms of a linearizable term, keyed
/// exactly as `LinearForm` keys them.  NatDiv is deliberately opaque here,
/// matching the decision fragment; arithmetic nodes are decomposed.
fn collect_linear_atoms(term: &Term, atoms: &mut BTreeMap<String, Term>) {
    match term {
        Term::NatAdd(a, b) | Term::NatSub(a, b) => {
            collect_linear_atoms(a, atoms);
            collect_linear_atoms(b, atoms);
        }
        Term::NatScale(_, inner) => collect_linear_atoms(inner, atoms),
        Term::NatLit(_) => {}
        other if other.sort() == Sort::Nat => {
            atoms.insert(LinearForm::atom_key(other), other.clone());
        }
        _ => {}
    }
}

/// Rebuild a canonical natural term from a linear form.  Positive and
/// negative contributions are grouped into one subtraction, which is the
/// canonical shape the guarded equality check below either validates or
/// rejects.  None means a coefficient or constant is outside the exactly
/// representable natural range.
fn rebuild_linear_form(form: &LinearForm, atoms: &BTreeMap<String, Term>) -> Option<Term> {
    let scaled = |atom: &Term, coefficient: i128| -> Option<Term> {
        if coefficient == 1 {
            Some(atom.clone())
        } else {
            let magnitude = u64::try_from(coefficient).ok()?;
            Some(Term::NatScale(magnitude, Rc::new(atom.clone())))
        }
    };
    let mut positive_terms = Vec::new();
    let mut negative_terms = Vec::new();
    let mut positive_constant = 0u64;
    let mut negative_constant = 0u64;
    if form.constant >= 0 {
        positive_constant = u64::try_from(form.constant).ok()?;
    } else {
        negative_constant = u64::try_from(form.constant.checked_neg()?).ok()?;
    }
    for (atom_key, coefficient) in &form.coefficients {
        let atom = atoms.get(atom_key)?.clone();
        if *coefficient > 0 {
            positive_terms.push(scaled(&atom, *coefficient)?);
        } else if *coefficient < 0 {
            negative_terms.push(scaled(&atom, coefficient.checked_neg()?)?);
        }
    }
    let sum = |constant: u64, terms: Vec<Term>| -> Option<Term> {
        if terms.is_empty() && constant == 0 {
            return None;
        }
        let mut result = if constant == 0 {
            None
        } else {
            Some(Term::NatLit(constant))
        };
        for term in terms {
            result = Some(match result {
                Some(prefix) => Term::NatAdd(Rc::new(prefix), Rc::new(term)),
                None => term,
            });
        }
        result
    };
    let positive = sum(positive_constant, positive_terms);
    let negative = sum(negative_constant, negative_terms);
    match (positive, negative) {
        (Some(positive), Some(negative)) => {
            Some(Term::NatSub(Rc::new(positive), Rc::new(negative)))
        }
        (Some(positive), None) => Some(positive),
        (None, Some(negative)) => Some(Term::NatSub(Rc::new(Term::NatLit(0)), Rc::new(negative))),
        (None, None) => Some(Term::NatLit(0)),
    }
}

/// Hypothesis-directed normalization of a natural position.  Linear
/// cancellation is computed in the exact linear fragment, but the rebuilt
/// candidate is adopted only after the full semantic equality — including
/// every truncating-subtraction guard — decides True under the hypotheses
/// in scope.  Failure returns the original term unchanged: normalization is
/// a sound computational convenience, never a new inference rule.
pub fn normalize_nat_under(term: &Term, hypotheses: &[NatCmp]) -> Term {
    if term.sort() != Sort::Nat {
        return term.clone();
    }
    let Ok(form) = LinearForm::of(term) else {
        return term.clone();
    };
    let mut atoms = BTreeMap::new();
    collect_linear_atoms(term, &mut atoms);
    let Some(candidate) = rebuild_linear_form(&form, &atoms) else {
        return term.clone();
    };
    if candidate == *term {
        return term.clone();
    }
    match NatCmp::Eq(term.clone(), candidate.clone()).decide_under(hypotheses) {
        Ok(Decision::True) => candidate,
        _ => term.clone(),
    }
}

/// Deep hypothesis-directed natural normalization: normalize every
/// natural-sorted position bottom-up.  Each individual replacement is
/// adopted only when `normalize_nat_under` proves the exact equality under
/// the hypotheses, so contextual replacement is sound.  Fold step binders
/// are different variables from same-named outer parameters; hypotheses
/// mentioning the bound natural variable are therefore excluded while
/// normalizing that step body.  This hygiene costs no power in the
/// generated proofs (loop hypotheses are over entry parameters and the
/// iteration variable, never over the fold index binder) and prevents a
/// lexically captured hypothesis from rewriting a bound recurrence index.
pub fn normalize_nats_under(term: &Term, hypotheses: &[NatCmp]) -> Term {
    fn mentions_nat_var(hypothesis: &NatCmp, name: &str) -> bool {
        mentions_sorted_var(hypothesis, name, Sort::Nat)
    }

    /// Whether a hypothesis mentions `(name, sort)` anywhere in its
    /// operands — through any wrapper, since free_vars is syntactic.
    fn mentions_sorted_var(hypothesis: &NatCmp, name: &str, sort: Sort) -> bool {
        let (a, b) = match hypothesis {
            NatCmp::Le(a, b) | NatCmp::Lt(a, b) | NatCmp::Eq(a, b) => (a, b),
        };
        a.free_vars().iter().any(|(v, s)| *v == name && *s == sort)
            || b.free_vars().iter().any(|(v, s)| *v == name && *s == sort)
    }
    fn deep_rc(
        term: &Rc<Term>,
        hypotheses: &[NatCmp],
        memo: &mut std::collections::HashMap<*const Term, Rc<Term>>,
    ) -> Rc<Term> {
        let key = Rc::as_ptr(term);
        if let Some(hit) = memo.get(&key) {
            return hit.clone();
        }
        let rebuilt: Rc<Term> = match term.as_ref() {
            Term::NatAdd(a, b) => {
                let ar = deep_rc(a, hypotheses, memo);
                let br = deep_rc(b, hypotheses, memo);
                if Rc::ptr_eq(&ar, a) && Rc::ptr_eq(&br, b) {
                    term.clone()
                } else {
                    Rc::new(Term::NatAdd(ar, br))
                }
            }
            Term::NatSub(a, b) => {
                let ar = deep_rc(a, hypotheses, memo);
                let br = deep_rc(b, hypotheses, memo);
                if Rc::ptr_eq(&ar, a) && Rc::ptr_eq(&br, b) {
                    term.clone()
                } else {
                    Rc::new(Term::NatSub(ar, br))
                }
            }
            Term::NatScale(k, inner) => {
                let ir = deep_rc(inner, hypotheses, memo);
                if Rc::ptr_eq(&ir, inner) {
                    term.clone()
                } else {
                    Rc::new(Term::NatScale(*k, ir))
                }
            }
            Term::NatDiv(k, inner) => {
                let ir = deep_rc(inner, hypotheses, memo);
                if Rc::ptr_eq(&ir, inner) {
                    term.clone()
                } else {
                    Rc::new(Term::NatDiv(*k, ir))
                }
            }
            Term::Zext(sort, inner) => {
                let ir = deep_rc(inner, hypotheses, memo);
                if Rc::ptr_eq(&ir, inner) {
                    term.clone()
                } else {
                    Rc::new(Term::Zext(*sort, ir))
                }
            }
            Term::Trunc(sort, inner) => {
                let ir = deep_rc(inner, hypotheses, memo);
                if Rc::ptr_eq(&ir, inner) {
                    term.clone()
                } else {
                    Rc::new(Term::Trunc(*sort, ir))
                }
            }
            Term::NatToBv(sort, inner) => {
                let ir = deep_rc(inner, hypotheses, memo);
                if Rc::ptr_eq(&ir, inner) {
                    term.clone()
                } else {
                    Rc::new(Term::NatToBv(*sort, ir))
                }
            }
            Term::BvToNat(inner) => {
                let ir = deep_rc(inner, hypotheses, memo);
                if Rc::ptr_eq(&ir, inner) {
                    term.clone()
                } else {
                    Rc::new(Term::BvToNat(ir))
                }
            }
            Term::BvAdd(a, b) => {
                let ar = deep_rc(a, hypotheses, memo);
                let br = deep_rc(b, hypotheses, memo);
                if Rc::ptr_eq(&ar, a) && Rc::ptr_eq(&br, b) {
                    term.clone()
                } else {
                    Rc::new(Term::BvAdd(ar, br))
                }
            }
            Term::BvSub(a, b) => {
                let ar = deep_rc(a, hypotheses, memo);
                let br = deep_rc(b, hypotheses, memo);
                if Rc::ptr_eq(&ar, a) && Rc::ptr_eq(&br, b) {
                    term.clone()
                } else {
                    Rc::new(Term::BvSub(ar, br))
                }
            }
            Term::BvXor(a, b) => {
                let ar = deep_rc(a, hypotheses, memo);
                let br = deep_rc(b, hypotheses, memo);
                if Rc::ptr_eq(&ar, a) && Rc::ptr_eq(&br, b) {
                    term.clone()
                } else {
                    Rc::new(Term::BvXor(ar, br))
                }
            }
            Term::BvAnd(a, b) => {
                let ar = deep_rc(a, hypotheses, memo);
                let br = deep_rc(b, hypotheses, memo);
                if Rc::ptr_eq(&ar, a) && Rc::ptr_eq(&br, b) {
                    term.clone()
                } else {
                    Rc::new(Term::BvAnd(ar, br))
                }
            }
            Term::BvShr(inner, k) => {
                let ir = deep_rc(inner, hypotheses, memo);
                if Rc::ptr_eq(&ir, inner) {
                    term.clone()
                } else {
                    Rc::new(Term::BvShr(ir, *k))
                }
            }
            Term::Load8(memory, index) => {
                let ir = deep_rc(index, hypotheses, memo);
                if Rc::ptr_eq(&ir, index) {
                    term.clone()
                } else {
                    Rc::new(Term::Load8(memory, ir))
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
                let lr = deep_rc(low, hypotheses, memo);
                let hr = deep_rc(high, hypotheses, memo);
                let ir = deep_rc(init, hypotheses, memo);
                // Scope discipline at the binder: hypotheses are facts
                // about the OUTER variables of the same name, never about
                // the fold's per-index binders — the two only share a
                // spelling.  Both binders are filtered, in their exact
                // sorts: the index binder is always a natural, and the
                // accumulator whatever the step produces.  An unfiltered
                // hypothesis would let outer arithmetic rewrite the
                // bound positions — scope capture, a silent unsoundness.
                let acc_sort = step.sort();
                let step_hypotheses: Vec<NatCmp> = hypotheses
                    .iter()
                    .filter(|hypothesis| {
                        !mentions_nat_var(hypothesis, step_var)
                            && !mentions_sorted_var(hypothesis, acc_var, acc_sort)
                    })
                    .cloned()
                    .collect();
                // Memoization is context-sensitive: hypotheses captured by a
                // fold binder must not justify rewrites inside that binder.
                // When filtering changes the context, use a fresh memo for
                // the step; when it does not, the same memo is exact.
                let sr = if step_hypotheses.len() == hypotheses.len() {
                    deep_rc(step, hypotheses, memo)
                } else {
                    let mut step_memo = std::collections::HashMap::new();
                    deep_rc(step, &step_hypotheses, &mut step_memo)
                };
                if Rc::ptr_eq(&lr, low)
                    && Rc::ptr_eq(&hr, high)
                    && Rc::ptr_eq(&ir, init)
                    && Rc::ptr_eq(&sr, step)
                {
                    term.clone()
                } else {
                    Rc::new(Term::Fold {
                        recurrence,
                        memory,
                        low: lr,
                        high: hr,
                        init: ir,
                        step_var,
                        acc_var,
                        step: sr,
                    })
                }
            }
            _ => term.clone(),
        };
        let normalized = if rebuilt.sort() == Sort::Nat {
            let candidate = normalize_nat_under(rebuilt.as_ref(), hypotheses);
            if candidate == *rebuilt.as_ref() {
                rebuilt
            } else {
                Rc::new(candidate)
            }
        } else {
            rebuilt
        };
        memo.insert(key, normalized.clone());
        normalized
    }
    // The input graph outlives this call, so pointer keys cannot be reused
    // while their memo entries are observed.  Besides preserving sharing,
    // this changes DAG normalization from tree recursion (potentially
    // exponential on the unrolled bitwise chains) to one visit per node.
    let root = Rc::new(term.clone());
    let mut memo = std::collections::HashMap::new();
    deep_rc(&root, hypotheses, &mut memo).as_ref().clone()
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

/// Substitution specialized to linear natural elimination: opaque atoms
/// stay atomic.  `LinearForm` deliberately treats every non-linear natural
/// term — above all NatDiv — as an atom, so rewriting a variable inside
/// that atom would both violate the abstraction and make the atom
/// self-referential (`i := 4*(i/4)+slack` rewriting the `i` inside the
/// quotient).  Arithmetic nodes are still decomposed; the variable itself
/// is replaced.  This is the elimination semantics the comments in
/// `decide_under` already assume.
fn substitute_nat_linear(term: &Term, name: &'static str, replacement: &Term) -> Term {
    match term {
        Term::Var(var, Sort::Nat) if *var == name => replacement.clone(),
        Term::NatAdd(a, b) => Term::NatAdd(
            Rc::new(substitute_nat_linear(a, name, replacement)),
            Rc::new(substitute_nat_linear(b, name, replacement)),
        ),
        Term::NatSub(a, b) => Term::NatSub(
            Rc::new(substitute_nat_linear(a, name, replacement)),
            Rc::new(substitute_nat_linear(b, name, replacement)),
        ),
        Term::NatScale(k, inner) => {
            Term::NatScale(*k, Rc::new(substitute_nat_linear(inner, name, replacement)))
        }
        _ => term.clone(),
    }
}

/// Structural subterm replacement: every occurrence of `target` inside
/// `term` becomes `replacement`.  Variable substitution cannot do this -
/// the division atoms slack elimination rewrites are composite terms, not
/// variables.
fn replace_term(term: &Term, target: &Term, replacement: &Term) -> Term {
    if term == target {
        return replacement.clone();
    }
    let unary = |inner: &Term, f: &dyn Fn(Rc<Term>) -> Term| {
        f(Rc::new(replace_term(inner, target, replacement)))
    };
    match term {
        Term::NatLit(_) | Term::BvLit(..) | Term::Var(..) => term.clone(),
        Term::NatAdd(a, b) => Term::NatAdd(
            Rc::new(replace_term(a, target, replacement)),
            Rc::new(replace_term(b, target, replacement)),
        ),
        Term::NatSub(a, b) => Term::NatSub(
            Rc::new(replace_term(a, target, replacement)),
            Rc::new(replace_term(b, target, replacement)),
        ),
        Term::NatScale(k, inner) => unary(inner, &|t| Term::NatScale(*k, t)),
        Term::NatDiv(k, inner) => unary(inner, &|t| Term::NatDiv(*k, t)),
        Term::Zext(s, inner) => unary(inner, &|t| Term::Zext(*s, t)),
        Term::Trunc(s, inner) => unary(inner, &|t| Term::Trunc(*s, t)),
        Term::NatToBv(s, inner) => unary(inner, &|t| Term::NatToBv(*s, t)),
        Term::BvAdd(a, b) => Term::BvAdd(
            Rc::new(replace_term(a, target, replacement)),
            Rc::new(replace_term(b, target, replacement)),
        ),
        Term::BvSub(a, b) => Term::BvSub(
            Rc::new(replace_term(a, target, replacement)),
            Rc::new(replace_term(b, target, replacement)),
        ),
        Term::BvXor(a, b) => Term::BvXor(
            Rc::new(replace_term(a, target, replacement)),
            Rc::new(replace_term(b, target, replacement)),
        ),
        Term::BvAnd(a, b) => Term::BvAnd(
            Rc::new(replace_term(a, target, replacement)),
            Rc::new(replace_term(b, target, replacement)),
        ),
        Term::BvUlt(a, b) => Term::BvUlt(
            Rc::new(replace_term(a, target, replacement)),
            Rc::new(replace_term(b, target, replacement)),
        ),
        Term::BvUle(a, b) => Term::BvUle(
            Rc::new(replace_term(a, target, replacement)),
            Rc::new(replace_term(b, target, replacement)),
        ),
        Term::BvSelect(condition, then, otherwise) => Term::BvSelect(
            Rc::new(replace_term(condition, target, replacement)),
            Rc::new(replace_term(then, target, replacement)),
            Rc::new(replace_term(otherwise, target, replacement)),
        ),
        Term::BvToNat(inner) => unary(inner, &|t| Term::BvToNat(t)),
        Term::BvShr(inner, amount) => {
            let inner = replace_term(inner, target, replacement);
            Term::BvShr(Rc::new(inner), *amount)
        }
        // Load and fold interiors are address/index arithmetic the
        // division reasoning never rewrites inside; treating them as
        // opaque is sound because replacement only ever fires on exact
        // structural matches, and those matches cannot occur under a
        // binder the rewrite would capture.
        _ => term.clone(),
    }
}

/// Collect every natural subtraction in a term as (minuend, subtrahend)
/// pairs.  Natural subtraction is partial in this logic: it denotes the
/// mathematical difference only where the subtrahend does not exceed the
/// minuend.  Every arithmetic decision relying on linear normalization is
/// therefore conditional on those guards; collecting them here lets the
/// decision boundary discharge them explicitly instead of assuming them.
fn collect_nat_subtractions(term: &Term, out: &mut Vec<(Term, Term)>) {
    match term {
        Term::NatSub(a, b) => {
            let pair = ((**a).clone(), (**b).clone());
            if !out.contains(&pair) {
                out.push(pair);
            }
            collect_nat_subtractions(a, out);
            collect_nat_subtractions(b, out);
        }
        Term::NatAdd(a, b)
        | Term::BvAdd(a, b)
        | Term::BvSub(a, b)
        | Term::BvXor(a, b)
        | Term::BvAnd(a, b)
        | Term::BvUlt(a, b)
        | Term::BvUle(a, b) => {
            collect_nat_subtractions(a, out);
            collect_nat_subtractions(b, out);
        }
        Term::BvSelect(condition, then, otherwise) => {
            collect_nat_subtractions(condition, out);
            collect_nat_subtractions(then, out);
            collect_nat_subtractions(otherwise, out);
        }
        Term::NatScale(_, inner)
        | Term::NatDiv(_, inner)
        | Term::Zext(_, inner)
        | Term::Trunc(_, inner)
        | Term::NatToBv(_, inner)
        | Term::BvToNat(inner)
        | Term::BvShr(inner, _) => collect_nat_subtractions(inner, out),
        Term::Load8(_, index) => collect_nat_subtractions(index, out),
        Term::Fold {
            low,
            high,
            init,
            step,
            ..
        } => {
            collect_nat_subtractions(low, out);
            collect_nat_subtractions(high, out);
            collect_nat_subtractions(init, out);
            collect_nat_subtractions(step, out);
        }
        Term::NatLit(_) | Term::BvLit(..) | Term::Var(..) => {}
    }
}

/// Collect every NatDiv term occurring anywhere in a term.  The division
/// axioms are instantiated per distinct quotient - the atom key is
/// structural, so identical quotients share one.
fn collect_divs(term: &Term, out: &mut Vec<Term>) {
    if let Term::NatDiv(_, _) = term {
        if !out.contains(term) {
            out.push(term.clone());
        }
    }
    match term {
        Term::NatAdd(a, b) | Term::NatSub(a, b) => {
            collect_divs(a, out);
            collect_divs(b, out);
        }
        Term::NatScale(_, inner) | Term::NatDiv(_, inner) => collect_divs(inner, out),
        _ => {}
    }
}

/// What an equality rewriting eliminates: a plain natural variable, or
/// a composite atom (a division quotient) rewritten structurally.
enum EqTarget {
    Var(String),
    Atom(Term),
}

pub static NATCMP_CALLS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub static NATCMP_NANOS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

impl NatCmp {
    /// Solver-less decision in the linear fragment.  Equality is exact.
    /// Inequalities additionally exploit the non-negativity of every
    /// natural-sorted atom: in `a - b`, atoms with non-positive
    /// coefficients contribute at most zero, so a non-positive constant
    /// with no positive coefficient decides `Le` true (and dually positive
    /// constant with no negative coefficient decides it false).  Anything
    /// else is `Unknown` — answering `Unknown` is always sound.
    pub fn decide(&self) -> Result<Decision, String> {
        self.decide_under(&[])
    }

    /// Decision under hypotheses, the shape of loop-invariant reasoning.
    /// Each hypothesis inequality whose larger side is a lone natural
    /// variable is eliminated by slack introduction: `a < x` rewrites
    /// `x := a + 1 + slack`, `a <= x` rewrites `x := a + slack`, with
    /// `slack` a fresh natural (non-negative by typing).  The rewriting is
    /// invertible, so the elimination is sound and lossless for linear
    /// consequences; hypotheses of other shapes are ignored, which is sound
    /// but incomplete.  This is a deliberate fragment — never a wrong
    /// answer, only `Unknown` when the shape is not covered.
    pub fn decide_under(&self, hypotheses: &[NatCmp]) -> Result<Decision, String> {
        NATCMP_CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let started = std::time::Instant::now();
        let out = self.decide_under_timed(hypotheses);
        NATCMP_NANOS.fetch_add(
            started.elapsed().as_nanos() as u64,
            std::sync::atomic::Ordering::Relaxed,
        );
        out
    }

    fn decide_under_timed(&self, hypotheses: &[NatCmp]) -> Result<Decision, String> {
        // Natural subtraction is partial: x-y denotes the mathematical
        // difference only when y <= x.  Linear normalization treats the
        // subtraction as integer subtraction, so before ANY answer of the
        // comparison is meaningful every subtraction occurring in it must
        // carry that guard.  The guard comparison mentions only the
        // operands, never the outer subtraction node itself; recursion is
        // therefore structural and terminates, and nested subtractions are
        // guarded in turn.  An undischarged guard is Unknown, never a
        // guess in either direction.
        let (lo, hi) = match self {
            NatCmp::Le(a, b) | NatCmp::Lt(a, b) | NatCmp::Eq(a, b) => (a, b),
        };
        let mut subtractions = Vec::new();
        collect_nat_subtractions(lo, &mut subtractions);
        collect_nat_subtractions(hi, &mut subtractions);
        for (minuend, subtrahend) in subtractions {
            let guard = NatCmp::Le(subtrahend, minuend);
            if guard.decide_under(hypotheses)? != Decision::True {
                return Ok(Decision::Unknown);
            }
        }
        self.decide_under_linear(hypotheses)
    }

    /// The linear decision procedure proper, exact once every natural
    /// subtraction in the compared terms is known meaningful.  Callers go
    /// through `decide_under`, which discharges those guards first.
    fn decide_under_linear(&self, hypotheses: &[NatCmp]) -> Result<Decision, String> {
        // Division axioms: every quotient atom floor(x/k) satisfies the
        // defining bounds k*floor(x/k) <= x < k*(floor(x/k)+1).  Injecting
        // them as hypotheses is what gives the opaque division atom its
        // meaning -
        // sound because the atom really is floor division.  Strided
        // access obligations need exactly this: 4*i+4 <= n follows from
        // i < n/4 once n rewrites to 4*(n/4) + slack.
        let mut augmented: Vec<NatCmp> = Vec::new();
        let mut divs: Vec<Term> = Vec::new();
        {
            let (lo, hi) = match self {
                NatCmp::Le(a, b) | NatCmp::Lt(a, b) | NatCmp::Eq(a, b) => (a, b),
            };
            collect_divs(lo, &mut divs);
            collect_divs(hi, &mut divs);
        }
        for hypothesis in hypotheses {
            let (a, b) = match hypothesis {
                NatCmp::Le(a, b) | NatCmp::Lt(a, b) | NatCmp::Eq(a, b) => (a, b),
            };
            collect_divs(a, &mut divs);
            collect_divs(b, &mut divs);
        }
        for div in &divs {
            if let Term::NatDiv(k, x) = div {
                augmented.push(NatCmp::Le(
                    Term::NatScale(*k, Rc::new(div.clone())),
                    (**x).clone(),
                ));
                // The other half of the floor-division characterization:
                // x < k*(floor(x/k)+1).  Both bounds are exact together;
                // the upper bound is what makes quotient positivity
                // decidable (k >= s implies floor(k/s) >= 1) and is needed
                // for the strided-lane subtraction guards.
                augmented.push(NatCmp::Lt(
                    (**x).clone(),
                    Term::NatScale(
                        *k,
                        Rc::new(Term::NatAdd(Rc::new(div.clone()), Rc::new(Term::NatLit(1)))),
                    ),
                ));
            }
        }
        augmented.extend_from_slice(hypotheses);
        let hypotheses: &[NatCmp] = &augmented;
        // Equalities first: a hypothesis a = b whose linear difference has
        // a lone natural atom with unit coefficient is an exact rewriting
        // rule — solve for the atom and substitute.  This is lossless
        // linear algebra, not a heuristic.  Division quotients (the exit
        // arithmetic of a strided loop) solve exactly like variables; the
        // atom table keys the original terms so they can be rebuilt and
        // rewritten structurally.
        let mut atom_terms: Vec<(String, Term)> = Vec::new();
        {
            let mut seed: Vec<&Term> = Vec::new();
            let (lo, hi) = match self {
                NatCmp::Le(a, b) | NatCmp::Lt(a, b) | NatCmp::Eq(a, b) => (a, b),
            };
            seed.push(lo);
            seed.push(hi);
            for hypothesis in hypotheses {
                let (a, b) = match hypothesis {
                    NatCmp::Le(a, b) | NatCmp::Lt(a, b) | NatCmp::Eq(a, b) => (a, b),
                };
                seed.push(a);
                seed.push(b);
            }
            for term in seed {
                let mut divs = Vec::new();
                collect_divs(term, &mut divs);
                for div in divs {
                    let key = format!("{div:?}");
                    if !atom_terms.iter().any(|(k, _)| *k == key) {
                        atom_terms.push((key, div));
                    }
                }
            }
        }
        let equalities: Vec<(EqTarget, Term)> = hypotheses
            .iter()
            .filter_map(|hypothesis| {
                if let NatCmp::Eq(a, b) = hypothesis {
                    let mut difference = LinearForm::of(a).ok()?;
                    let mut neg = LinearForm::of(b).ok()?;
                    if !neg.scale(-1) || !difference.add(&neg) {
                        return None;
                    }
                    // Find an atom with coefficient +/-1: a plain
                    // variable, or a division quotient in the atom table.
                    for (atom, coefficient) in &difference.coefficients {
                        if coefficient.abs() == 1 {
                            let variable_name = atom.strip_suffix(":Nat").and_then(|name| {
                                if atom.starts_with(|c: char| c.is_ascii_alphabetic())
                                    && !atom.contains(' ')
                                    && !atom.contains('(')
                                {
                                    Some(name.to_string())
                                } else {
                                    None
                                }
                            });
                            let atom_term_target = atom_terms
                                .iter()
                                .find(|(key, _)| key == atom)
                                .map(|(_, term)| term.clone());
                            if variable_name.is_some() || atom_term_target.is_some() {
                                {
                                    // Solve: atom = (rest - constant) / coeff
                                    // with the atom itself removed.  Only
                                    // exact when the remaining form is
                                    // additive in integers, which it is by
                                    // construction.
                                    let mut rest = difference.clone();
                                    rest.coefficients.remove(atom);
                                    if !rest.scale(-coefficient) {
                                        continue;
                                    }
                                    // Rebuild a term from the linear form.
                                    // Negative constants cannot be naturals
                                    // — try the next candidate atom instead
                                    // of giving up on the hypothesis.
                                    if rest.constant < 0 {
                                        continue;
                                    }
                                    // NatLit carries u64: a constant past
                                    // the range cannot be rebuilt exactly
                                    // — skip this candidate rather than
                                    // silently changing the value.
                                    let Ok(constant) = u64::try_from(rest.constant) else {
                                        continue;
                                    };
                                    let result = Term::NatLit(constant);
                                    let mut terms: Vec<(&String, &i128)> =
                                        rest.coefficients.iter().collect();
                                    terms.sort();
                                    let mut reversible = true;
                                    let mut rebuilt = result;
                                    for (atom_key, coeff) in terms {
                                        // Recover the atom term: atoms were
                                        // rendered canonical — the only
                                        // reliably reconstructible atom is
                                        // a plain variable.
                                        let recovered: Option<Term> = if let Some(varname) =
                                            atom_key.strip_suffix(":Nat")
                                        {
                                            if !varname.contains(' ')
                                                && !varname.contains('(')
                                                && varname
                                                    .chars()
                                                    .all(|c| c.is_ascii_alphanumeric() || c == '_')
                                            {
                                                let leaked: &'static str =
                                                    Box::leak(varname.to_string().into_boxed_str());
                                                Some(Term::var(leaked, Sort::Nat))
                                            } else {
                                                None
                                            }
                                        } else {
                                            atom_terms
                                                .iter()
                                                .find(|(key, _)| key == atom_key)
                                                .map(|(_, term)| term.clone())
                                        };
                                        let Some(atom_term) = recovered else {
                                            reversible = false;
                                            break;
                                        };
                                        for _ in 0..coeff.abs() {
                                            rebuilt = if *coeff > 0 {
                                                Term::NatAdd(
                                                    Rc::new(rebuilt),
                                                    Rc::new(atom_term.clone()),
                                                )
                                            } else {
                                                Term::NatSub(
                                                    Rc::new(rebuilt),
                                                    Rc::new(atom_term.clone()),
                                                )
                                            };
                                        }
                                    }
                                    if reversible {
                                        let target = if let Some(name) = variable_name {
                                            EqTarget::Var(name)
                                        } else {
                                            EqTarget::Atom(
                                                atom_term_target.expect("target presence"),
                                            )
                                        };
                                        return Some((target, rebuilt));
                                    }
                                    continue;
                                }
                            }
                        }
                    }
                    None
                } else {
                    None
                }
            })
            .collect();
        let rewrite_once = |term: &Term| -> Term {
            let mut rewritten = term.clone();
            for (target, replacement) in &equalities {
                // The equality x = e rewrites x := e — but the equality is
                // symmetric, and the solver returns the isolated atom with
                // its value, so the substitution direction is exact.
                match target {
                    EqTarget::Var(name) => {
                        let leaked: &'static str = Box::leak(name.clone().into_boxed_str());
                        rewritten = substitute_nat_linear(&rewritten, leaked, replacement);
                    }
                    EqTarget::Atom(atom) => {
                        rewritten = replace_term(&rewritten, atom, replacement);
                    }
                }
            }
            for (index, hypothesis) in hypotheses.iter().enumerate() {
                let (low, high, strict) = match hypothesis {
                    NatCmp::Lt(a, b) => (a, b, true),
                    NatCmp::Le(a, b) => (a, b, false),
                    NatCmp::Eq(..) => continue,
                };
                // Slack introduction fires on any lone natural ATOM in
                // the larger side - a variable, or a division quotient.
                // The rewriting x := low + slack (+1) is invertible for
                // whatever the atom denotes, so elimination stays sound
                // and lossless; composite atoms simply cannot use the
                // variable substitution channel and go through structural
                // replacement instead.
                let slack: &'static str = Box::leak(format!("slack{index}").into_boxed_str());
                let mut slack_replacement = Term::NatAdd(
                    Rc::new((*low).clone()),
                    Rc::new(Term::var(slack, Sort::Nat)),
                );
                if strict {
                    slack_replacement =
                        Term::NatAdd(Rc::new(slack_replacement), Rc::new(Term::NatLit(1)));
                }
                match high {
                    Term::Var(name, Sort::Nat) => {
                        rewritten = substitute_nat_linear(&rewritten, name, &slack_replacement);
                    }
                    Term::NatDiv(..) => {
                        rewritten = replace_term(&rewritten, high, &slack_replacement);
                    }
                    _ => {}
                }
            }
            rewritten
        };
        // Substitutions cascade: one hypothesis replacement may reference
        // a variable another hypothesis rewrites.  Iterate to fixpoint —
        // bounded, since each round either stabilizes or is degenerate;
        // soundness never depends on convergence, only on the invertible
        // nature of each individual rewriting.
        let rewrite = |term: &Term| -> Term {
            let mut current = term.clone();
            for _ in 0..8 {
                let next = rewrite_once(&current);
                if next == current {
                    break;
                }
                current = next;
            }
            current
        };
        let comparison = match self {
            Self::Eq(a, b) => Self::Eq(rewrite(a), rewrite(b)),
            Self::Le(a, b) => Self::Le(rewrite(a), rewrite(b)),
            Self::Lt(a, b) => Self::Lt(rewrite(a), rewrite(b)),
        };
        match &comparison {
            Self::Eq(a, b) => {
                if LinearForm::equal(a, b)? {
                    return Ok(Decision::True);
                }
                // A definite nonzero constant difference is a definite
                // inequality — exact for naturals.
                let mut difference = LinearForm::of(a)?;
                let mut neg = LinearForm::of(b)?;
                if !neg.scale(-1) || !difference.add(&neg) {
                    return Ok(Decision::Unknown);
                }
                if difference.coefficients.is_empty() && difference.constant != 0 {
                    return Ok(Decision::False);
                }
                // Sign analysis, exactly as in the inequality case below:
                // every atom is a natural and non-negative by typing, so
                // with no negative coefficients the difference is bounded
                // below by its constant, and dually.  A definite sign is
                // a definite inequality.  This is what the slack-rewritten
                // forms need: n - 56 under 60 <= n rewrites to slack + 4,
                // a positive-coefficient form with positive constant, never
                // zero — the cursor-decrement zero-test of a bypass edge is
                // thereby refuted exactly under a length domain.
                let mut positive = false;
                let mut negative = false;
                for coefficient in difference.coefficients.values() {
                    if *coefficient > 0 {
                        positive = true;
                    }
                    if *coefficient < 0 {
                        negative = true;
                    }
                }
                if !negative && difference.constant > 0 {
                    return Ok(Decision::False);
                }
                if !positive && difference.constant < 0 {
                    return Ok(Decision::False);
                }
                // Integer trichotomy: over integers a != b iff a < b or
                // b < a, and the linear forms here are integer-exact (the
                // subtraction guards were discharged by the caller).  Both
                // directions go through the full hypothesis-combining
                // machinery of the inequality case; the recursion is at
                // most one deep because the inequality case never
                // reconstructs an equality.
                for (x, y) in [(a, b), (b, a)] {
                    let lt = Self::Lt((*x).clone(), (*y).clone());
                    if lt.decide_under_linear(hypotheses)? == Decision::True {
                        return Ok(Decision::False);
                    }
                }
                Ok(Decision::Unknown)
            }
            Self::Le(a, b) | Self::Lt(a, b) => {
                // Normalize a - b and inspect coefficient signs.
                let mut difference = LinearForm::of(a)?;
                let mut neg = LinearForm::of(b)?;
                if !neg.scale(-1) || !difference.add(&neg) {
                    return Ok(Decision::Unknown);
                }
                let strict = matches!(comparison, Self::Lt(..));
                let mut positive = false;
                let mut negative = false;
                for coefficient in difference.coefficients.values() {
                    if *coefficient > 0 {
                        positive = true;
                    }
                    if *coefficient < 0 {
                        negative = true;
                    }
                }
                // Upper bound: atoms with negative coefficients contribute
                // at most zero, those with positive coefficients at least
                // zero — naturals are non-negative by typing.
                if !positive {
                    let max = difference.constant; // plus non-positive atom contributions
                    let holds = if strict { max < 0 } else { max <= 0 };
                    if holds {
                        return Ok(Decision::True);
                    }
                }
                if !negative {
                    let min = difference.constant; // plus non-negative atom contributions
                    let fails = if strict { min >= 0 } else { min > 0 };
                    if fails {
                        return Ok(Decision::False);
                    }
                }
                // Sign analysis is exhausted; combine the hypotheses
                // linearly.  The goal `a < b` (difference D = a - b)
                // holds iff `D <= -1` (strict) or `D <= 0` follows from
                // the hypotheses — refute its negation: the system
                // { hypotheses } ∪ { -D - adjustment >= 0 fails, i.e.
                // D >= 0 strict / D >= 1 non-strict as the negation }
                // being unsatisfiable proves the goal.  Soundness is
                // Fourier-Motzkin over integers: exact for refutation.
                let mut constraints: Vec<LinearForm> = Vec::new();
                let mut usable = true;
                for hypothesis in hypotheses {
                    let (low, high, hyp_strict) = match hypothesis {
                        NatCmp::Lt(a, b) => (a, b, true),
                        NatCmp::Le(a, b) => (a, b, false),
                        NatCmp::Eq(..) => continue,
                    };
                    // Hypothesis low < high means high - low - 1 >= 0
                    // (strict, exact over integers), low <= high means
                    // high - low >= 0.  Rewrite each side first so the
                    // forms share the substituted atom space.
                    let rw_high = rewrite(high);
                    let rw_low = rewrite(low);
                    let mut form = match (LinearForm::of(&rw_high), LinearForm::of(&rw_low)) {
                        (Ok(h), Ok(l)) => {
                            let mut neg = l;
                            let mut f = h;
                            if !neg.scale(-1) || !f.add(&neg) {
                                usable = false;
                                break;
                            }
                            f
                        }
                        _ => {
                            usable = false;
                            break;
                        }
                    };
                    if hyp_strict {
                        match form.constant.checked_sub(1) {
                            Some(value) => form.constant = value,
                            None => {
                                usable = false;
                                break;
                            }
                        }
                    }
                    constraints.push(form);
                }
                if usable {
                    // Negation of the goal: strict `a < b` negates to
                    // a - b >= 0; non-strict `a <= b` negates to
                    // a - b - 1 >= 0 (integer-exact).
                    let mut negated = LinearForm::of(&rewrite(&match &comparison {
                        Self::Le(a, _) | Self::Lt(a, _) => (*a).clone(),
                        _ => unreachable!(),
                    }))?;
                    let rhs = rewrite(&match &comparison {
                        Self::Le(_, b) | Self::Lt(_, b) => (*b).clone(),
                        _ => unreachable!(),
                    });
                    let mut neg_rhs = LinearForm::of(&rhs)?;
                    if !neg_rhs.scale(-1) || !negated.add(&neg_rhs) {
                        return Ok(Decision::Unknown);
                    }
                    if !strict {
                        match negated.constant.checked_sub(1) {
                            Some(value) => negated.constant = value,
                            None => return Ok(Decision::Unknown),
                        }
                    }
                    constraints.push(negated);
                    // Every natural-sorted atom is non-negative by typing:
                    // without those constraints the integer system is
                    // strictly weaker than the natural one, and chains
                    // like dst+n <= MAX from dst+2n <= MAX are
                    // unrefutable.  The constraints are exact — no atom
                    // of sort Nat is ever negative.
                    let mut atoms: Vec<String> = constraints
                        .iter()
                        .flat_map(|form| form.coefficients.keys().cloned())
                        .collect();
                    atoms.sort();
                    atoms.dedup();
                    for atom in atoms {
                        let mut nonneg = LinearForm::zero();
                        nonneg.coefficients.insert(atom, 1);
                        constraints.push(nonneg);
                    }
                    if fm_unsatisfiable(&constraints) {
                        return Ok(Decision::True);
                    }
                }
                Ok(Decision::Unknown)
            }
        }
    }
}

/// Bounded Fourier-Motzkin elimination over linear integer constraints.
///
/// Every constraint is a linear form `F` over atoms with integer
/// coefficients, interpreted as `F >= 0`.  Strict inequalities are exact
/// for integers: `a < b` is `b - a - 1 >= 0`.  Eliminating atoms one at
/// a time combines each upper bound with each lower bound; what remains
/// are constant constraints.  If any constant constraint is false the
/// system is unsatisfiable over the rationals, hence over the naturals —
/// a sound refutation.  Incompleteness is fine: the procedure only ever
/// answers "definitely unsatisfiable".
///
/// Returns true when the constraint set is definitely unsatisfiable.
fn fm_unsatisfiable(constraints: &[LinearForm]) -> bool {
    let mut current: Vec<LinearForm> = constraints.to_vec();
    // Gather the atom set once; elimination order is deterministic for
    // reproducibility.  Bounded by the atom count — each round removes
    // one atom entirely.
    let mut atoms: Vec<String> = current
        .iter()
        .flat_map(|form| form.coefficients.keys().cloned())
        .collect();
    atoms.sort();
    atoms.dedup();
    for atom in atoms {
        // Constant constraints are decisive at any point.
        for form in &current {
            if form.coefficients.is_empty() && form.constant < 0 {
                return true;
            }
        }
        let mut positive: Vec<&LinearForm> = Vec::new(); // atom coeff > 0 — lower bounds on the atom
        let mut negative: Vec<&LinearForm> = Vec::new(); // atom coeff < 0 — upper bounds
        let mut rest: Vec<LinearForm> = Vec::new();
        for form in &current {
            match form.coefficients.get(&atom) {
                Some(c) if *c > 0 => positive.push(form),
                Some(c) if *c < 0 => negative.push(form),
                _ => rest.push(form.clone()),
            }
        }
        if positive.is_empty() || negative.is_empty() {
            // Unbounded in one direction: the atom imposes no further
            // restriction — drop its constraints (they are satisfiable
            // by scaling the atom), keep the rest.
            current = rest;
            continue;
        }
        // Combine every lower/upper pair: for L with coeff p > 0 and U
        // with coeff q < 0, the combination |q|*L + p*U eliminates the
        // atom.  This is exact rational arithmetic in integer form.
        let mut next = rest;
        for lower in &positive {
            for upper in &negative {
                let p = *lower.coefficients.get(&atom).expect("positive");
                let q = *upper.coefficients.get(&atom).expect("negative");
                let mut combined = (*lower).clone();
                let mut scaled_upper = (*upper).clone();
                if combined.scale(-q) // -q > 0
                    && scaled_upper.scale(p)
                    && combined.add(&scaled_upper)
                {
                    combined.coefficients.remove(&atom);
                    next.push(combined);
                }
            }
        }
        current = next;
        // Bound the blowup: beyond a few hundred constraints the exact
        // answer is not worth the cost — give up soundly (no refutation).
        if current.len() > 512 {
            return false;
        }
    }
    current
        .iter()
        .any(|form| form.coefficients.is_empty() && form.constant < 0)
}

/// The three-valued outcome of a solver-less comparison decision.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum Decision {
    True,
    False,
    Unknown,
}

/// The general fold rules, parameterless and algorithm-independent:
/// empty-range folds evaluate to their initial value, and a non-empty fold
/// unfolds exactly one step at the upper end.  These are the only two
/// equations the checker needs for fold reasoning; everything else is
/// normalization.
pub fn fold_empty(recurrence: &Term) -> Option<Term> {
    if let Term::Fold {
        low, high, init, ..
    } = recurrence
    {
        if let (Term::NatLit(a), Term::NatLit(b)) = (low.as_ref(), high.as_ref()) {
            if a == b {
                return Some((**init).clone());
            }
        }
    }
    None
}

/// One-step unfold at the upper end: fold(low, high) =
/// step[step_var := high-1, acc_var := fold(low, high-1)], meaningful for
/// non-empty ranges — the non-emptiness is a separate obligation.  The
/// arithmetic on the bound is exact natural arithmetic; the checker's
/// linear normalization aligns high-1 with cursor arithmetic.
pub fn unfold_step_once(fold: &Term) -> Option<(Term, Term)> {
    if let Term::Fold {
        low,
        high,
        init,
        step_var,
        acc_var,
        step,
        recurrence,
        memory,
    } = fold
    {
        let prefix_high = Term::NatSub(Rc::new(high.as_ref().clone()), Rc::new(Term::NatLit(1)));
        let prefix = Term::Fold {
            recurrence,
            memory,
            low: low.clone(),
            high: Rc::new(prefix_high.clone()),
            init: init.clone(),
            step_var,
            acc_var,
            step: step.clone(),
        };
        let unfolded = step
            .substitute(step_var, Sort::Nat, &prefix_high)
            .substitute(acc_var, step.sort(), &prefix);
        return Some((prefix, unfolded));
    }
    None
}

/// Natural equality in the linear fragment as a structural normalization:
/// two natural terms are linearly equal exactly when their difference
/// normalizes to zero.  The checker uses this through NatCmp directly;
/// structural comparisons of larger terms rely on congruence checking in
/// proof.rs, which normalizes natural positions pairwise.
pub fn nats_linearly_equal(a: &Term, b: &Term) -> bool {
    LinearForm::equal(a, b).unwrap_or(false)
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
    fn linear_equality_is_exact() {
        // (i + 1) + (n - i) - 1 == n must decide true for symbolic i, n.
        let i = nat_var("i");
        let n = nat_var("n");
        let lhs = Term::NatSub(
            Rc::new(Term::NatAdd(
                Rc::new(Term::NatAdd(Rc::new(i.clone()), Rc::new(Term::NatLit(1)))),
                Rc::new(Term::NatSub(Rc::new(n.clone()), Rc::new(i))),
            )),
            Rc::new(Term::NatLit(1)),
        );
        assert_eq!(LinearForm::equal(&lhs, &n).unwrap(), true);
    }

    #[test]
    fn inequalities_decide_constants_and_cancel_atoms() {
        let n = nat_var("n");
        // n - n <= 0 is exactly true by cancellation.
        let cmp = NatCmp::Le(
            Term::NatSub(Rc::new(n.clone()), Rc::new(n.clone())),
            Term::NatLit(0),
        );
        assert_eq!(cmp.decide().unwrap(), Decision::True);
        // 3 < 5 decides true; 5 < 3 decides false.
        let cmp = NatCmp::Lt(Term::NatLit(3), Term::NatLit(5));
        assert_eq!(cmp.decide().unwrap(), Decision::True);
        let cmp = NatCmp::Lt(Term::NatLit(5), Term::NatLit(3));
        assert_eq!(cmp.decide().unwrap(), Decision::False);
        // n - 0 < 0 is definitively false: naturals are non-negative by
        // typing, and the decision procedure exploits exactly that.
        let cmp = NatCmp::Lt(
            Term::NatSub(Rc::new(n.clone()), Rc::new(Term::NatLit(0))),
            Term::NatLit(0),
        );
        assert_eq!(cmp.decide().unwrap(), Decision::False);
        // n <= m with two free positive atoms is genuinely unknown.
        let cmp = NatCmp::Le(n.clone(), nat_var("m"));
        assert_eq!(cmp.decide().unwrap(), Decision::Unknown);
        // Under the hypothesis n < m, though, n <= m decides true via
        // slack introduction — the core of loop-invariant reasoning.
        let hypotheses = [NatCmp::Lt(n.clone(), nat_var("m"))];
        assert_eq!(cmp.decide_under(&hypotheses).unwrap(), Decision::True);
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
    fn natdiv_is_a_well_sorted_opaque_linear_atom() {
        let n = Term::var("n", Sort::Nat);
        let rows = Term::NatDiv(4, Rc::new(n.clone()));
        rows.check().expect("len/4 is well-formed");
        assert_eq!(rows.sort(), Sort::Nat);
        // Zero divisors are rejected at the well-formedness boundary.
        assert!(Term::NatDiv(0, Rc::new(n.clone())).check().is_err());
        // Non-natural operands are rejected.
        assert!(
            Term::NatDiv(4, Rc::new(Term::BvLit(Sort::Bv32, 0)))
                .check()
                .is_err()
        );
        // Opaque-atom linear equality: identical quotients decide equal,
        // which is exactly the shape contract/evidence agreement takes.
        let again = Term::NatDiv(4, Rc::new(n.clone()));
        assert_eq!(
            LinearForm::equal(&rows, &again).expect("decidable"),
            true,
            "identical quotients are linearly equal"
        );
        // A different divisor is a different atom: never wrongly unified.
        let halves = Term::NatDiv(2, Rc::new(n.clone()));
        assert_eq!(
            LinearForm::equal(&rows, &halves).expect("decidable"),
            false,
            "len/4 and len/2 do not unify"
        );
        // Substitution reaches inside the quotient.
        let replaced = rows.substitute("n", Sort::Nat, &Term::NatLit(16));
        assert_eq!(format!("{replaced}"), "16/4");
    }

    #[test]
    fn linear_form_arithmetic_reports_overflow_exactly() {
        // The protection mechanism itself: scaling or adding past i128
        // range reports inexactness instead of wrapping — evidence terms
        // are adversarial input and silent wrapping would be unsound.
        let mut form = LinearForm::zero();
        form.coefficients.insert("x:Nat".to_string(), i128::MAX);
        assert!(!form.scale(2));
        let mut small = LinearForm::zero();
        small.coefficients.insert("x:Nat".to_string(), 1);
        assert!(small.scale(2));
        let mut big = LinearForm::zero();
        big.constant = i128::MAX;
        let mut one = LinearForm::zero();
        one.constant = 1;
        assert!(!big.add(&one));
        // NatScale with a huge multiplier overflows inside normalization
        // and must be an error, never a wrapped form.
        let huge = Term::NatScale(
            u64::MAX,
            Rc::new(Term::NatScale(u64::MAX, Rc::new(Term::var("x", Sort::Nat)))),
        );
        assert!(LinearForm::of(&huge).is_err());
    }

    #[test]
    fn adversarial_scale_coefficients_never_panic_or_lie() {
        // Deeply nested adversarial scaling in hypotheses: decisions must
        // remain sound — a genuinely unimplied goal stays unproven.
        let huge = Term::NatScale(
            u64::MAX,
            Rc::new(Term::NatScale(3, Rc::new(Term::var("x", Sort::Nat)))),
        );
        let huge2 = Term::NatScale(u64::MAX, Rc::new(Term::var("y", Sort::Nat)));
        let hypothesis = NatCmp::Le(huge.clone(), huge2.clone());
        // x + 1 <= y is NOT implied by the hypothesis (x = y = 0 is a
        // countermodel); the decision must never be True.
        let goal = NatCmp::Le(
            Term::NatAdd(Rc::new(Term::var("x", Sort::Nat)), Rc::new(Term::NatLit(1))),
            Term::var("y", Sort::Nat),
        );
        let decision = goal.decide_under(&[hypothesis]).expect("decision");
        assert_ne!(decision, Decision::True);
    }

    #[test]
    fn nonnegativity_closes_the_compositional_nowrap_chain() {
        // The copy2 call-chain obligation: from dst + 2n <= u64::MAX the
        // checker must derive dst + n <= u64::MAX — impossible over
        // unbounded integers (negative n satisfies both sides) and exact
        // once atom non-negativity constrains the system.
        let atom = |name: &'static str| Term::var(name, Sort::Nat);
        let max = Term::NatLit(u64::MAX);
        let plus = |a: Term, b: Term| Term::NatAdd(Rc::new(a), Rc::new(b));
        let two_n = plus(atom("n"), atom("n"));
        let hypothesis = NatCmp::Le(plus(atom("dst"), two_n), max.clone());
        let goal = NatCmp::Le(plus(atom("dst"), atom("n")), max);
        assert_eq!(
            goal.decide_under(&[hypothesis]).expect("decision"),
            Decision::True
        );
    }

    #[test]
    fn fold_rules_empty_and_step() {
        let inner = Term::Fold {
            recurrence: "sum32",
            memory: "src0",
            low: Rc::new(Term::NatLit(0)),
            high: Rc::new(Term::NatLit(0)),
            init: Rc::new(Term::BvLit(Sort::Bv32, 5)),
            step_var: "i",
            acc_var: "acc",
            step: Rc::new(Term::Var("acc", Sort::Bv32)),
        };
        let empty = fold_empty(&inner).expect("empty fold");
        assert_eq!(
            empty,
            Term::BvLit(Sort::Bv32, 5),
            "empty fold is the initial value"
        );

        let open = Term::Fold {
            recurrence: "sum32",
            memory: "src0",
            low: Rc::new(Term::NatLit(0)),
            high: Rc::new(nat_var("k")),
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
        let (prefix, unfolded) = unfold_step_once(&open).expect("unfold recipe");
        // The unfolded body references the prefix fold at high-1 and
        // instantiates the iteration variable at the same position.
        let rendered = format!("{unfolded}");
        assert!(
            rendered.contains("sum32(src0, 0, (k:Nat - 1))"),
            "unfold keeps the prefix fold at high-1: {rendered}"
        );
        assert!(
            rendered.contains("src0[(k:Nat - 1)]"),
            "unfold instantiates the iteration variable at high-1: {rendered}"
        );
        drop(prefix);
    }

    #[test]
    fn subtraction_equality_requires_nonnegative_discharge() {
        let x = nat_var("x");
        let lhs = Term::NatAdd(
            Rc::new(Term::NatSub(Rc::new(x.clone()), Rc::new(Term::NatLit(1)))),
            Rc::new(Term::NatLit(1)),
        );
        let eq = NatCmp::Eq(lhs, x.clone());
        assert_eq!(
            eq.decide().expect("decision"),
            Decision::Unknown,
            "x-1+1 is x only where x-1 is meaningful"
        );
        let guarded = [NatCmp::Le(Term::NatLit(1), x)];
        assert_eq!(
            eq.decide_under(&guarded).expect("decision"),
            Decision::True,
            "the same equality is exact once the subtraction guard is proven"
        );
    }

    #[test]
    fn subtraction_falsehood_also_requires_nonnegative_discharge() {
        let x = nat_var("x");
        let eq = NatCmp::Eq(
            x.clone(),
            Term::NatSub(Rc::new(x.clone()), Rc::new(Term::NatLit(1))),
        );
        assert_eq!(
            eq.decide().expect("decision"),
            Decision::Unknown,
            "even refutation is only meaningful once x-1 is defined"
        );
        let guarded = [NatCmp::Le(Term::NatLit(1), x)];
        assert_eq!(
            eq.decide_under(&guarded).expect("decision"),
            Decision::False,
            "x is never x-1 once the subtraction is meaningful"
        );
    }

    #[test]
    fn division_shift_identities_decide() {
        use crate::logic::{NatCmp, Sort, Term};
        use std::rc::Rc;
        let k = || Term::var("k", Sort::Nat);
        let four = || Term::NatLit(4);
        // (k-4)/4 + 1 vs k/4 - the bpp>1 lane join identity.
        let lhs = Term::NatAdd(
            Rc::new(Term::NatDiv(
                4,
                Rc::new(Term::NatSub(Rc::new(k()), Rc::new(four()))),
            )),
            Rc::new(Term::NatLit(1)),
        );
        let rhs = Term::NatDiv(4, Rc::new(k()));
        let lhs = crate::symexec::simplify(&lhs);
        let rhs = crate::symexec::simplify(&rhs);
        let eq = NatCmp::Eq(lhs.clone(), rhs.clone());
        assert_eq!(
            eq.decide().expect("decided"),
            crate::logic::Decision::Unknown,
            "the lane join identity requires the readback positivity guard"
        );
        // Under the positivity hypothesis k >= 4 (the positions where the
        // readback exists): k - 4 does not truncate.
        let hypo = NatCmp::Le(four(), k());
        assert_eq!(
            eq.decide_under(&[hypo]).expect("decided"),
            crate::logic::Decision::True
        );
        // And the edge equality: (k-4) - 4*((k-4)/4) vs k - 4*(k/4).
        let edge_l = Term::NatSub(
            Rc::new(Term::NatSub(Rc::new(k()), Rc::new(four()))),
            Rc::new(Term::NatScale(
                4,
                Rc::new(Term::NatDiv(
                    4,
                    Rc::new(Term::NatSub(Rc::new(k()), Rc::new(four()))),
                )),
            )),
        );
        let edge_r = Term::NatSub(
            Rc::new(k()),
            Rc::new(Term::NatScale(4, Rc::new(Term::NatDiv(4, Rc::new(k()))))),
        );
        let edge_l = crate::symexec::simplify(&edge_l);
        let edge_r = crate::symexec::simplify(&edge_r);
        let eeq = NatCmp::Eq(edge_l, edge_r);
        assert_eq!(
            eeq.decide().expect("decided"),
            crate::logic::Decision::Unknown,
            "the edge equality requires the readback positivity guard"
        );
        assert_eq!(
            eeq.decide_under(&[NatCmp::Le(Term::NatLit(4), k())])
                .expect("decided"),
            crate::logic::Decision::True
        );
    }

    #[test]
    fn normalize_nat_under_cancels_base_address_noise() {
        use crate::logic::{NatCmp, Sort, Term};
        use std::rc::Rc;
        let i = || Term::var("i", Sort::Nat);
        let dst = || Term::var("dst", Sort::Nat);
        let minus4 = Term::NatSub(Rc::new(i()), Rc::new(Term::NatLit(4)));
        let raw = Term::NatSub(
            Rc::new(Term::NatAdd(Rc::new(dst()), Rc::new(minus4.clone()))),
            Rc::new(dst()),
        );
        let guard = NatCmp::Le(Term::NatLit(4), i());
        assert_eq!(
            crate::logic::normalize_nat_under(&raw, &[guard]),
            minus4,
            "guarded linear cancellation computes the logical byte position"
        );
        // Without the inner subtraction guard the semantic equality is not
        // established, so normalization must conservatively keep the raw term.
        assert_eq!(
            crate::logic::normalize_nat_under(&raw, &[]),
            raw,
            "unguarded cancellation is not adopted"
        );
    }

    #[test]
    fn division_add_shift_identities_decide() {
        use crate::logic::{NatCmp, Sort, Term};
        use std::rc::Rc;
        let i = || Term::var("i", Sort::Nat);
        let qshifted = crate::symexec::simplify(&Term::NatDiv(
            4,
            Rc::new(Term::NatAdd(Rc::new(i()), Rc::new(Term::NatLit(4)))),
        ));
        let expected = Term::NatAdd(
            Rc::new(Term::NatDiv(4, Rc::new(i()))),
            Rc::new(Term::NatLit(1)),
        );
        assert_eq!(
            qshifted,
            crate::symexec::simplify(&expected),
            "floor((i+4)/4) rewrites to floor(i/4)+1"
        );
        // Non-multiples must stay opaque: floor((i+3)/4) is not a constant
        // shift of floor(i/4).
        let nonmultiple = Term::NatDiv(
            4,
            Rc::new(Term::NatAdd(Rc::new(i()), Rc::new(Term::NatLit(3)))),
        );
        assert_eq!(crate::symexec::simplify(&nonmultiple), nonmultiple);
        // The edge identity for the peeled readback: edge(i+4) = edge(i),
        // with no additional hypothesis beyond the division axioms.
        let edge = |position: Term| {
            Term::NatSub(
                Rc::new(position.clone()),
                Rc::new(Term::NatScale(
                    4,
                    Rc::new(Term::NatDiv(4, Rc::new(position))),
                )),
            )
        };
        let plus4 = Term::NatAdd(Rc::new(i()), Rc::new(Term::NatLit(4)));
        let lhs = crate::symexec::simplify(&edge(plus4));
        let rhs = crate::symexec::simplify(&edge(i()));
        assert_eq!(
            NatCmp::Eq(lhs, rhs).decide().expect("decision"),
            crate::logic::Decision::True,
            "edge(i+4) = edge(i) decides from the addition floor-shift"
        );
    }

    #[test]
    fn fold_binders_are_scope_protected_from_outer_hypotheses() {
        // The capture vector: natural subtraction normalization is exact
        // only when the subtracted form is provably non-negative, and that
        // discharge uses the hypotheses in scope.  A hypothesis about the
        // OUTER `i` — say i >= 1 from a loop entry condition — must never
        // justify rewriting `(i-1)+1` to `i` inside the fold step, where
        // `i` is the per-index binder and range positions include zero.
        let i_hypothesis = NatCmp::Le(Term::NatLit(1), nat_var("i"));
        let subtractive = Term::NatAdd(
            Rc::new(Term::NatSub(
                Rc::new(nat_var("i")),
                Rc::new(Term::NatLit(1)),
            )),
            Rc::new(Term::NatLit(1)),
        );
        let step = Term::Load8("mem0", Rc::new(subtractive));
        let fold = Term::Fold {
            recurrence: "sum32",
            memory: "mem0",
            low: Rc::new(Term::NatLit(0)),
            high: Rc::new(nat_var("n")),
            init: Rc::new(Term::BvLit(Sort::Bv32, 0)),
            step_var: "i",
            acc_var: "acc",
            step: Rc::new(step),
        };
        let normalized = normalize_nats_under(&fold, std::slice::from_ref(&i_hypothesis));
        let preserved = match &normalized {
            Term::Fold { step, .. } => matches!(
                step.as_ref(),
                Term::Load8(_, idx) if matches!(idx.as_ref(), Term::NatAdd(a, _) if matches!(a.as_ref(), Term::NatSub(_, _)))
            ),
            _ => false,
        };
        assert!(
            preserved,
            "the captured hypothesis must not discharge binder arithmetic: {normalized}"
        );
        // The accumulator binder is protected in exactly the same way, in
        // its own sort: an outer equality about `acc` must not rewrite
        // positions inside the step either.
        let acc_hypothesis = NatCmp::Eq(
            Term::BvToNat(Rc::new(Term::Var("acc", Sort::Bv32))),
            nat_var("i"),
        );
        let normalized_acc = normalize_nats_under(&fold, std::slice::from_ref(&acc_hypothesis));
        let step_intact = matches!(
            &normalized_acc,
            Term::Fold { step, .. } if matches!(
                step.as_ref(),
                Term::Load8(_, idx) if matches!(idx.as_ref(), Term::NatAdd(a, _) if matches!(a.as_ref(), Term::NatSub(_, _)))
            )
        );
        assert!(
            step_intact,
            "accumulator capture must not rewrite the step: {normalized_acc}"
        );
        // Outside any binder the very same hypothesis discharges the
        // non-negativity and the normalization fires — the protection is
        // scoped to the binder, not a blanket refusal.
        let open = Term::Load8(
            "mem0",
            Rc::new(Term::NatAdd(
                Rc::new(Term::NatSub(
                    Rc::new(nat_var("i")),
                    Rc::new(Term::NatLit(1)),
                )),
                Rc::new(Term::NatLit(1)),
            )),
        );
        let rewritten = normalize_nats_under(&open, std::slice::from_ref(&i_hypothesis));
        let applied = matches!(&rewritten, Term::Load8(_, idx) if matches!(idx.as_ref(), Term::Var(v, Sort::Nat) if *v == "i"));
        assert!(
            applied,
            "outer positions still normalize exactly: {rewritten}"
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

    #[test]
    fn deep_natural_normalization_enables_division_shift() {
        let i = nat_var("i");
        let raw_inner = Term::NatSub(
            Rc::new(Term::NatAdd(
                Rc::new(Term::NatAdd(Rc::new(i.clone()), Rc::new(Term::NatLit(1)))),
                Rc::new(Term::NatLit(4)),
            )),
            Rc::new(Term::NatLit(1)),
        );
        let raw = Term::NatDiv(4, Rc::new(raw_inner));
        let normalized = normalize_nats_under(&raw, &[]);
        let simplified = crate::symexec::simplify(&normalized);
        let expected = Term::NatAdd(
            Rc::new(Term::NatDiv(4, Rc::new(i))),
            Rc::new(Term::NatLit(1)),
        );
        assert_eq!(
            simplified, expected,
            "linear position noise must canonicalize before the floor-shift rewrite"
        );
    }
}
