//! The arena image of the congruence engine: hypothesis-scoped congruence
//! checking, empty-fold elimination, equality rewriting, refolding of
//! step applications, and the constructor-matched deep recursion.
//!
//! Migration discipline: exact replication of the legacy algorithm -
//! same transformation order, same fuel accounting points, same
//! positive-only semantics.  The representation wins are the payoff:
//!
//! - `terms_equal_dag` collapses to id equality (hash-consing IS
//!   structural equality - the pointer-pair memoized recursion, its
//!   dag-space cost analysis, and its memo tables all disappear).
//! - Cache keys are `(TermId, TermId)` pairs: no owner vectors, no
//!   dangling-pointer discipline, no reuse hazard.  The hypothesis
//!   scoping discipline is unchanged - caches are still reset exactly
//!   where the legacy resets them.
//! - The template matcher cache is keyed by id pairs for the lifetime
//!   of one top-level match, exactly the legacy lifetime boundary.

use crate::arena::{Arena, Node, TermId};
use crate::arena_logic::{ALinearForm, ANatCmp, normalize_nats_under_arena};
use crate::arena_simplify::simplify_arena;
use crate::logic::{Decision, Sort};

// ---------------------------------------------------------------------------
// unfold_step_once: the one-step recurrence identity
// fold(low..high) = step[high-1](fold(low..high-1)).
// ---------------------------------------------------------------------------

pub fn unfold_step_once_arena(arena: &mut Arena, fold: TermId) -> Option<(TermId, TermId)> {
    if let Node::Fold {
        recurrence,
        memory,
        low,
        high,
        init,
        step_var,
        acc_var,
        step,
    } = arena.node(fold).clone()
    {
        let one = arena.nat_lit(1);
        let prefix_high = arena.nat_sub(high, one);
        let prefix = arena.intern(Node::Fold {
            recurrence,
            memory,
            low,
            high: prefix_high,
            init,
            step_var,
            acc_var,
            step,
        });
        let step_sort = arena.sort(step);
        let unfolded = arena.substitute(step, step_var, Sort::Nat, prefix_high);
        let unfolded = arena.substitute(unfolded, acc_var, step_sort, prefix);
        return Some((prefix, unfolded));
    }
    None
}

// ---------------------------------------------------------------------------
// rewrite_empty_folds: deep empty-fold elimination, bottom-up.  Memoized
// per congruence invocation through the shared rewrite cache (keyed by
// TermId - valid for the fixed hypothesis basis of the invocation).
// ---------------------------------------------------------------------------

pub fn rewrite_empty_folds(arena: &mut Arena, id: TermId, hypotheses: &[ANatCmp]) -> TermId {
    if let Some(hit) = arena.rewrite_cache.borrow().get(&id).copied() {
        return hit;
    }
    let result = rewrite_empty_folds_uncached(arena, id, hypotheses);
    arena.rewrite_cache.borrow_mut().insert(id, result);
    result
}

fn rewrite_empty_folds_uncached(arena: &mut Arena, id: TermId, hypotheses: &[ANatCmp]) -> TermId {
    let node = arena.node(id).clone();
    let rewritten = match node {
        Node::Zext(s, inner) => {
            let ch = rewrite_empty_folds(arena, inner, hypotheses);
            arena.zext(s, ch)
        }
        Node::Trunc(s, inner) => {
            let ch = rewrite_empty_folds(arena, inner, hypotheses);
            arena.trunc(s, ch)
        }
        Node::NatToBv(s, inner) => {
            let ch = rewrite_empty_folds(arena, inner, hypotheses);
            arena.nat_to_bv(s, ch)
        }
        Node::BvToNat(inner) => {
            let ch = rewrite_empty_folds(arena, inner, hypotheses);
            arena.bv_to_nat(ch)
        }
        Node::BvAdd(a, b) => {
            let (sa, sb) = (
                rewrite_empty_folds(arena, a, hypotheses),
                rewrite_empty_folds(arena, b, hypotheses),
            );
            arena.bv_add(sa, sb)
        }
        Node::BvSub(a, b) => {
            let (sa, sb) = (
                rewrite_empty_folds(arena, a, hypotheses),
                rewrite_empty_folds(arena, b, hypotheses),
            );
            arena.bv_sub(sa, sb)
        }
        Node::BvXor(a, b) => {
            let (sa, sb) = (
                rewrite_empty_folds(arena, a, hypotheses),
                rewrite_empty_folds(arena, b, hypotheses),
            );
            arena.bv_xor(sa, sb)
        }
        Node::BvAnd(a, b) => {
            let (sa, sb) = (
                rewrite_empty_folds(arena, a, hypotheses),
                rewrite_empty_folds(arena, b, hypotheses),
            );
            arena.bv_and(sa, sb)
        }
        Node::BvUlt(a, b) => {
            let (sa, sb) = (
                rewrite_empty_folds(arena, a, hypotheses),
                rewrite_empty_folds(arena, b, hypotheses),
            );
            arena.bv_ult(sa, sb)
        }
        Node::BvUle(a, b) => {
            let (sa, sb) = (
                rewrite_empty_folds(arena, a, hypotheses),
                rewrite_empty_folds(arena, b, hypotheses),
            );
            arena.bv_ule(sa, sb)
        }
        Node::BvSelect(c, t, e) => {
            let sc = rewrite_empty_folds(arena, c, hypotheses);
            let st = rewrite_empty_folds(arena, t, hypotheses);
            let se = rewrite_empty_folds(arena, e, hypotheses);
            arena.bv_select(sc, st, se)
        }
        Node::BvShr(inner, k) => {
            let ch = rewrite_empty_folds(arena, inner, hypotheses);
            arena.bv_shr(ch, k)
        }
        Node::NatAdd(a, b) => {
            let (sa, sb) = (
                rewrite_empty_folds(arena, a, hypotheses),
                rewrite_empty_folds(arena, b, hypotheses),
            );
            arena.nat_add(sa, sb)
        }
        Node::NatSub(a, b) => {
            let (sa, sb) = (
                rewrite_empty_folds(arena, a, hypotheses),
                rewrite_empty_folds(arena, b, hypotheses),
            );
            arena.nat_sub(sa, sb)
        }
        Node::NatScale(k, inner) => {
            let ch = rewrite_empty_folds(arena, inner, hypotheses);
            arena.nat_scale(k, ch)
        }
        Node::NatDiv(k, inner) => {
            let ch = rewrite_empty_folds(arena, inner, hypotheses);
            arena.nat_div(k, ch)
        }
        Node::Load8(memory, address) => {
            let ch = rewrite_empty_folds(arena, address, hypotheses);
            arena.intern(Node::Load8(memory, ch))
        }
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
            let sl = rewrite_empty_folds(arena, low, hypotheses);
            let sh = rewrite_empty_folds(arena, high, hypotheses);
            let si = rewrite_empty_folds(arena, init, hypotheses);
            arena.intern(Node::Fold {
                recurrence,
                memory,
                low: sl,
                high: sh,
                init: si,
                step_var,
                acc_var,
                step,
            })
        }
        _ => id,
    };
    if let Node::Fold {
        low, high, init, ..
    } = arena.node(rewritten).clone()
    {
        if matches!(
            ANatCmp::Eq(low, high).decide_under(arena, hypotheses),
            Ok(Decision::True)
        ) {
            return init;
        }
    }
    rewritten
}

// ---------------------------------------------------------------------------
// rewrite_with_equalities: solve lone unit-coefficient variable equalities
// and substitute them away.  Exact legacy discipline, including the
// atom-key string discipline and the plain-variable reversibility tests.
// ---------------------------------------------------------------------------

pub fn rewrite_with_equalities(arena: &mut Arena, id: TermId, hypotheses: &[ANatCmp]) -> TermId {
    let mut result = id;
    for hypothesis in hypotheses {
        let ANatCmp::Eq(a, b) = hypothesis else {
            continue;
        };
        let (a, b) = (*a, *b);
        let Ok(mut difference) = ALinearForm::of(arena, a) else {
            continue;
        };
        let Ok(mut neg) = ALinearForm::of(arena, b) else {
            continue;
        };
        if !neg.scale(-1) || !difference.add(&neg) {
            continue;
        }
        for (atom, coefficient) in difference.coefficients.clone() {
            if coefficient.abs() != 1 {
                continue;
            }
            let Some(varname) = atom.strip_suffix(":Nat") else {
                continue;
            };
            if varname.contains(' ')
                || varname.contains('(')
                || !varname
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                continue;
            }
            let mut rest = difference.clone();
            rest.coefficients.remove(&atom);
            if !rest.scale(-coefficient) {
                continue;
            }
            if rest.constant < 0 {
                continue;
            }
            let Ok(constant) = u64::try_from(rest.constant) else {
                continue;
            };
            let mut rebuilt = arena.nat_lit(constant);
            let mut terms: Vec<(&String, &i128)> = rest.coefficients.iter().collect();
            terms.sort();
            let mut reversible = true;
            for (atom_key, coeff) in terms {
                let Some(name) = atom_key.strip_suffix(":Nat") else {
                    reversible = false;
                    break;
                };
                if name.contains(' ')
                    || name.contains('(')
                    || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                {
                    reversible = false;
                    break;
                }
                let atom_term = arena.var(name, Sort::Nat);
                for _ in 0..*coeff {
                    rebuilt = arena.nat_add(rebuilt, atom_term);
                }
                if *coeff < 0 {
                    reversible = false;
                    break;
                }
            }
            if !reversible {
                continue;
            }
            let var_sym = arena.intern_symbol(varname);
            result = arena.substitute(result, var_sym, Sort::Nat, rebuilt);
            break;
        }
    }
    result
}

// ---------------------------------------------------------------------------
// collapse_trunc_zext: the standalone trunc-of-zext collapse.
// ---------------------------------------------------------------------------

pub fn collapse_trunc_zext(arena: &mut Arena, id: TermId) -> TermId {
    let node = arena.node(id).clone();
    match node {
        Node::Trunc(sort, inner) => {
            let inner = collapse_trunc_zext(arena, inner);
            if let Node::Zext(_, x) = arena.node(inner).clone() {
                let truncw = sort.bv_width();
                let innerw = arena.sort(x).bv_width();
                if let (Some(tw), Some(xw)) = (truncw, innerw) {
                    if tw <= xw {
                        let t2 = arena.trunc(sort, x);
                        return collapse_trunc_zext(arena, t2);
                    }
                }
            }
            arena.trunc(sort, inner)
        }
        Node::BvAdd(a, b) => {
            let (sa, sb) = (collapse_trunc_zext(arena, a), collapse_trunc_zext(arena, b));
            arena.bv_add(sa, sb)
        }
        Node::BvSub(a, b) => {
            let (sa, sb) = (collapse_trunc_zext(arena, a), collapse_trunc_zext(arena, b));
            arena.bv_sub(sa, sb)
        }
        Node::BvXor(a, b) => {
            let (sa, sb) = (collapse_trunc_zext(arena, a), collapse_trunc_zext(arena, b));
            arena.bv_xor(sa, sb)
        }
        Node::BvAnd(a, b) => {
            let (sa, sb) = (collapse_trunc_zext(arena, a), collapse_trunc_zext(arena, b));
            arena.bv_and(sa, sb)
        }
        Node::BvUlt(a, b) => {
            let (sa, sb) = (collapse_trunc_zext(arena, a), collapse_trunc_zext(arena, b));
            arena.bv_ult(sa, sb)
        }
        Node::BvUle(a, b) => {
            let (sa, sb) = (collapse_trunc_zext(arena, a), collapse_trunc_zext(arena, b));
            arena.bv_ule(sa, sb)
        }
        Node::BvSelect(c, t, e) => {
            let sc = collapse_trunc_zext(arena, c);
            let st = collapse_trunc_zext(arena, t);
            let se = collapse_trunc_zext(arena, e);
            arena.bv_select(sc, st, se)
        }
        Node::BvShr(x, k) => {
            let ch = collapse_trunc_zext(arena, x);
            arena.bv_shr(ch, k)
        }
        _ => id,
    }
}

// ---------------------------------------------------------------------------
// contains_natdiv: strided-division occurrence scan.  In the arena the
// dag deduplication is a no-op cost concern - ids are the sharing - but
// the scan still memoizes because deep chains revisit shared positions.
// ---------------------------------------------------------------------------

fn contains_natdiv(arena: &Arena, id: TermId) -> bool {
    fn scan(arena: &Arena, id: TermId, seen: &mut std::collections::HashSet<TermId>) -> bool {
        if !seen.insert(id) {
            return false;
        }
        match arena.node(id) {
            Node::NatDiv(..) => true,
            Node::NatAdd(a, b)
            | Node::NatSub(a, b)
            | Node::BvAdd(a, b)
            | Node::BvSub(a, b)
            | Node::BvXor(a, b)
            | Node::BvAnd(a, b)
            | Node::BvUlt(a, b)
            | Node::BvUle(a, b) => scan(arena, *a, seen) || scan(arena, *b, seen),
            Node::BvSelect(c, t, e) => {
                scan(arena, *c, seen) || scan(arena, *t, seen) || scan(arena, *e, seen)
            }
            Node::NatScale(_, x)
            | Node::Zext(_, x)
            | Node::Trunc(_, x)
            | Node::NatToBv(_, x)
            | Node::BvToNat(x)
            | Node::BvShr(x, _) => scan(arena, *x, seen),
            Node::Load8(_, x) => scan(arena, *x, seen),
            Node::Fold {
                low,
                high,
                init,
                step,
                ..
            } => {
                scan(arena, *low, seen)
                    || scan(arena, *high, seen)
                    || scan(arena, *init, seen)
                    || scan(arena, *step, seen)
            }
            _ => false,
        }
    }
    scan(arena, id, &mut std::collections::HashSet::new())
}

// ---------------------------------------------------------------------------
// substitute_var: structural (capture-ignoring) substitution keyed by
// name - exact legacy discipline.  Used only on template positions where
// the legacy used it; the capture-avoiding substitution lives in the
// arena proper.
// ---------------------------------------------------------------------------

fn substitute_var(arena: &mut Arena, id: TermId, var: &str, value: TermId) -> TermId {
    let node = arena.node(id).clone();
    match node {
        Node::Var(name, _) if arena.symbol(name) == var => value,
        Node::NatAdd(a, b) => {
            let (sa, sb) = (
                substitute_var(arena, a, var, value),
                substitute_var(arena, b, var, value),
            );
            arena.nat_add(sa, sb)
        }
        Node::NatSub(a, b) => {
            let (sa, sb) = (
                substitute_var(arena, a, var, value),
                substitute_var(arena, b, var, value),
            );
            arena.nat_sub(sa, sb)
        }
        Node::NatScale(k, x) => {
            let ch = substitute_var(arena, x, var, value);
            arena.nat_scale(k, ch)
        }
        Node::NatDiv(k, x) => {
            let ch = substitute_var(arena, x, var, value);
            arena.nat_div(k, ch)
        }
        Node::BvAdd(a, b) => {
            let (sa, sb) = (
                substitute_var(arena, a, var, value),
                substitute_var(arena, b, var, value),
            );
            arena.bv_add(sa, sb)
        }
        Node::BvSub(a, b) => {
            let (sa, sb) = (
                substitute_var(arena, a, var, value),
                substitute_var(arena, b, var, value),
            );
            arena.bv_sub(sa, sb)
        }
        Node::BvXor(a, b) => {
            let (sa, sb) = (
                substitute_var(arena, a, var, value),
                substitute_var(arena, b, var, value),
            );
            arena.bv_xor(sa, sb)
        }
        Node::BvAnd(a, b) => {
            let (sa, sb) = (
                substitute_var(arena, a, var, value),
                substitute_var(arena, b, var, value),
            );
            arena.bv_and(sa, sb)
        }
        Node::BvUlt(a, b) => {
            let (sa, sb) = (
                substitute_var(arena, a, var, value),
                substitute_var(arena, b, var, value),
            );
            arena.bv_ult(sa, sb)
        }
        Node::BvUle(a, b) => {
            let (sa, sb) = (
                substitute_var(arena, a, var, value),
                substitute_var(arena, b, var, value),
            );
            arena.bv_ule(sa, sb)
        }
        Node::Zext(w, x) => {
            let ch = substitute_var(arena, x, var, value);
            arena.zext(w, ch)
        }
        Node::Trunc(w, x) => {
            let ch = substitute_var(arena, x, var, value);
            arena.trunc(w, ch)
        }
        Node::NatToBv(w, x) => {
            let ch = substitute_var(arena, x, var, value);
            arena.nat_to_bv(w, ch)
        }
        Node::BvToNat(x) => {
            let ch = substitute_var(arena, x, var, value);
            arena.bv_to_nat(ch)
        }
        Node::BvShr(x, k) => {
            let ch = substitute_var(arena, x, var, value);
            arena.bv_shr(ch, k)
        }
        Node::Load8(m, x) => {
            let ch = substitute_var(arena, x, var, value);
            arena.intern(Node::Load8(m, ch))
        }
        Node::BvSelect(c, t, e) => {
            let sc = substitute_var(arena, c, var, value);
            let st = substitute_var(arena, t, var, value);
            let se = substitute_var(arena, e, var, value);
            arena.bv_select(sc, st, se)
        }
        _ => id,
    }
}

// ---------------------------------------------------------------------------
// Template matching machinery: mentions-holes, the matcher core, the
// top-level match cache, the fold-template collection, and the step
// address template discovery.
// ---------------------------------------------------------------------------

fn template_mentions_var(arena: &Arena, id: TermId, var: &str) -> bool {
    match arena.node(id) {
        Node::Var(name, _) => arena.symbol(*name) == var,
        Node::NatAdd(a, b)
        | Node::NatSub(a, b)
        | Node::BvAdd(a, b)
        | Node::BvSub(a, b)
        | Node::BvXor(a, b)
        | Node::BvAnd(a, b)
        | Node::BvUlt(a, b)
        | Node::BvUle(a, b) => {
            template_mentions_var(arena, *a, var) || template_mentions_var(arena, *b, var)
        }
        Node::Zext(_, x) | Node::Trunc(_, x) | Node::NatToBv(_, x) | Node::BvToNat(x) => {
            template_mentions_var(arena, *x, var)
        }
        Node::BvShr(x, _) | Node::Load8(_, x) | Node::NatScale(_, x) | Node::NatDiv(_, x) => {
            template_mentions_var(arena, *x, var)
        }
        Node::BvSelect(c, t2, e) => {
            template_mentions_var(arena, *c, var)
                || template_mentions_var(arena, *t2, var)
                || template_mentions_var(arena, *e, var)
        }
        Node::Fold {
            low,
            high,
            init,
            step,
            ..
        } => {
            template_mentions_var(arena, *low, var)
                || template_mentions_var(arena, *high, var)
                || template_mentions_var(arena, *init, var)
                || template_mentions_var(arena, *step, var)
        }
        _ => false,
    }
}

type MatchHoles = (Option<TermId>, Option<TermId>);

fn match_step_template(
    arena: &Arena,
    template: TermId,
    term: TermId,
    acc_var: &str,
    step_var: &str,
) -> Option<MatchHoles> {
    // The cache lifetime boundary is exactly the legacy one: one
    // top-level match.  Keys are id pairs - no owners needed, ids are
    // stable for the arena's lifetime and every term in the match lives
    // in the same arena.
    thread_local! {
        static MATCH_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
        static MATCH_CACHE: std::cell::RefCell<
            std::collections::HashMap<(TermId, TermId), Option<MatchHoles>>,
        > = std::cell::RefCell::new(std::collections::HashMap::new());
    }
    struct DepthGuard;
    impl Drop for DepthGuard {
        fn drop(&mut self) {
            MATCH_DEPTH.with(|d| d.set(d.get() - 1));
        }
    }
    let is_top = MATCH_DEPTH.with(|d| {
        let top = d.get() == 0;
        d.set(d.get() + 1);
        top
    });
    let _guard = DepthGuard;
    if is_top {
        MATCH_CACHE.with(|c| c.borrow_mut().clear());
    }
    fn matched(
        arena: &Arena,
        template: TermId,
        term: TermId,
        acc_var: &str,
        step_var: &str,
    ) -> Option<MatchHoles> {
        let key = (template, term);
        if let Some(hit) = MATCH_CACHE.with(|c| c.borrow().get(&key).copied()) {
            return hit;
        }
        let result = match_step_template_core(arena, template, term, acc_var, step_var);
        MATCH_CACHE.with(|c| c.borrow_mut().insert(key, result));
        result
    }
    matched(arena, template, term, acc_var, step_var)
}

fn match_step_template_core(
    arena: &Arena,
    template: TermId,
    term: TermId,
    acc_var: &str,
    step_var: &str,
) -> Option<MatchHoles> {
    fn merge(hole: &mut Option<TermId>, value: TermId) -> bool {
        match hole {
            None => {
                *hole = Some(value);
                true
            }
            Some(prev) => *prev == value,
        }
    }
    if let Node::Var(name, _) = arena.node(template) {
        let sname = arena.symbol(*name);
        if sname == acc_var {
            return Some((Some(term), None));
        }
        if sname == step_var {
            return Some((None, Some(term)));
        }
    }
    // Natural positions mentioning the step variable capture opaquely -
    // exact legacy discipline: the capture is verified semantically at
    // the collapse check, so a loose capture is incompleteness at worst.
    if arena.sort(template) == Sort::Nat
        && !matches!(arena.node(template), Node::Var(_, _))
        && template_mentions_var(arena, template, step_var)
    {
        return Some((None, Some(term)));
    }
    fn combine(a: Option<MatchHoles>, b: Option<MatchHoles>) -> Option<MatchHoles> {
        let (Some((aa, ai)), Some((ba, bi))) = (a, b) else {
            return None;
        };
        let mut acc = aa;
        let mut idx = ai;
        if let Some(v) = ba {
            if !merge(&mut acc, v) {
                return None;
            }
        }
        if let Some(v) = bi {
            if !merge(&mut idx, v) {
                return None;
            }
        }
        Some((acc, idx))
    }
    match (arena.node(template).clone(), arena.node(term).clone()) {
        (Node::BvLit(s1, v1), Node::BvLit(s2, v2)) => {
            if s1 == s2 && v1 == v2 {
                Some((None, None))
            } else {
                None
            }
        }
        (Node::NatLit(v1), Node::NatLit(v2)) => {
            if v1 == v2 {
                Some((None, None))
            } else {
                None
            }
        }
        (Node::Var(n1, s1), Node::Var(n2, s2)) => {
            if n1 == n2 && s1 == s2 {
                Some((None, None))
            } else {
                None
            }
        }
        (Node::Trunc(w1, x1), Node::Trunc(w2, x2)) => {
            if w1 != w2 {
                return None;
            }
            match_step_template(arena, x1, x2, acc_var, step_var)
        }
        (Node::Zext(w1, x1), Node::Zext(w2, x2)) => {
            if w1 != w2 {
                return None;
            }
            match_step_template(arena, x1, x2, acc_var, step_var)
        }
        (Node::NatToBv(w1, x1), Node::NatToBv(w2, x2)) => {
            if w1 != w2 {
                return None;
            }
            match_step_template(arena, x1, x2, acc_var, step_var)
        }
        (Node::BvToNat(x1), Node::BvToNat(x2)) => {
            match_step_template(arena, x1, x2, acc_var, step_var)
        }
        (Node::BvShr(x1, k1), Node::BvShr(x2, k2)) => {
            if k1 != k2 {
                return None;
            }
            match_step_template(arena, x1, x2, acc_var, step_var)
        }
        (Node::Load8(m1, x1), Node::Load8(m2, x2)) => {
            if m1 != m2 {
                return None;
            }
            match_step_template(arena, x1, x2, acc_var, step_var)
        }
        (Node::BvSub(x1, y1), Node::BvSub(x2, y2))
        | (Node::NatSub(x1, y1), Node::NatSub(x2, y2))
        | (Node::BvUlt(x1, y1), Node::BvUlt(x2, y2))
        | (Node::BvUle(x1, y1), Node::BvUle(x2, y2)) => combine(
            match_step_template(arena, x1, x2, acc_var, step_var),
            match_step_template(arena, y1, y2, acc_var, step_var),
        ),
        (Node::BvAdd(x1, y1), Node::BvAdd(x2, y2))
        | (Node::BvXor(x1, y1), Node::BvXor(x2, y2))
        | (Node::BvAnd(x1, y1), Node::BvAnd(x2, y2))
        | (Node::NatAdd(x1, y1), Node::NatAdd(x2, y2)) => {
            // Exact legacy orientation discipline: direct first, crossed
            // only when the template side mentions a hole.
            fn mentions_hole(arena: &Arena, t: TermId, acc_var: &str, step_var: &str) -> bool {
                match arena.node(t) {
                    Node::Var(name, _) => {
                        let sname = arena.symbol(*name);
                        sname == acc_var || sname == step_var
                    }
                    Node::NatAdd(a, b)
                    | Node::NatSub(a, b)
                    | Node::BvAdd(a, b)
                    | Node::BvSub(a, b)
                    | Node::BvXor(a, b)
                    | Node::BvAnd(a, b)
                    | Node::BvUlt(a, b)
                    | Node::BvUle(a, b) => {
                        mentions_hole(arena, *a, acc_var, step_var)
                            || mentions_hole(arena, *b, acc_var, step_var)
                    }
                    Node::Zext(_, x)
                    | Node::Trunc(_, x)
                    | Node::NatToBv(_, x)
                    | Node::BvToNat(x) => mentions_hole(arena, *x, acc_var, step_var),
                    Node::BvShr(x, _)
                    | Node::Load8(_, x)
                    | Node::NatScale(_, x)
                    | Node::NatDiv(_, x) => mentions_hole(arena, *x, acc_var, step_var),
                    Node::BvSelect(c, t2, e) => {
                        mentions_hole(arena, *c, acc_var, step_var)
                            || mentions_hole(arena, *t2, acc_var, step_var)
                            || mentions_hole(arena, *e, acc_var, step_var)
                    }
                    _ => false,
                }
            }
            let direct = combine(
                match_step_template(arena, x1, x2, acc_var, step_var),
                match_step_template(arena, y1, y2, acc_var, step_var),
            );
            if direct.is_some() {
                return direct;
            }
            if !mentions_hole(arena, x1, acc_var, step_var)
                && !mentions_hole(arena, y1, acc_var, step_var)
            {
                return None;
            }
            combine(
                match_step_template(arena, x1, y2, acc_var, step_var),
                match_step_template(arena, y1, x2, acc_var, step_var),
            )
        }
        (Node::BvSelect(c1, t1, e1), Node::BvSelect(c2, t2, e2)) => combine(
            match_step_template(arena, c1, c2, acc_var, step_var),
            combine(
                match_step_template(arena, t1, t2, acc_var, step_var),
                match_step_template(arena, e1, e2, acc_var, step_var),
            ),
        ),
        _ => None,
    }
}

/// Find the load address template that mentions the step variable.
fn find_step_address_template(arena: &Arena, id: TermId, step_var: &str) -> Option<TermId> {
    match arena.node(id) {
        Node::Load8(_, addr) if template_mentions_var(arena, *addr, step_var) => Some(*addr),
        Node::BvAdd(a, b)
        | Node::BvSub(a, b)
        | Node::BvXor(a, b)
        | Node::BvAnd(a, b)
        | Node::NatAdd(a, b)
        | Node::NatSub(a, b)
        | Node::BvUlt(a, b)
        | Node::BvUle(a, b) => find_step_address_template(arena, *a, step_var)
            .or_else(|| find_step_address_template(arena, *b, step_var)),
        Node::Zext(_, x) | Node::Trunc(_, x) | Node::NatToBv(_, x) | Node::BvToNat(x) => {
            find_step_address_template(arena, *x, step_var)
        }
        Node::BvShr(x, _) | Node::NatScale(_, x) | Node::NatDiv(_, x) => {
            find_step_address_template(arena, *x, step_var)
        }
        Node::BvSelect(c, t2, e) => find_step_address_template(arena, *c, step_var)
            .or_else(|| find_step_address_template(arena, *t2, step_var))
            .or_else(|| find_step_address_template(arena, *e, step_var)),
        _ => None,
    }
}

/// One recurrence template for refolding.
struct FoldTemplate {
    step: TermId,
    acc_var: String,
    step_var: String,
}

fn collect_fold_templates(arena: &mut Arena, id: TermId, out: &mut Vec<(String, FoldTemplate)>) {
    use std::collections::HashSet;
    fn visit(
        arena: &mut Arena,
        id: TermId,
        out: &mut Vec<(String, FoldTemplate)>,
        seen: &mut HashSet<TermId>,
    ) {
        // Ids are the dag sharing: deduplicating by id visits every
        // distinct node exactly once - linear in the dag.
        if !seen.insert(id) {
            return;
        }
        match arena.node(id).clone() {
            Node::Fold {
                recurrence,
                step,
                step_var,
                acc_var,
                low,
                high,
                init,
                ..
            } => {
                let rec_name = arena.symbol(recurrence).to_string();
                if !out.iter().any(|(r, _)| *r == rec_name) {
                    // The template must be in the same canonical basis as
                    // the simplified chains it matches - canonical
                    // simplification of the step body, exactly legacy.
                    let simplified = simplify_arena(arena, step);
                    out.push((
                        rec_name,
                        FoldTemplate {
                            step: simplified,
                            acc_var: arena.symbol(acc_var).to_string(),
                            step_var: arena.symbol(step_var).to_string(),
                        },
                    ));
                }
                visit(arena, step, out, seen);
                visit(arena, low, out, seen);
                visit(arena, high, out, seen);
                visit(arena, init, out, seen);
            }
            Node::NatAdd(a, b)
            | Node::NatSub(a, b)
            | Node::BvAdd(a, b)
            | Node::BvSub(a, b)
            | Node::BvXor(a, b)
            | Node::BvAnd(a, b)
            | Node::BvUlt(a, b)
            | Node::BvUle(a, b) => {
                visit(arena, a, out, seen);
                visit(arena, b, out, seen);
            }
            Node::Zext(_, x) | Node::Trunc(_, x) | Node::NatToBv(_, x) | Node::BvToNat(x) => {
                visit(arena, x, out, seen)
            }
            Node::BvShr(x, _) | Node::Load8(_, x) | Node::NatScale(_, x) | Node::NatDiv(_, x) => {
                visit(arena, x, out, seen)
            }
            Node::BvSelect(c, t, e) => {
                visit(arena, c, out, seen);
                visit(arena, t, out, seen);
                visit(arena, e, out, seen);
            }
            _ => {}
        }
    }
    let mut seen = HashSet::new();
    visit(arena, id, out, &mut seen);
}

// ---------------------------------------------------------------------------
// refold_step_applications: collapse step-shaped applications around a
// fold back into the extended fold.  The memo is id-keyed - the dag
// sharing IS the memo space, no owner pairs.
// ---------------------------------------------------------------------------

pub fn refold_step_applications(arena: &mut Arena, id: TermId) -> TermId {
    use std::collections::HashMap;
    let mut templates = Vec::new();
    collect_fold_templates(arena, id, &mut templates);
    if templates.is_empty() {
        return id;
    }
    fn walk(
        arena: &mut Arena,
        id: TermId,
        templates: &[(String, FoldTemplate)],
        memo: &mut HashMap<TermId, TermId>,
    ) -> TermId {
        if let Some(hit) = memo.get(&id) {
            return *hit;
        }
        let node = arena.node(id).clone();
        // Bottom-up: children collapse first.
        let rebuilt = match node {
            Node::BvAdd(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, memo),
                    walk(arena, b, templates, memo),
                );
                arena.bv_add(sa, sb)
            }
            Node::BvSub(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, memo),
                    walk(arena, b, templates, memo),
                );
                arena.bv_sub(sa, sb)
            }
            Node::BvXor(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, memo),
                    walk(arena, b, templates, memo),
                );
                arena.bv_xor(sa, sb)
            }
            Node::BvAnd(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, memo),
                    walk(arena, b, templates, memo),
                );
                arena.bv_and(sa, sb)
            }
            Node::BvUlt(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, memo),
                    walk(arena, b, templates, memo),
                );
                arena.bv_ult(sa, sb)
            }
            Node::BvUle(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, memo),
                    walk(arena, b, templates, memo),
                );
                arena.bv_ule(sa, sb)
            }
            Node::NatAdd(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, memo),
                    walk(arena, b, templates, memo),
                );
                arena.nat_add(sa, sb)
            }
            Node::NatSub(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, memo),
                    walk(arena, b, templates, memo),
                );
                arena.nat_sub(sa, sb)
            }
            Node::Trunc(w, x) => {
                let ch = walk(arena, x, templates, memo);
                arena.trunc(w, ch)
            }
            Node::Zext(w, x) => {
                let ch = walk(arena, x, templates, memo);
                arena.zext(w, ch)
            }
            Node::NatToBv(w, x) => {
                let ch = walk(arena, x, templates, memo);
                arena.nat_to_bv(w, ch)
            }
            Node::BvToNat(x) => {
                let ch = walk(arena, x, templates, memo);
                arena.bv_to_nat(ch)
            }
            Node::BvShr(x, k) => {
                let ch = walk(arena, x, templates, memo);
                arena.bv_shr(ch, k)
            }
            Node::Load8(m, x) => {
                let ch = walk(arena, x, templates, memo);
                arena.intern(Node::Load8(m, ch))
            }
            Node::BvSelect(c, t, e) => {
                let sc = walk(arena, c, templates, memo);
                let st = walk(arena, t, templates, memo);
                let se = walk(arena, e, templates, memo);
                arena.bv_select(sc, st, se)
            }
            _ => id,
        };
        // Try to refold the rebuilt node against each recurrence template.
        for (recurrence, template) in templates {
            let attempt = match_step_template(
                arena,
                template.step,
                rebuilt,
                &template.acc_var,
                &template.step_var,
            );
            let Some((acc_out, idx_out)) = attempt else {
                continue;
            };
            let (Some(acc), Some(idx)) = (acc_out, idx_out) else {
                continue;
            };
            // Nested residues capture a still-uncollapsed round chain as
            // the accumulator: refold the capture itself first.
            let acc = if matches!(arena.node(acc), Node::Fold { .. }) {
                acc
            } else {
                walk(arena, acc, templates, memo)
            };
            if let Node::Fold {
                recurrence: acc_rec,
                memory,
                low,
                high,
                init,
                step_var,
                acc_var,
                step,
            } = arena.node(acc).clone()
            {
                // The accumulator must be the same recurrence, and the
                // step index must be exactly the fold's current high
                // bound.  The byte-consumed equality is decided
                // semantically through the address template, exactly
                // legacy.
                let addr_template =
                    find_step_address_template(arena, template.step, &template.step_var);
                let idx_can = simplify_arena(arena, idx);
                let high_can = simplify_arena(arena, high);
                let address_matches = match addr_template {
                    Some(at) => {
                        let sv_sym = template.step_var.clone();
                        let subst = substitute_var(arena, at, &sv_sym, high);
                        let expected = simplify_arena(arena, subst);
                        terms_congruent_core(arena, expected, idx_can, &[]) || expected == idx_can
                    }
                    None => idx_can == high_can,
                };
                if arena.symbol(acc_rec) == recurrence.as_str() && address_matches {
                    let one = arena.nat_lit(1);
                    let extended_raw = arena.nat_add(high, one);
                    let extended = simplify_arena(arena, extended_raw);
                    let collapsed_fold = arena.intern(Node::Fold {
                        recurrence: acc_rec,
                        memory,
                        low,
                        high: extended,
                        init,
                        step_var,
                        acc_var,
                        step,
                    });
                    memo.insert(id, collapsed_fold);
                    return collapsed_fold;
                }
            }
        }
        memo.insert(id, rebuilt);
        rebuilt
    }
    let mut memo = HashMap::new();
    walk(arena, id, &templates, &mut memo)
}

/// Iterate the refold pass to a fixpoint - exact legacy discipline:
/// simplify between passes, structural (id) equality for convergence,
/// eight-pass bound.
pub fn refold_step_applications_fixpoint(arena: &mut Arena, id: TermId) -> TermId {
    let mut current = refold_step_applications(arena, id);
    for _ in 0..8 {
        let simped = simplify_arena(arena, current);
        let next = refold_step_applications(arena, simped);
        if next == current {
            break;
        }
        current = next;
    }
    current
}

// ---------------------------------------------------------------------------
// The congruence core.  Cache discipline is exactly legacy: caches are
// thread-local and reset at every public boundary entry, verdicts are
// fuel-independent once derived with untruncated search, negative
// verdicts derived during a fuel-exhaustion epoch are never cached.
// TermIds replace the pointer pairs - CONG_OWNERS ceases to exist.
// ---------------------------------------------------------------------------

thread_local! {
    // Fuel is a property of the search, not the arena - it stays
    // thread-local.  The verdict and rewrite caches moved into the
    // arena: bare ids are only meaningful within one arena instance, so
    // a thread-local cache keyed by ids would be unsound across arenas.
    static CONG_FUEL: std::cell::Cell<u64> = std::cell::Cell::new(0);
    static CONG_FUEL_EXHAUSTIONS: std::cell::Cell<u64> = std::cell::Cell::new(0);
}

/// Reset the hypothesis-scoped congruence caches - exact legacy boundary.
pub fn congruence_reset_hypothesis_caches(arena: &Arena) {
    let budget = std::env::var("AMBER_CONG_FUEL")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .unwrap_or(2_000_000);
    CONG_FUEL.with(|fuel| fuel.set(budget));
    arena.cong_cache.borrow_mut().clear();
    arena.rewrite_cache.borrow_mut().clear();
}

fn congruence_fuel_exhausted() -> bool {
    CONG_FUEL.with(|fuel| {
        let left = fuel.get();
        if left == 0 {
            CONG_FUEL_EXHAUSTIONS.with(|events| events.set(events.get() + 1));
            true
        } else {
            fuel.set(left - 1);
            false
        }
    })
}

/// Structural equality is id equality - the entire memoized dag-pair
/// recursion of the legacy implementation collapses to one comparison.
pub fn terms_equal_dag(_arena: &Arena, a: TermId, b: TermId) -> bool {
    a == b
}

fn terms_congruent_core(arena: &mut Arena, a: TermId, b: TermId, hypotheses: &[ANatCmp]) -> bool {
    if a == b {
        return true;
    }
    let key = (a, b);
    if let Some(hit) = arena.cong_cache.borrow().get(&key).copied() {
        return hit;
    }
    if congruence_fuel_exhausted() {
        return false;
    }
    let epoch = CONG_FUEL_EXHAUSTIONS.with(|events| events.get());
    let result = terms_congruent_core_uncached(arena, a, b, hypotheses);
    // Exact legacy caching discipline: positive verdicts are theorems;
    // negative verdicts cache only when no fuel exhaustion occurred in
    // their subsearch.
    let tainted = !result && CONG_FUEL_EXHAUSTIONS.with(|events| events.get()) != epoch;
    if !tainted {
        arena.cong_cache.borrow_mut().insert(key, result);
    }
    result
}

fn terms_congruent_core_uncached(
    arena: &mut Arena,
    a: TermId,
    b: TermId,
    hypotheses: &[ANatCmp],
) -> bool {
    if a == b {
        return true;
    }
    if congruence_fuel_exhausted() {
        return false;
    }
    // Raw-phase deep matching first - exact legacy ordering.
    if congruence_deep(arena, a, b, hypotheses) {
        return true;
    }
    // Normalize both sides: deep empty-fold elimination first.
    let a = rewrite_empty_folds(arena, a, hypotheses);
    let b = rewrite_empty_folds(arena, b, hypotheses);
    let a_simplified = simplify_arena(arena, a);
    let b_simplified = simplify_arena(arena, b);
    if a_simplified == b_simplified {
        return true;
    }
    if a == b {
        return true;
    }
    // The normalized-phase deep matching proceeds on the simplified forms.
    congruence_deep(arena, a_simplified, b_simplified, hypotheses)
}

// ---------------------------------------------------------------------------
// Alpha-normalization of fold step bodies: both sides are renamed into
// one shared fresh binder namespace, exactly legacy - the fresh names are
// verified absent from both bodies, and both sides use the SAME names.
// ---------------------------------------------------------------------------

fn alpha_normalized_step_pair(
    arena: &mut Arena,
    left: TermId,
    left_step: &str,
    left_acc: &str,
    right: TermId,
    right_step: &str,
    right_acc: &str,
) -> (TermId, TermId) {
    use std::sync::atomic::{AtomicU64, Ordering};
    static FRESH: AtomicU64 = AtomicU64::new(0);
    loop {
        let id = FRESH.fetch_add(1, Ordering::Relaxed);
        let fresh_step = format!("$foldi{id}");
        let fresh_acc = format!("$folda{id}");
        let collision = |arena: &Arena, term: TermId| {
            arena.free_vars(term).iter().any(|(name, _)| {
                let s = arena.symbol(*name);
                s == fresh_step || s == fresh_acc
            })
        };
        if collision(arena, left) || collision(arena, right) {
            continue;
        }
        let normalize = |arena: &mut Arena, term: TermId, step_var: &str, acc_var: &str| {
            let fs = arena.var(&fresh_step, Sort::Nat);
            let sv = arena.intern_symbol(step_var);
            let renamed = arena.substitute(term, sv, Sort::Nat, fs);
            let acc_sort = arena.sort(renamed);
            let fa = arena.var(&fresh_acc, acc_sort);
            let av = arena.intern_symbol(acc_var);
            arena.substitute(renamed, av, acc_sort, fa)
        };
        let ln = normalize(arena, left, left_step, left_acc);
        let rn = normalize(arena, right, right_step, right_acc);
        return (ln, rn);
    }
}

// ---------------------------------------------------------------------------
// congruence_deep: the constructor-matched recursion, exact legacy rules
// and ordering - one-sided fold unfolding with the non-emptiness guard,
// trunc-wrapped fold unfolding, nat decision at natural positions,
// constructor-matched descent with the commutative orientation heuristic.
// ---------------------------------------------------------------------------

fn congruence_deep(arena: &mut Arena, a: TermId, b: TermId, hypotheses: &[ANatCmp]) -> bool {
    // Empty-range folds are exactly their initial value.
    let empty_init = |arena: &mut Arena, term: TermId| -> Option<TermId> {
        if let Node::Fold {
            low, high, init, ..
        } = arena.node(term).clone()
        {
            if matches!(
                ANatCmp::Eq(low, high).decide_under(arena, hypotheses),
                Ok(Decision::True)
            ) {
                return Some(init);
            }
        }
        None
    };
    if let Some(init) = empty_init(arena, a) {
        return terms_congruent_core(arena, init, b, hypotheses);
    }
    if let Some(init) = empty_init(arena, b) {
        return terms_congruent_core(arena, a, init, hypotheses);
    }
    // One-step unfolding requires the range non-empty - undecided means
    // no unfolding, exactly legacy.
    let nonempty = |arena: &mut Arena, fold: TermId| -> bool {
        if let Node::Fold { low, high, .. } = arena.node(fold).clone() {
            matches!(
                ANatCmp::Lt(low, high).decide_under(arena, hypotheses),
                Ok(Decision::True)
            )
        } else {
            false
        }
    };
    let a_is_fold = matches!(arena.node(a), Node::Fold { .. });
    let b_is_fold = matches!(arena.node(b), Node::Fold { .. });
    if a_is_fold && !b_is_fold {
        if nonempty(arena, a) {
            if let Some((_prefix, unfolded)) = unfold_step_once_arena(arena, a) {
                let prepared = prepare_unfolded(arena, unfolded, hypotheses);
                return terms_congruent_core(arena, prepared, b, hypotheses);
            }
        }
        return false;
    }
    if b_is_fold && !a_is_fold {
        if nonempty(arena, b) {
            if let Some((_prefix, unfolded)) = unfold_step_once_arena(arena, b) {
                let prepared = prepare_unfolded(arena, unfolded, hypotheses);
                return terms_congruent_core(arena, a, prepared, hypotheses);
            }
        }
        return false;
    }
    // Trunc-wrapped folds unfold inside the trunc, with the same
    // non-emptiness discipline and the exact legacy cross-check: only
    // unfold one side when the other is not already the same shape.
    let trunc_fold_unfold = |arena: &mut Arena, term: TermId| -> Option<TermId> {
        if let Node::Trunc(sort, inner) = arena.node(term).clone() {
            if matches!(arena.node(inner), Node::Fold { .. }) && nonempty(arena, inner) {
                if let Some((_prefix, unfolded)) = unfold_step_once_arena(arena, inner) {
                    return Some(arena.trunc(sort, unfolded));
                }
            }
        }
        None
    };
    let b_is_trunc_fold =
        matches!(arena.node(b), Node::Trunc(_, x) if matches!(arena.node(*x), Node::Fold { .. }));
    let a_is_trunc_fold =
        matches!(arena.node(a), Node::Trunc(_, x) if matches!(arena.node(*x), Node::Fold { .. }));
    if !b_is_trunc_fold {
        if let Some(unfolded) = trunc_fold_unfold(arena, a) {
            let prepared = prepare_unfolded(arena, unfolded, hypotheses);
            return terms_congruent_core(arena, prepared, b, hypotheses);
        }
    }
    if !a_is_trunc_fold {
        if let Some(unfolded) = trunc_fold_unfold(arena, b) {
            let prepared = prepare_unfolded(arena, unfolded, hypotheses);
            return terms_congruent_core(arena, a, prepared, hypotheses);
        }
    }
    if arena.sort(a) == Sort::Nat && arena.sort(b) == Sort::Nat {
        return matches!(
            ANatCmp::Eq(a, b).decide_under(arena, hypotheses),
            Ok(Decision::True)
        );
    }
    match (arena.node(a).clone(), arena.node(b).clone()) {
        (Node::Zext(s1, x), Node::Zext(s2, y)) => {
            s1 == s2 && terms_congruent_core(arena, x, y, hypotheses)
        }
        (Node::Trunc(s1, x), Node::Trunc(s2, y)) => {
            s1 == s2 && terms_congruent_core(arena, x, y, hypotheses)
        }
        (Node::NatToBv(s1, x), Node::NatToBv(s2, y)) => {
            s1 == s2 && terms_congruent_core(arena, x, y, hypotheses)
        }
        (Node::BvSub(x1, y1), Node::BvSub(x2, y2)) => {
            terms_congruent_core(arena, x1, x2, hypotheses)
                && terms_congruent_core(arena, y1, y2, hypotheses)
        }
        (Node::BvAdd(x1, y1), Node::BvAdd(x2, y2))
        | (Node::BvXor(x1, y1), Node::BvXor(x2, y2))
        | (Node::BvAnd(x1, y1), Node::BvAnd(x2, y2)) => {
            // Commutative operators: both orientations are sound to try.
            // Prefer the pairing whose immediate constructors already
            // agree - a search-order heuristic only, exactly legacy.
            let same_head = |arena: &Arena, a: TermId, b: TermId| {
                std::mem::discriminant(arena.node(a)) == std::mem::discriminant(arena.node(b))
            };
            let direct_heads =
                usize::from(same_head(arena, x1, x2)) + usize::from(same_head(arena, y1, y2));
            let crossed_heads =
                usize::from(same_head(arena, x1, y2)) + usize::from(same_head(arena, y1, x2));
            if crossed_heads > direct_heads {
                (terms_congruent_core(arena, x1, y2, hypotheses)
                    && terms_congruent_core(arena, y1, x2, hypotheses))
                    || (terms_congruent_core(arena, x1, x2, hypotheses)
                        && terms_congruent_core(arena, y1, y2, hypotheses))
            } else {
                (terms_congruent_core(arena, x1, x2, hypotheses)
                    && terms_congruent_core(arena, y1, y2, hypotheses))
                    || (terms_congruent_core(arena, x1, y2, hypotheses)
                        && terms_congruent_core(arena, y1, x2, hypotheses))
            }
        }
        (Node::BvUlt(x1, y1), Node::BvUlt(x2, y2)) | (Node::BvUle(x1, y1), Node::BvUle(x2, y2)) => {
            terms_congruent_core(arena, x1, x2, hypotheses)
                && terms_congruent_core(arena, y1, y2, hypotheses)
        }
        (Node::BvSelect(c1, t1, e1), Node::BvSelect(c2, t2, e2)) => {
            terms_congruent_core(arena, c1, c2, hypotheses)
                && terms_congruent_core(arena, t1, t2, hypotheses)
                && terms_congruent_core(arena, e1, e2, hypotheses)
        }
        (Node::BvShr(x, k1), Node::BvShr(y, k2)) => {
            k1 == k2 && terms_congruent_core(arena, x, y, hypotheses)
        }
        (Node::BvToNat(x), Node::BvToNat(y)) => terms_congruent_core(arena, x, y, hypotheses),
        (Node::Load8(m1, x), Node::Load8(m2, y)) => {
            m1 == m2 && terms_congruent_core(arena, x, y, hypotheses)
        }
        (
            Node::Fold {
                memory: m1,
                low: l1,
                high: h1,
                init: i1,
                step_var: sv1,
                acc_var: av1,
                step: st1,
                ..
            },
            Node::Fold {
                memory: m2,
                low: l2,
                high: h2,
                init: i2,
                step_var: sv2,
                acc_var: av2,
                step: st2,
                ..
            },
        ) => {
            // Steps compare up to alpha-equivalence in one shared fresh
            // binder namespace, exactly legacy.
            let sv1n = arena.symbol(sv1).to_string();
            let av1n = arena.symbol(av1).to_string();
            let sv2n = arena.symbol(sv2).to_string();
            let av2n = arena.symbol(av2).to_string();
            let (st1_alpha, st2_alpha) =
                alpha_normalized_step_pair(arena, st1, &sv1n, &av1n, st2, &sv2n, &av2n);
            m1 == m2
                && terms_congruent_core(arena, l1, l2, hypotheses)
                && terms_congruent_core(arena, h1, h2, hypotheses)
                && terms_congruent_core(arena, i1, i2, hypotheses)
                && terms_congruent_core(arena, st1_alpha, st2_alpha, hypotheses)
        }
        _ => false,
    }
}

/// Prepare arithmetic manufactured by a fold unfolding - exact legacy:
/// hypothesis equalities first, then guarded deep natural normalization.
fn prepare_unfolded(arena: &mut Arena, id: TermId, hypotheses: &[ANatCmp]) -> TermId {
    let rewritten = rewrite_with_equalities(arena, id, hypotheses);
    normalize_nats_under_arena(arena, rewritten, hypotheses)
}

// ---------------------------------------------------------------------------
// The public boundary: exact legacy transformation order.
//   1. id equality (the raw structural check, now free)
//   2. hypothesis-equality rewriting of both sides
//   3. canonical simplification of both sides
//   4. refold-to-fixpoint and congruence core on the refolded forms
//   5. congruence core on the joined (unrefolded) forms
//   6. bail unless NatDiv occurs (deep normalization is reserved for
//      positions that can need it)
//   7. deep natural normalization and a final congruence core
// ---------------------------------------------------------------------------

fn terms_congruent_under_body(
    arena: &mut Arena,
    a: TermId,
    b: TermId,
    hypotheses: &[ANatCmp],
) -> bool {
    if a == b {
        return true;
    }
    let a_joined = rewrite_with_equalities(arena, a, hypotheses);
    let b_joined = rewrite_with_equalities(arena, b, hypotheses);
    let a_simplified = simplify_arena(arena, a_joined);
    let b_simplified = simplify_arena(arena, b_joined);
    let a_refolded = refold_step_applications_fixpoint(arena, a_simplified);
    let b_refolded = refold_step_applications_fixpoint(arena, b_simplified);
    if terms_congruent_core(arena, a_refolded, b_refolded, hypotheses) {
        return true;
    }
    if terms_congruent_core(arena, a_joined, b_joined, hypotheses) {
        return true;
    }
    if !contains_natdiv(arena, a_joined) && !contains_natdiv(arena, b_joined) {
        return false;
    }
    let a_normalized = normalize_nats_under_arena(arena, a_joined, hypotheses);
    let b_normalized = normalize_nats_under_arena(arena, b_joined, hypotheses);
    terms_congruent_core(arena, a_normalized, b_normalized, hypotheses)
}

/// The full boundary: refresh the fuel budget, reset the hypothesis-scoped
/// caches, run the body - exact legacy discipline.
pub fn terms_congruent_under_arena(
    arena: &mut Arena,
    a: TermId,
    b: TermId,
    hypotheses: &[ANatCmp],
) -> bool {
    let budget = std::env::var("AMBER_CONG_FUEL")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .unwrap_or(2_000_000);
    CONG_FUEL.with(|fuel| fuel.set(budget));
    congruence_reset_hypothesis_caches(arena);
    terms_congruent_under_body(arena, a, b, hypotheses)
}

/// Congruence without hypotheses.
pub fn terms_congruent_arena(arena: &mut Arena, a: TermId, b: TermId) -> bool {
    terms_congruent_under_arena(arena, a, b, &[])
}

/// Congruence under a fixed hypothesis basis without resetting the shared
/// caches - exact legacy discipline: fuel refreshes per obligation, the
/// derived-verdict cache stays warm across the comparisons of one basis.
pub fn terms_congruent_within_fixed_hypotheses_arena(
    arena: &mut Arena,
    a: TermId,
    b: TermId,
    hypotheses: &[ANatCmp],
) -> bool {
    let budget = std::env::var("AMBER_CONG_FUEL")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .unwrap_or(2_000_000);
    CONG_FUEL.with(|fuel| fuel.set(budget));
    terms_congruent_under_body(arena, a, b, hypotheses)
}

/// Global-arena congruence entry points: the producer-migration surface
/// for arena-native callers.  One scoped borrow per query - callers never
/// hold the arena across the search.
pub fn terms_congruent_under_global(a: TermId, b: TermId, hypotheses: &[ANatCmp]) -> bool {
    crate::arena::with_global(|arena| terms_congruent_under_arena(arena, a, b, hypotheses))
}

pub fn terms_congruent_global(a: TermId, b: TermId) -> bool {
    terms_congruent_under_global(a, b, &[])
}

pub fn terms_congruent_within_fixed_hypotheses_global(
    a: TermId,
    b: TermId,
    hypotheses: &[ANatCmp],
) -> bool {
    crate::arena::with_global(|arena| {
        terms_congruent_within_fixed_hypotheses_arena(arena, a, b, hypotheses)
    })
}

/// Global-arena convenience wrappers for the rewrite utilities - one
/// scoped borrow per call, the producer-migration surface.
pub fn rewrite_empty_folds_global(id: TermId, hypotheses: &[ANatCmp]) -> TermId {
    crate::arena::with_global(|arena| rewrite_empty_folds(arena, id, hypotheses))
}

pub fn rewrite_with_equalities_global(id: TermId, hypotheses: &[ANatCmp]) -> TermId {
    crate::arena::with_global(|arena| rewrite_with_equalities(arena, id, hypotheses))
}

pub fn collapse_trunc_zext_global(id: TermId) -> TermId {
    crate::arena::with_global(|arena| collapse_trunc_zext(arena, id))
}

pub fn refold_step_applications_fixpoint_global(id: TermId) -> TermId {
    crate::arena::with_global(|arena| refold_step_applications_fixpoint(arena, id))
}

// ---------------------------------------------------------------------------
// Differential tests: congruence verdicts must agree exactly between the
// legacy engine and the arena engine - positive and negative both.  The
// engines are deterministic given the same fuel budget, so verdict
// equality (not just positive-agreement) is the right oracle.
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::Arena;
    use crate::logic::{NatCmp, Sort, Term};
    use std::rc::Rc;

    // The legacy oracle completed its validation and was excised with
    // the producer migration; these tests now pin the validated verdicts
    // directly as regression expectations on the arena engine.
    fn arena_verdict(a: &Term, b: &Term, hypotheses: &[NatCmp]) -> bool {
        let mut arena = Arena::new();
        let ia = arena.import(a);
        let ib = arena.import(b);
        let hyps: Vec<ANatCmp> = hypotheses
            .iter()
            .map(|h| ANatCmp::import(&mut arena, h))
            .collect();
        terms_congruent_under_arena(&mut arena, ia, ib, &hyps)
    }

    fn expect(a: &Term, b: &Term, hypotheses: &[NatCmp], want: bool) {
        let got = arena_verdict(a, b, hypotheses);
        assert_eq!(
            got, want,
            "arena congruence verdict unexpected
  a = {a:?}
  b = {b:?}
  hypotheses = {hypotheses:?}"
        );
    }

    fn var(name: &'static str, sort: Sort) -> Term {
        Term::var(name, sort)
    }

    #[test]
    fn identical_and_commutative_shapes_agree() {
        let a = Rc::new(var("x", Sort::Bv64));
        let b = Rc::new(var("y", Sort::Bv64));
        let t1 = Term::BvAdd(a.clone(), b.clone());
        // identical: trivially congruent in both
        expect(&t1, &t1, &[], true);
        // commuted operands: canonical simplification aligns them
        let t2 = Term::BvAdd(b.clone(), a.clone());
        expect(&t1, &t2, &[], true);
        // constructor mismatch: not congruent
        let t3 = Term::BvSub(a.clone(), b.clone());
        expect(&t1, &t3, &[], false);
    }

    #[test]
    fn nat_positions_decide_linearly() {
        // (x+1)+1 vs x+2: linear arithmetic joins them
        let x = Rc::new(var("x", Sort::Nat));
        let lhs = Term::NatAdd(
            Rc::new(Term::NatAdd(x.clone(), Rc::new(Term::NatLit(1)))),
            Rc::new(Term::NatLit(1)),
        );
        let rhs = Term::NatAdd(x.clone(), Rc::new(Term::NatLit(2)));
        expect(&lhs, &rhs, &[], true);
        // different offsets do not join
        let rhs2 = Term::NatAdd(x.clone(), Rc::new(Term::NatLit(3)));
        expect(&lhs, &rhs2, &[], false);
    }

    #[test]
    fn hypothesis_equality_joins_exit_arithmetic() {
        // the exit-equality join: n = i+1 lets the comparison rewrite
        // one side into the other's basis
        let n = || var("n", Sort::Nat);
        let i = || var("i", Sort::Nat);
        let hyp = [NatCmp::Eq(
            n(),
            Term::NatAdd(Rc::new(i()), Rc::new(Term::NatLit(1))),
        )];
        // under the hypothesis, n-1 is i
        let lhs = Term::NatSub(Rc::new(n()), Rc::new(Term::NatLit(1)));
        expect(&lhs, &i(), &hyp, true);
        // without the hypothesis they do not join
        expect(&lhs, &i(), &[], false);
    }

    #[test]
    fn empty_fold_elimination_agrees() {
        // a fold with provably empty range is its initial value
        let fold = Term::Fold {
            recurrence: "emptyrec",
            memory: "mem0",
            low: Rc::new(var("k", Sort::Nat)),
            high: Rc::new(var("k", Sort::Nat)),
            init: Rc::new(Term::BvLit(Sort::Bv32, 7)),
            step_var: "i",
            acc_var: "acc",
            step: Rc::new(Term::BvLit(Sort::Bv32, 0)),
        };
        let init = Term::BvLit(Sort::Bv32, 7);
        expect(&fold, &init, &[], true);
        // a different literal does not match
        let wrong = Term::BvLit(Sort::Bv32, 8);
        expect(&fold, &wrong, &[], false);
    }

    #[test]
    fn fold_unfolding_nonempty_discipline_agrees() {
        // the constant-zero fold against zero: nonempty hypothesis needed
        let m = || var("m", Sort::Nat);
        let fold = Term::Fold {
            recurrence: "const0",
            memory: "src0",
            low: Rc::new(Term::NatLit(0)),
            high: Rc::new(m()),
            init: Rc::new(Term::BvLit(Sort::Bv32, 1)),
            step_var: "i",
            acc_var: "acc",
            step: Rc::new(Term::BvLit(Sort::Bv32, 0)),
        };
        let zero = Term::BvLit(Sort::Bv32, 0);
        // no hypotheses: undecided, no unfolding - negative
        expect(&zero, &fold, &[], false);
        // empty range: initial value 1, still not zero
        let empty = [NatCmp::Eq(m(), Term::NatLit(0))];
        expect(&zero, &fold, &empty, false);
        // proven nonempty: unfolds into the constant zero step
        let nonempty = [NatCmp::Lt(Term::NatLit(0), m())];
        expect(&zero, &fold, &nonempty, true);
    }

    fn crc_corpus(rounds: u32) -> (Term, Term, Term, impl Fn(Term, Term) -> Term) {
        // the crc round machinery from the legacy regression test
        let zero = || Term::BvLit(Sort::Bv32, 0);
        let one = || Term::BvLit(Sort::Bv32, 1);
        let poly = || Term::BvLit(Sort::Bv32, 3988292384);
        let round = move |x: Term| {
            Term::BvXor(
                Rc::new(Term::BvShr(Rc::new(x.clone()), 1)),
                Rc::new(Term::BvAnd(
                    Rc::new(Term::BvSub(
                        Rc::new(zero()),
                        Rc::new(Term::BvAnd(Rc::new(x), Rc::new(one()))),
                    )),
                    Rc::new(poly()),
                )),
            )
        };
        let byte_at = |idx: Term| {
            Term::Zext(
                Sort::Bv32,
                Rc::new(Term::Load8(
                    "mem0",
                    Rc::new(Term::NatAdd(
                        Rc::new(Term::var("src", Sort::Nat)),
                        Rc::new(idx),
                    )),
                )),
            )
        };
        let j = var("j", Sort::Nat);
        let mut step_body = Term::BvXor(Rc::new(Term::Var("acc", Sort::Bv32)), Rc::new(byte_at(j)));
        for _ in 0..rounds {
            step_body = round(step_body);
        }
        let step_rc = Rc::new(step_body);
        let fold = move |low: Term, high: Term| Term::Fold {
            recurrence: "dcrc_fin32",
            memory: "mem0",
            low: Rc::new(low),
            high: Rc::new(high),
            init: Rc::new(Term::BvLit(Sort::Bv32, 4294967295)),
            step_var: "j",
            acc_var: "acc",
            step: step_rc.clone(),
        };
        let apply_step = move |acc: Term, idx: Term| {
            let zero = || Term::BvLit(Sort::Bv32, 0);
            let one = || Term::BvLit(Sort::Bv32, 1);
            let poly = || Term::BvLit(Sort::Bv32, 3988292384);
            let round = move |x: Term| {
                Term::BvXor(
                    Rc::new(Term::BvShr(Rc::new(x.clone()), 1)),
                    Rc::new(Term::BvAnd(
                        Rc::new(Term::BvSub(
                            Rc::new(zero()),
                            Rc::new(Term::BvAnd(Rc::new(x), Rc::new(one()))),
                        )),
                        Rc::new(poly()),
                    )),
                )
            };
            let byte_at = |idx: Term| {
                Term::Zext(
                    Sort::Bv32,
                    Rc::new(Term::Load8(
                        "mem0",
                        Rc::new(Term::NatAdd(
                            Rc::new(Term::var("src", Sort::Nat)),
                            Rc::new(idx),
                        )),
                    )),
                )
            };
            let mut v = Term::BvXor(Rc::new(acc), Rc::new(byte_at(idx)));
            for _ in 0..rounds {
                v = round(v);
            }
            v
        };
        (
            fold(Term::NatLit(0), var("c", Sort::Nat)),
            fold(Term::NatLit(0), var("c", Sort::Nat)),
            Term::BvLit(Sort::Bv32, 0),
            apply_step,
        )
    }

    #[test]
    fn refold_congruence_agrees_on_crc_shape() {
        // fold(0..c) congruent with itself - the reference alignment
        let (f1, f2, _, _) = crc_corpus(4);
        expect(&f1, &f2, &[], true);

        // the extended fold against the one-step-applied machine shape:
        // apply one step at index c around fold(0..c), congruent with
        // fold(0..c+1) under c or without - refold collapses the machine
        // side back.  This is the load-bearing certgen shape.
        let (base, _, _, apply_step) = crc_corpus(4);
        let c = var("c", Sort::Nat);
        let machine = apply_step(base, c.clone());
        let extended = {
            let (f, _, _, _) = crc_corpus(4);
            if let Term::Fold {
                recurrence,
                memory,
                low,
                init,
                step_var,
                acc_var,
                step,
                ..
            } = f
            {
                Term::Fold {
                    recurrence,
                    memory,
                    low,
                    high: Rc::new(Term::NatAdd(Rc::new(c.clone()), Rc::new(Term::NatLit(1)))),
                    init,
                    step_var,
                    acc_var,
                    step,
                }
            } else {
                unreachable!()
            }
        };
        // the refold join must fire - positive verdict pinned
        expect(&machine, &extended, &[], true);
    }

    #[test]
    fn trunc_wrapped_fold_congruence_agrees() {
        // lane arithmetic: trunc8 of a width-32 fold against trunc8 of
        // the same fold - identical, trivially congruent; against trunc8
        // of the unfolded shape under nonempty - the unfolding path
        let m = || var("m", Sort::Nat);
        let fold = Term::Fold {
            recurrence: "sumlane",
            memory: "mem0",
            low: Rc::new(Term::NatLit(0)),
            high: Rc::new(m()),
            init: Rc::new(Term::BvLit(Sort::Bv32, 0)),
            step_var: "i",
            acc_var: "acc",
            step: Rc::new(Term::BvAdd(
                Rc::new(Term::Var("acc", Sort::Bv32)),
                Rc::new(Term::Zext(
                    Sort::Bv32,
                    Rc::new(Term::Load8("mem0", Rc::new(Term::Var("i", Sort::Nat)))),
                )),
            )),
        };
        let t1 = Term::Trunc(Sort::Bv8, Rc::new(fold));
        expect(&t1, &t1.clone(), &[], true);
        // negative control: trunc8 of a structurally different fold
        let fold2 = Term::Fold {
            recurrence: "sumlane",
            memory: "mem0",
            low: Rc::new(Term::NatLit(0)),
            high: Rc::new(m()),
            init: Rc::new(Term::BvLit(Sort::Bv32, 1)),
            step_var: "i",
            acc_var: "acc",
            step: Rc::new(Term::BvAdd(
                Rc::new(Term::Var("acc", Sort::Bv32)),
                Rc::new(Term::Zext(
                    Sort::Bv32,
                    Rc::new(Term::Load8("mem0", Rc::new(Term::Var("i", Sort::Nat)))),
                )),
            )),
        };
        let t2 = Term::Trunc(Sort::Bv8, Rc::new(fold2));
        expect(&t1, &t2, &[], false);
    }

    #[test]
    fn fixed_hypothesis_caches_agree() {
        // repeated comparisons under one basis: the exit-goal byte
        // comparison discipline - verdicts must agree across the sequence
        let n = || var("n", Sort::Nat);
        let i = || var("i", Sort::Nat);
        let hyp = [NatCmp::Eq(
            n(),
            Term::NatAdd(Rc::new(i()), Rc::new(Term::NatLit(1))),
        )];
        let a1 = Term::NatSub(Rc::new(n()), Rc::new(Term::NatLit(1)));
        let a2 = Term::NatAdd(Rc::new(n()), Rc::new(Term::NatLit(2)));
        let b2 = Term::NatAdd(Rc::new(i()), Rc::new(Term::NatLit(3)));
        // arena fixed-hypothesis sequence: the joins must stay positive
        // across a shared cache basis
        let mut arena = Arena::new();
        let hyps: Vec<ANatCmp> = hyp.iter().map(|h| ANatCmp::import(&mut arena, h)).collect();
        congruence_reset_hypothesis_caches(&arena);
        let ia1 = arena.import(&a1);
        let ii = arena.import(&i());
        let ia2 = arena.import(&a2);
        let ib2 = arena.import(&b2);
        let r1 = terms_congruent_within_fixed_hypotheses_arena(&mut arena, ia1, ii, &hyps);
        let r2 = terms_congruent_within_fixed_hypotheses_arena(&mut arena, ia2, ib2, &hyps);
        assert!(r1, "first join must be positive");
        assert!(r2, "cached-basis join must be positive");
    }

    #[test]
    fn collapse_trunc_zext_matches() {
        // the width-32 chain under zext64/trunc32 - the machine register
        // file shape the collapse exists for
        let x = Rc::new(var("x", Sort::Bv32));
        let chain = Term::BvAdd(x.clone(), Rc::new(Term::BvLit(Sort::Bv32, 7)));
        let zexted = Term::Zext(Sort::Bv64, Rc::new(chain.clone()));
        let input = Term::Trunc(Sort::Bv32, Rc::new(zexted));
        // The collapse strips the zext out of the trunc wrapper; a
        // same-width trunc left behind is the identity but stripping it
        // is the caller's job, exactly the documented contract at the
        // upper32 boundary - pin the shape precisely.
        let mut arena = Arena::new();
        let id = arena.import(&input);
        let out = collapse_trunc_zext(&mut arena, id);
        assert_eq!(
            arena.export(out),
            Term::Trunc(Sort::Bv32, Rc::new(chain)),
            "collapse strips the zext, leaving the width-32 value truncated"
        );
        // nested: trunc inside select arms and shifts
        let nested = Term::BvSelect(
            Rc::new(Term::BvLit(Sort::Bv64, 1)),
            Rc::new(Term::Trunc(
                Sort::Bv32,
                Rc::new(Term::Zext(Sort::Bv64, x.clone())),
            )),
            Rc::new(Term::BvShr(
                Rc::new(Term::Trunc(
                    Sort::Bv32,
                    Rc::new(Term::Zext(Sort::Bv64, x.clone())),
                )),
                3,
            )),
        );
        let mut arena2 = Arena::new();
        let id2 = arena2.import(&nested);
        let out2 = collapse_trunc_zext(&mut arena2, id2);
        // both wrapped positions shed their zext; the same-width truncs
        // remain, exactly the contract the single-position case pins
        let expected2 = Term::BvSelect(
            Rc::new(Term::BvLit(Sort::Bv64, 1)),
            Rc::new(Term::Trunc(Sort::Bv32, x.clone())),
            Rc::new(Term::BvShr(
                Rc::new(Term::Trunc(Sort::Bv32, x.clone())),
                3,
            )),
        );
        assert_eq!(arena2.export(out2), expected2, "nested collapse shape");
    }

    #[test]
    fn rewrite_with_equalities_matches() {
        // direct differential on the rewrite: structural output equality
        let n = || var("n", Sort::Nat);
        let i = || var("i", Sort::Nat);
        let hyp = [NatCmp::Eq(
            n(),
            Term::NatAdd(Rc::new(i()), Rc::new(Term::NatLit(1))),
        )];
        let target = Term::NatAdd(Rc::new(n()), Rc::new(Term::Load8("mem0", Rc::new(n()))));
        let mut arena = Arena::new();
        let hyps: Vec<ANatCmp> = hyp.iter().map(|h| ANatCmp::import(&mut arena, h)).collect();
        let id = arena.import(&target);
        let out = rewrite_with_equalities(&mut arena, id, &hyps);
        let exported = arena.export(out);
        // n rewrites to i+1 under the hypothesis, at both positions; the
        // linear-form rebuild orders the literal first, exactly as the
        // differentially validated oracle always produced
        let iplus = Term::NatAdd(Rc::new(Term::NatLit(1)), Rc::new(i()));
        let expected = Term::NatAdd(
            Rc::new(iplus.clone()),
            Rc::new(Term::Load8("mem0", Rc::new(iplus))),
        );
        assert_eq!(exported, expected, "rewrite output shape");
    }
}
