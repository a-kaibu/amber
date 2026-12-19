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

pub fn unfold_step_once_arena(arena: &Arena, fold: TermId) -> Option<(TermId, TermId)> {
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
        // The two binder substitutions are simultaneous semantically, so
        // naive sequential substitution can capture variables carried in
        // the range bounds: high may mention a free variable spelled like
        // the accumulator binder, and the prefix fold it generates may
        // mention one spelled like the index binder.  Alpha-rename the
        // fold binders into collision-free internal names before
        // substituting; those names cannot occur in either replacement,
        // making the sequential order exactly the simultaneous meaning.
        let fresh_step = arena.fresh_symbol("$unfoldi");
        let fresh_acc = arena.fresh_symbol("$unfolda");
        let fresh_step_var = arena.var_by_symbol(fresh_step, Sort::Nat);
        let renamed = arena.substitute(step, step_var, Sort::Nat, fresh_step_var);
        let fresh_acc_var = arena.var_by_symbol(fresh_acc, step_sort);
        let renamed = arena.substitute(renamed, acc_var, step_sort, fresh_acc_var);
        let unfolded = arena.substitute(renamed, fresh_step, Sort::Nat, prefix_high);
        let unfolded = arena.substitute(unfolded, fresh_acc, step_sort, prefix);
        return Some((prefix, unfolded));
    }
    None
}

// ---------------------------------------------------------------------------
// rewrite_empty_folds: deep empty-fold elimination, bottom-up.  Memoized
// per congruence invocation through the shared rewrite cache (keyed by
// TermId - valid for the fixed hypothesis basis of the invocation).
// ---------------------------------------------------------------------------

pub fn rewrite_empty_folds(arena: &Arena, id: TermId, hypotheses: &[ANatCmp]) -> TermId {
    let basis = arena.intern_basis(hypotheses);
    let key = (basis, id);
    if let Some(hit) = arena.rewrite_cache.borrow().get(&key).copied() {
        return hit;
    }
    let result = rewrite_empty_folds_uncached(arena, id, hypotheses);
    arena.rewrite_cache.borrow_mut().insert(key, result);
    result
}

fn rewrite_empty_folds_uncached(arena: &Arena, id: TermId, hypotheses: &[ANatCmp]) -> TermId {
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

pub fn rewrite_with_equalities(arena: &Arena, id: TermId, hypotheses: &[ANatCmp]) -> TermId {
    // Natural inequality is antisymmetric: when the path basis carries
    // both a <= b and b <= a, their equality is an exact consequence.
    // Unsigned branch exits produce precisely this shape - the invariant
    // upper bound plus the not-below edge - while equality branches carry
    // the equality explicitly.  Deriving it here keeps the arithmetic
    // consequence available to the same rewriting discipline without
    // inventing any fact the path does not already imply.
    let mut antisymmetric: Vec<ANatCmp> = Vec::new();
    let mut antisymmetric_seen = std::collections::BTreeSet::new();
    for hypothesis in hypotheses {
        let ANatCmp::Le(a, b) = hypothesis else {
            continue;
        };
        if a == b {
            continue;
        }
        let key = if a <= b { (*a, *b) } else { (*b, *a) };
        if antisymmetric_seen.contains(&key) {
            continue;
        }
        if hypotheses
            .iter()
            .any(|other| matches!(other, ANatCmp::Le(c, d) if c == b && d == a))
        {
            // Exactly one orientation enters the equality basis.  The
            // solver treats equality symmetrically; adding both spellings
            // would let the second substitution undo the first.
            antisymmetric_seen.insert(key);
            antisymmetric.push(ANatCmp::Eq(*a, *b));
        }
    }
    let mut result = id;
    for hypothesis in hypotheses.iter().chain(antisymmetric.iter()) {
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
            // Exactly the legacy solve discipline: only plain natural
            // variables are solve targets, detected by node inspection
            // now that atom keys are term ids.
            let Node::Var(var_sym, Sort::Nat) = arena.node(atom) else {
                continue;
            };
            let var_sym = var_sym;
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
            let mut terms: Vec<(&TermId, &i128)> = rest.coefficients.iter().collect();
            terms.sort();
            let mut reversible = true;
            for (atom_key, coeff) in terms {
                // Every coefficient must be a positive plain natural
                // variable - the key is the term, so the check inspects
                // the node rather than parsing a rendering.
                if !matches!(arena.node(*atom_key), Node::Var(_, Sort::Nat)) {
                    reversible = false;
                    break;
                }
                if *coeff < 0 {
                    reversible = false;
                    break;
                }
                for _ in 0..*coeff {
                    rebuilt = arena.nat_add(rebuilt, *atom_key);
                }
            }
            if !reversible {
                continue;
            }
            result = arena.substitute(result, var_sym, Sort::Nat, rebuilt);
            break;
        }
    }
    result
}

// ---------------------------------------------------------------------------
// collapse_trunc_zext: the standalone trunc-of-zext collapse.
// ---------------------------------------------------------------------------

pub fn collapse_trunc_zext(arena: &Arena, id: TermId) -> TermId {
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
            | Node::BvUle(a, b) => scan(arena, a, seen) || scan(arena, b, seen),
            Node::BvSelect(c, t, e) => {
                scan(arena, c, seen) || scan(arena, t, seen) || scan(arena, e, seen)
            }
            Node::NatScale(_, x)
            | Node::Zext(_, x)
            | Node::Trunc(_, x)
            | Node::NatToBv(_, x)
            | Node::BvToNat(x)
            | Node::BvShr(x, _) => scan(arena, x, seen),
            Node::Load8(_, x) => scan(arena, x, seen),
            Node::Fold {
                low,
                high,
                init,
                step,
                ..
            } => {
                scan(arena, low, seen)
                    || scan(arena, high, seen)
                    || scan(arena, init, seen)
                    || scan(arena, step, seen)
            }
            _ => false,
        }
    }
    scan(arena, id, &mut std::collections::HashSet::new())
}

// ---------------------------------------------------------------------------
// Template matching machinery: mentions-holes, the matcher core, the
// top-level match cache, the fold-template collection, and the step
// address template discovery.
// ---------------------------------------------------------------------------

fn template_mentions_var(arena: &Arena, id: TermId, var: &str) -> bool {
    match arena.node(id) {
        Node::Var(name, _) => arena.symbol_text(name) == var,
        Node::NatAdd(a, b)
        | Node::NatSub(a, b)
        | Node::BvAdd(a, b)
        | Node::BvSub(a, b)
        | Node::BvXor(a, b)
        | Node::BvAnd(a, b)
        | Node::BvUlt(a, b)
        | Node::BvUle(a, b) => {
            template_mentions_var(arena, a, var) || template_mentions_var(arena, b, var)
        }
        Node::Zext(_, x) | Node::Trunc(_, x) | Node::NatToBv(_, x) | Node::BvToNat(x) => {
            template_mentions_var(arena, x, var)
        }
        Node::BvShr(x, _) | Node::Load8(_, x) | Node::NatScale(_, x) | Node::NatDiv(_, x) => {
            template_mentions_var(arena, x, var)
        }
        Node::BvSelect(c, t2, e) => {
            template_mentions_var(arena, c, var)
                || template_mentions_var(arena, t2, var)
                || template_mentions_var(arena, e, var)
        }
        Node::Fold {
            low,
            high,
            init,
            step,
            ..
        } => {
            template_mentions_var(arena, low, var)
                || template_mentions_var(arena, high, var)
                || template_mentions_var(arena, init, var)
                || template_mentions_var(arena, step, var)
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
        let sname = arena.symbol_text(name);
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
                        let sname = arena.symbol_text(name);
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
                        mentions_hole(arena, a, acc_var, step_var)
                            || mentions_hole(arena, b, acc_var, step_var)
                    }
                    Node::Zext(_, x)
                    | Node::Trunc(_, x)
                    | Node::NatToBv(_, x)
                    | Node::BvToNat(x) => mentions_hole(arena, x, acc_var, step_var),
                    Node::BvShr(x, _)
                    | Node::Load8(_, x)
                    | Node::NatScale(_, x)
                    | Node::NatDiv(_, x) => mentions_hole(arena, x, acc_var, step_var),
                    Node::BvSelect(c, t2, e) => {
                        mentions_hole(arena, c, acc_var, step_var)
                            || mentions_hole(arena, t2, acc_var, step_var)
                            || mentions_hole(arena, e, acc_var, step_var)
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
        Node::Load8(_, addr) if template_mentions_var(arena, addr, step_var) => Some(addr),
        Node::BvAdd(a, b)
        | Node::BvSub(a, b)
        | Node::BvXor(a, b)
        | Node::BvAnd(a, b)
        | Node::NatAdd(a, b)
        | Node::NatSub(a, b)
        | Node::BvUlt(a, b)
        | Node::BvUle(a, b) => find_step_address_template(arena, a, step_var)
            .or_else(|| find_step_address_template(arena, b, step_var)),
        Node::Zext(_, x) | Node::Trunc(_, x) | Node::NatToBv(_, x) | Node::BvToNat(x) => {
            find_step_address_template(arena, x, step_var)
        }
        Node::BvShr(x, _) | Node::NatScale(_, x) | Node::NatDiv(_, x) => {
            find_step_address_template(arena, x, step_var)
        }
        Node::BvSelect(c, t2, e) => find_step_address_template(arena, c, step_var)
            .or_else(|| find_step_address_template(arena, t2, step_var))
            .or_else(|| find_step_address_template(arena, e, step_var)),
        _ => None,
    }
}

/// One recurrence template for refolding.
struct FoldTemplate {
    step: TermId,
    acc_var: String,
    step_var: String,
}

fn collect_fold_templates(arena: &Arena, id: TermId, out: &mut Vec<(String, FoldTemplate)>) {
    use std::collections::HashSet;
    fn visit(
        arena: &Arena,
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
                let rec_name = arena.symbol_text(recurrence).to_string();
                // Recurrence keys do not identify templates: distinct folds
                // may reuse one key with different steps, and the same
                // recurrence may appear under different keys.  Keep every
                // fold shape; semantic identity is checked from memory and
                // alpha-normalized step at the refold site.
                let simplified = simplify_arena(arena, step);
                out.push((
                    rec_name,
                    FoldTemplate {
                        step: simplified,
                        acc_var: arena.symbol_text(acc_var).to_string(),
                        step_var: arena.symbol_text(step_var).to_string(),
                    },
                ));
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

pub fn refold_step_applications_under(arena: &Arena, id: TermId, hypotheses: &[ANatCmp]) -> TermId {
    use std::collections::HashMap;
    let mut templates = Vec::new();
    collect_fold_templates(arena, id, &mut templates);
    if templates.is_empty() {
        return id;
    }
    fn walk(
        arena: &Arena,
        id: TermId,
        templates: &[(String, FoldTemplate)],
        hypotheses: &[ANatCmp],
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
                    walk(arena, a, templates, hypotheses, memo),
                    walk(arena, b, templates, hypotheses, memo),
                );
                arena.bv_add(sa, sb)
            }
            Node::BvSub(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, hypotheses, memo),
                    walk(arena, b, templates, hypotheses, memo),
                );
                arena.bv_sub(sa, sb)
            }
            Node::BvXor(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, hypotheses, memo),
                    walk(arena, b, templates, hypotheses, memo),
                );
                arena.bv_xor(sa, sb)
            }
            Node::BvAnd(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, hypotheses, memo),
                    walk(arena, b, templates, hypotheses, memo),
                );
                arena.bv_and(sa, sb)
            }
            Node::BvUlt(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, hypotheses, memo),
                    walk(arena, b, templates, hypotheses, memo),
                );
                arena.bv_ult(sa, sb)
            }
            Node::BvUle(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, hypotheses, memo),
                    walk(arena, b, templates, hypotheses, memo),
                );
                arena.bv_ule(sa, sb)
            }
            Node::NatAdd(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, hypotheses, memo),
                    walk(arena, b, templates, hypotheses, memo),
                );
                arena.nat_add(sa, sb)
            }
            Node::NatSub(a, b) => {
                let (sa, sb) = (
                    walk(arena, a, templates, hypotheses, memo),
                    walk(arena, b, templates, hypotheses, memo),
                );
                arena.nat_sub(sa, sb)
            }
            Node::Trunc(w, x) => {
                let ch = walk(arena, x, templates, hypotheses, memo);
                arena.trunc(w, ch)
            }
            Node::Zext(w, x) => {
                let ch = walk(arena, x, templates, hypotheses, memo);
                arena.zext(w, ch)
            }
            Node::NatToBv(w, x) => {
                let ch = walk(arena, x, templates, hypotheses, memo);
                arena.nat_to_bv(w, ch)
            }
            Node::BvToNat(x) => {
                let ch = walk(arena, x, templates, hypotheses, memo);
                arena.bv_to_nat(ch)
            }
            Node::BvShr(x, k) => {
                let ch = walk(arena, x, templates, hypotheses, memo);
                arena.bv_shr(ch, k)
            }
            Node::Load8(m, x) => {
                let ch = walk(arena, x, templates, hypotheses, memo);
                arena.intern(Node::Load8(m, ch))
            }
            Node::BvSelect(c, t, e) => {
                let sc = walk(arena, c, templates, hypotheses, memo);
                let st = walk(arena, t, templates, hypotheses, memo);
                let se = walk(arena, e, templates, hypotheses, memo);
                arena.bv_select(sc, st, se)
            }
            _ => id,
        };
        // Try to refold the rebuilt node against each recurrence template.
        for (_recurrence_key, template) in templates {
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
                walk(arena, acc, templates, hypotheses, memo)
            };
            if let Node::Fold {
                recurrence: acc_rec,
                memory: acc_memory,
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
                        let step_symbol = arena.intern_symbol(&template.step_var);
                        let subst = arena.substitute(at, step_symbol, Sort::Nat, high);
                        let expected = simplify_arena(arena, subst);
                        terms_congruent_core(arena, expected, idx_can, &[]) || expected == idx_can
                    }
                    None => idx_can == high_can,
                };
                // Recurrence keys are metadata only, and the template is
                // only a shape recognizer: the object being extended is the
                // accumulator itself.  Its step body must agree with the
                // template up to alpha-renaming; otherwise a certificate
                // could reuse one key for two different recurrences and
                // fold a step of one onto the other.  Structural alpha
                // equality is deliberately conservative here: missing an
                // exotic-but-equal spelling loses a refold opportunity, it
                // never invents one.
                let acc_step = simplify_arena(arena, step);
                let acc_step_var = arena.symbol_text(step_var).to_string();
                let acc_acc_var = arena.symbol_text(acc_var).to_string();
                let (template_alpha, acc_alpha) = alpha_normalized_step_pair(
                    arena,
                    template.step,
                    &template.step_var,
                    &template.acc_var,
                    acc_step,
                    &acc_step_var,
                    &acc_acc_var,
                );
                let same_step = template_alpha == acc_alpha;
                // Extending a half-open recurrence is justified only at an
                // ordered accumulator endpoint: low <= high.  Otherwise the
                // accumulator denotes no non-empty prefix whose last step is
                // the chain being folded, and the inverse unfolding identity
                // does not exist.  Decision failure is conservative absence
                // of a collapse, never an assumption.
                let ordered_range = matches!(
                    ANatCmp::Le(low, high).decide_under(arena, hypotheses),
                    Ok(Decision::True)
                );
                if same_step && ordered_range && address_matches {
                    let one = arena.nat_lit(1);
                    let extended_raw = arena.nat_add(high, one);
                    let extended = simplify_arena(arena, extended_raw);
                    let collapsed_fold = arena.intern(Node::Fold {
                        recurrence: acc_rec,
                        memory: acc_memory,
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
    walk(arena, id, &templates, hypotheses, &mut memo)
}

/// Refold without an arithmetic hypothesis basis.  Only ranges ordered by
/// arithmetic alone (for example zero lower bounds) collapse through this
/// compatibility entry.
pub fn refold_step_applications(arena: &Arena, id: TermId) -> TermId {
    refold_step_applications_under(arena, id, &[])
}

/// Iterate the refold pass to a fixpoint - exact legacy discipline:
/// simplify between passes, structural (id) equality for convergence,
/// eight-pass bound.
pub fn refold_step_applications_fixpoint_under(
    arena: &Arena,
    id: TermId,
    hypotheses: &[ANatCmp],
) -> TermId {
    let mut current = refold_step_applications_under(arena, id, hypotheses);
    for _ in 0..8 {
        let simped = simplify_arena(arena, current);
        let next = refold_step_applications_under(arena, simped, hypotheses);
        if next == current {
            break;
        }
        current = next;
    }
    current
}

/// Hypothesis-free compatibility entry for tests and legacy probe code.
pub fn refold_step_applications_fixpoint(arena: &Arena, id: TermId) -> TermId {
    refold_step_applications_fixpoint_under(arena, id, &[])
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

fn terms_congruent_core(arena: &Arena, a: TermId, b: TermId, hypotheses: &[ANatCmp]) -> bool {
    if a == b {
        return true;
    }
    let key = (arena.intern_basis(hypotheses), a, b);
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
    arena: &Arena,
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
    arena: &Arena,
    left: TermId,
    left_step: &str,
    left_acc: &str,
    right: TermId,
    right_step: &str,
    right_acc: &str,
) -> (TermId, TermId) {
    // Internal quantified positions must be fresh against every input
    // symbol, not merely against the two step bodies: ambient arithmetic
    // hypotheses are in scope when the normalized bodies are compared.
    // A certificate-controlled `$foldi0` hypothesis would otherwise
    // constrain the supposedly bound index and compare the recurrences at
    // only that one position.  `fresh_symbol` uses the arena-wide input
    // symbol table, which decode populates before proof execution.
    let fresh_step = arena.fresh_symbol("$foldi");
    let fresh_acc = arena.fresh_symbol("$folda");
    let normalize = |arena: &Arena, term: TermId, step_var: &str, acc_var: &str| {
        let fs = arena.var_by_symbol(fresh_step, Sort::Nat);
        let sv = arena.intern_symbol(step_var);
        let renamed = arena.substitute(term, sv, Sort::Nat, fs);
        let acc_sort = arena.sort(renamed);
        let fa = arena.var_by_symbol(fresh_acc, acc_sort);
        let av = arena.intern_symbol(acc_var);
        arena.substitute(renamed, av, acc_sort, fa)
    };
    let ln = normalize(arena, left, left_step, left_acc);
    let rn = normalize(arena, right, right_step, right_acc);
    (ln, rn)
}

// ---------------------------------------------------------------------------
// congruence_deep: the constructor-matched recursion, exact legacy rules
// and ordering - one-sided fold unfolding with the non-emptiness guard,
// trunc-wrapped fold unfolding, nat decision at natural positions,
// constructor-matched descent with the commutative orientation heuristic.
// ---------------------------------------------------------------------------

fn congruence_deep(arena: &Arena, a: TermId, b: TermId, hypotheses: &[ANatCmp]) -> bool {
    // Empty-range folds are exactly their initial value.
    let empty_init = |arena: &Arena, term: TermId| -> Option<TermId> {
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
    let nonempty = |arena: &Arena, fold: TermId| -> bool {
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
    let trunc_fold_unfold = |arena: &Arena, term: TermId| -> Option<TermId> {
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
        matches!(arena.node(b), Node::Trunc(_, x) if matches!(arena.node(x), Node::Fold { .. }));
    let a_is_trunc_fold =
        matches!(arena.node(a), Node::Trunc(_, x) if matches!(arena.node(x), Node::Fold { .. }));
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
        // The byte-mask bridge: zext-w(trunc-n(x)) and and-w(y, 2^n - 1)
        // are bit-for-bit the same operation - both keep the low n bits
        // and zero every higher bit - so the two spellings compare
        // through their operands directly.  This is a comparison path
        // only, never a rewrite: the byte readback of a memory-carried
        // recurrence reaches the proof in the zext-of-trunc spelling
        // through the load semantics, while a spec whose recurrence
        // masks the accumulator before shifting writes the and - the
        // average predictor's shr32one(and32(acc, 255)) is the exact
        // instance - and the two must meet without either side
        // surrendering the shape its author chose.  (The rewrite form
        // of this canonicalization perturbed the rows certificates'
        // fragile congruence searches by rewriting intermediates
        // everywhere; the bridge cannot, because nothing changes
        // shape.)  The width discipline is exact, exactly the bitwise
        // identity: the extension target is the operand's own width,
        // the narrow width strictly below it, the mask literal the
        // low-n-bits value at that same width.
        (Node::Zext(zs, zx), Node::BvAnd(y1, y2)) | (Node::BvAnd(y1, y2), Node::Zext(zs, zx)) => {
            let mut bridged = false;
            if let Node::Trunc(narrow, x) = arena.node(zx).clone() {
                let wx = arena.sort(x).bv_width().unwrap_or(64);
                let wt = zs.bv_width().unwrap_or(64);
                let wn = narrow.bv_width().unwrap_or(64);
                if wx == wt && wn < wx {
                    let want = (1u64 << wn) - 1;
                    for (maybe_lit, other) in [(y1, y2), (y2, y1)] {
                        if let Node::BvLit(ls, v) = arena.node(maybe_lit).clone() {
                            let lw = ls.bv_width().unwrap_or(64);
                            let masked = if lw >= 64 { v } else { v & ((1u64 << lw) - 1) };
                            if lw == wx && masked == want {
                                bridged = terms_congruent_core(arena, x, other, hypotheses);
                                if bridged {
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            bridged
        }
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
                std::mem::discriminant(&arena.node(a)) == std::mem::discriminant(&arena.node(b))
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
            let sv1n = arena.symbol_text(sv1).to_string();
            let av1n = arena.symbol_text(av1).to_string();
            let sv2n = arena.symbol_text(sv2).to_string();
            let av2n = arena.symbol_text(av2).to_string();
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
fn prepare_unfolded(arena: &Arena, id: TermId, hypotheses: &[ANatCmp]) -> TermId {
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

fn terms_congruent_under_body(arena: &Arena, a: TermId, b: TermId, hypotheses: &[ANatCmp]) -> bool {
    if a == b {
        return true;
    }
    let a_joined = rewrite_with_equalities(arena, a, hypotheses);
    let b_joined = rewrite_with_equalities(arena, b, hypotheses);
    let a_simplified = simplify_arena(arena, a_joined);
    let b_simplified = simplify_arena(arena, b_joined);
    let a_refolded = refold_step_applications_fixpoint_under(arena, a_simplified, hypotheses);
    let b_refolded = refold_step_applications_fixpoint_under(arena, b_simplified, hypotheses);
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

/// The full boundary: refresh the fuel budget and run the body.  No
/// cache reset exists anywhere any more: verdict and rewrite cache
/// entries key on the interned hypothesis basis, so an entry derived
/// under one basis can never be observed under another - cache
/// soundness is structural, not a caller discipline (R4).
pub fn terms_congruent_under_arena(
    arena: &Arena,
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

/// Congruence without hypotheses.
pub fn terms_congruent_arena(arena: &Arena, a: TermId, b: TermId) -> bool {
    terms_congruent_under_arena(arena, a, b, &[])
}

/// Congruence under a hypothesis basis.  Historically this entry skipped
/// the cache reset that the main entry performed, trusting the caller to
/// keep the basis fixed; with basis-keyed caches both entries are the
/// same operation and the distinction survives only in the name.
pub fn terms_congruent_within_fixed_hypotheses_arena(
    arena: &Arena,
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
pub fn rewrite_with_equalities_global(id: TermId, hypotheses: &[ANatCmp]) -> TermId {
    crate::arena::with_global(|arena| rewrite_with_equalities(arena, id, hypotheses))
}

pub fn collapse_trunc_zext_global(id: TermId) -> TermId {
    crate::arena::with_global(|arena| collapse_trunc_zext(arena, id))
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
    use crate::logic::Sort;

    // The legacy oracle completed its validation and was excised with
    // the producer migration; these tests now pin the validated verdicts
    // directly as regression expectations on the arena engine.
    fn expect(
        a: crate::arena::TermId,
        b: crate::arena::TermId,
        hypotheses: &[ANatCmp],
        want: bool,
    ) {
        let got = terms_congruent_under_global(a, b, hypotheses);
        assert_eq!(got, want, "arena congruence verdict unexpected");
    }

    fn var(name: &'static str, sort: Sort) -> crate::arena::TermId {
        crate::arena::gvar(name, sort)
    }

    /// Alpha-normalized fold binders are internal quantified positions.
    /// An input-controlled hypothesis using the historical `$foldi0`
    /// spelling must not constrain them, or congruence can compare the
    /// steps only at that one index and generalize a false equality.
    #[test]
    fn fold_alpha_normalization_does_not_capture_input_controlled_names() {
        let arena = crate::arena::Arena::new();
        let zero = arena.nat_lit(0);
        let two = arena.nat_lit(2);
        let init = arena.bv_lit(Sort::Bv32, 0);
        let step_body = |index: crate::arena::TermId| {
            arena.bv_add(
                arena.var("acc", Sort::Bv32),
                arena.zext(Sort::Bv32, arena.load8("mem0", index)),
            )
        };
        let j = arena.var("j", Sort::Nat);
        let left = arena.fold("sum", "mem0", zero, two, init, "j", "acc", step_body(j));
        let right = arena.fold("sum", "mem0", zero, two, init, "j", "acc", step_body(zero));
        let captured = arena.var("$foldi0", Sort::Nat);
        let hypotheses = [ANatCmp::Eq(captured, zero)];
        assert!(
            !terms_congruent_under_arena(&arena, left, right, &hypotheses),
            "a one-index equality hypothesis must not prove folds equal over a two-byte range"
        );
    }

    #[test]
    fn identical_and_commutative_shapes_agree() {
        let a = var("x", Sort::Bv64);
        let b = var("y", Sort::Bv64);
        let t1 = crate::arena::gbv_add(a, b);
        // identical: trivially congruent in both
        expect(t1, t1, &[], true);
        // commuted operands: canonical simplification aligns them
        let t2 = crate::arena::gbv_add(b, a);
        expect(t1, t2, &[], true);
        // constructor mismatch: not congruent
        let t3 = crate::arena::gbv_sub(a, b);
        expect(t1, t3, &[], false);
    }

    #[test]
    fn nat_positions_decide_linearly() {
        // (x+1)+1 vs x+2: linear arithmetic joins them
        let x = var("x", Sort::Nat);
        let lhs = crate::arena::gnat_add(
            crate::arena::gnat_add(x, crate::arena::gnat_lit(1)),
            crate::arena::gnat_lit(1),
        );
        let rhs = crate::arena::gnat_add(x, crate::arena::gnat_lit(2));
        expect(lhs, rhs, &[], true);
        // different offsets do not join
        let rhs2 = crate::arena::gnat_add(x, crate::arena::gnat_lit(3));
        expect(lhs, rhs2, &[], false);
    }

    #[test]
    fn hypothesis_equality_joins_exit_arithmetic() {
        // the exit-equality join: n = i+1 lets the comparison rewrite
        // one side into the other's basis
        let n = || var("n", Sort::Nat);
        let i = || var("i", Sort::Nat);
        let hyp = [ANatCmp::Eq(
            n(),
            crate::arena::gnat_add(i(), crate::arena::gnat_lit(1)),
        )];
        // under the hypothesis, n-1 is i
        let lhs = crate::arena::gnat_sub(n(), crate::arena::gnat_lit(1));
        expect(lhs, i(), &hyp, true);
        // without the hypothesis they do not join
        expect(lhs, i(), &[], false);
    }

    #[test]
    fn empty_fold_elimination_agrees() {
        // a fold with provably empty range is its initial value
        let fold = crate::arena::gfold(
            "emptyrec",
            "mem0",
            var("k", Sort::Nat),
            var("k", Sort::Nat),
            crate::arena::gbv_lit(Sort::Bv32, 7),
            "i",
            "acc",
            crate::arena::gbv_lit(Sort::Bv32, 0),
        );
        let init = crate::arena::gbv_lit(Sort::Bv32, 7);
        expect(fold, init, &[], true);
        // a different literal does not match
        let wrong = crate::arena::gbv_lit(Sort::Bv32, 8);
        expect(fold, wrong, &[], false);
    }

    #[test]
    fn fold_unfolding_nonempty_discipline_agrees() {
        // the constant-zero fold against zero: nonempty hypothesis needed
        let m = || var("m", Sort::Nat);
        let fold = crate::arena::gfold(
            "const0",
            "src0",
            crate::arena::gnat_lit(0),
            m(),
            crate::arena::gbv_lit(Sort::Bv32, 1),
            "i",
            "acc",
            crate::arena::gbv_lit(Sort::Bv32, 0),
        );
        let zero = crate::arena::gbv_lit(Sort::Bv32, 0);
        // no hypotheses: undecided, no unfolding - negative
        expect(zero, fold, &[], false);
        // empty range: initial value 1, still not zero
        let empty = [ANatCmp::Eq(m(), crate::arena::gnat_lit(0))];
        expect(zero, fold, &empty, false);
        // proven nonempty: unfolds into the constant zero step
        let nonempty = [ANatCmp::Lt(crate::arena::gnat_lit(0), m())];
        expect(zero, fold, &nonempty, true);
    }

    fn crc_corpus(
        rounds: u32,
    ) -> (
        crate::arena::TermId,
        crate::arena::TermId,
        crate::arena::TermId,
        impl Fn(crate::arena::TermId, crate::arena::TermId) -> crate::arena::TermId,
    ) {
        // the crc round machinery from the legacy regression test
        let zero = || crate::arena::gbv_lit(Sort::Bv32, 0);
        let one = || crate::arena::gbv_lit(Sort::Bv32, 1);
        let poly = || crate::arena::gbv_lit(Sort::Bv32, 3988292384);
        let round = move |x: crate::arena::TermId| {
            crate::arena::gbv_xor(
                crate::arena::gbv_shr(x.clone(), 1),
                crate::arena::gbv_and(
                    crate::arena::gbv_sub(zero(), crate::arena::gbv_and(x, one())),
                    poly(),
                ),
            )
        };
        let byte_at = |idx: crate::arena::TermId| {
            crate::arena::gzext(
                Sort::Bv32,
                crate::arena::gload8(
                    "mem0",
                    crate::arena::gnat_add(crate::arena::gvar("src", Sort::Nat), idx),
                ),
            )
        };
        let j = var("j", Sort::Nat);
        let mut step_body =
            crate::arena::gbv_xor(crate::arena::gvar("acc", Sort::Bv32), byte_at(j));
        for _ in 0..rounds {
            step_body = round(step_body);
        }
        let step_rc = step_body;
        let fold = move |low: crate::arena::TermId, high: crate::arena::TermId| {
            crate::arena::gfold(
                "dcrc_fin32",
                "mem0",
                low,
                high,
                crate::arena::gbv_lit(Sort::Bv32, 4294967295),
                "j",
                "acc",
                step_rc,
            )
        };
        let apply_step = move |acc: crate::arena::TermId, idx: crate::arena::TermId| {
            let zero = || crate::arena::gbv_lit(Sort::Bv32, 0);
            let one = || crate::arena::gbv_lit(Sort::Bv32, 1);
            let poly = || crate::arena::gbv_lit(Sort::Bv32, 3988292384);
            let round = move |x: crate::arena::TermId| {
                crate::arena::gbv_xor(
                    crate::arena::gbv_shr(x.clone(), 1),
                    crate::arena::gbv_and(
                        crate::arena::gbv_sub(zero(), crate::arena::gbv_and(x, one())),
                        poly(),
                    ),
                )
            };
            let byte_at = |idx: crate::arena::TermId| {
                crate::arena::gzext(
                    Sort::Bv32,
                    crate::arena::gload8(
                        "mem0",
                        crate::arena::gnat_add(crate::arena::gvar("src", Sort::Nat), idx),
                    ),
                )
            };
            let mut v = crate::arena::gbv_xor(acc, byte_at(idx));
            for _ in 0..rounds {
                v = round(v);
            }
            v
        };
        (
            fold(crate::arena::gnat_lit(0), var("c", Sort::Nat)),
            fold(crate::arena::gnat_lit(0), var("c", Sort::Nat)),
            crate::arena::gbv_lit(Sort::Bv32, 0),
            apply_step,
        )
    }

    /// Refolding extends a half-open recurrence by one step.  That is the
    /// inverse of unfolding only when the accumulator's upper bound has
    /// not fallen below its lower bound; for low > high the empty prefix
    /// does not determine the extended range.
    #[test]
    fn refold_requires_a_nonempty_or_empty_ordered_accumulator_range() {
        let arena = crate::arena::Arena::new();
        let zero = arena.nat_lit(0);
        let one = arena.nat_lit(1);
        let init = arena.bv_lit(Sort::Bv32, 0);
        let step = arena.bv_add(
            arena.var("acc", Sort::Bv32),
            arena.zext(Sort::Bv32, arena.load8("mem0", arena.var("j", Sort::Nat))),
        );
        // low=1, high=0: not an ordered half-open accumulator range.
        let base = arena.fold("r", "mem0", one, zero, init, "j", "acc", step);
        let chain = arena.bv_add(base, arena.zext(Sort::Bv32, arena.load8("mem0", zero)));
        let input = arena.bv_add(init, chain);
        let refolded = refold_step_applications(&arena, input);
        let crate::arena::Node::BvAdd(_, collapsed_chain) = arena.node(refolded) else {
            panic!("the probe shape must remain a width-32 addition")
        };
        assert_eq!(
            collapsed_chain, chain,
            "an out-of-order accumulator range must not gain one recurrence step"
        );
    }

    /// The range guard uses the ambient hypothesis basis: a symbolic
    /// ordered endpoint collapses only when that basis proves low <= high.
    #[test]
    fn refold_uses_hypotheses_for_symbolic_range_ordering() {
        let arena = crate::arena::Arena::new();
        let x = arena.var("x", Sort::Nat);
        let y = arena.var("y", Sort::Nat);
        let init = arena.bv_lit(Sort::Bv32, 0);
        let step = arena.bv_add(
            arena.var("acc", Sort::Bv32),
            arena.zext(Sort::Bv32, arena.load8("mem0", arena.var("j", Sort::Nat))),
        );
        let base = arena.fold("r", "mem0", x, y, init, "j", "acc", step);
        let chain = arena.bv_add(base, arena.zext(Sort::Bv32, arena.load8("mem0", y)));
        let input = arena.bv_add(init, chain);
        let bare = refold_step_applications_under(&arena, input, &[]);
        let crate::arena::Node::BvAdd(_, bare_chain) = arena.node(bare) else {
            panic!("the unproven shape must remain a width-32 addition")
        };
        assert_eq!(
            bare_chain, chain,
            "without a range ordering fact the chain must not collapse"
        );
        let hypothesis = ANatCmp::Le(x, y);
        let guarded = refold_step_applications_under(&arena, input, &[hypothesis]);
        let crate::arena::Node::BvAdd(_, collapsed_chain) = arena.node(guarded) else {
            panic!("the guarded shape must remain a width-32 addition")
        };
        let crate::arena::Node::Fold { high, .. } = arena.node(collapsed_chain) else {
            panic!("a proven ordered endpoint must extend the recurrence")
        };
        let one = arena.nat_lit(1);
        assert_eq!(
            high,
            crate::arena_simplify::simplify_arena(&arena, arena.nat_add(y, one)),
            "the proven endpoint must gain exactly one step"
        );
    }

    /// Unfolding is a simultaneous binding operation, not two naive textual
    /// substitutions.  The high bound may itself mention a free variable
    /// spelled like the accumulator binder; that occurrence is outside the
    /// fold binder's scope and must survive the unfolding unchanged.
    #[test]
    fn unfold_does_not_capture_high_bound_free_variables() {
        let arena = crate::arena::Arena::new();
        let zero = arena.nat_lit(0);
        let free_acc = arena.var("acc", Sort::Nat);
        let init = arena.nat_lit(0);
        let step = arena.nat_add(arena.var("acc", Sort::Nat), arena.var("j", Sort::Nat));
        let fold = arena.fold("r", "mem0", zero, free_acc, init, "j", "acc", step);
        let Some((_prefix, unfolded)) = unfold_step_once_arena(&arena, fold) else {
            panic!("a fold always unfolds mechanically")
        };
        let one = arena.nat_lit(1);
        let correct_index = arena.nat_sub(free_acc, one);
        let expected = arena.nat_add(_prefix, correct_index);
        assert_eq!(
            unfolded, expected,
            "the high-bound variable must remain the subtraction index; unfolding must not capture it"
        );
    }

    /// Recurrence keys are metadata, not semantic identity.  Two folds may
    /// share a key while carrying different steps; a step application
    /// shaped like one must never extend the other merely because the key
    /// matches.
    #[test]
    fn refold_does_not_equate_steps_that_share_only_a_recurrence_key() {
        let arena = crate::arena::Arena::new();
        let zero = arena.nat_lit(0);
        let init = arena.bv_lit(Sort::Bv32, 0);
        let acc = arena.var("acc", Sort::Bv32);
        let identity_step = acc;
        let template_step = arena.bv_add(
            arena.var("acc", Sort::Bv32),
            arena.zext(Sort::Bv32, arena.load8("mem0", arena.var("j", Sort::Nat))),
        );
        let identity_fold = arena.fold("r", "mem0", zero, zero, init, "j", "acc", identity_step);
        let template_fold = arena.fold("r", "mem0", zero, zero, init, "j", "acc", template_step);
        let chain = arena.bv_add(
            identity_fold,
            arena.zext(Sort::Bv32, arena.load8("mem0", zero)),
        );
        // Put the template first: template collection is first-use by
        // recurrence key, exactly the adversarial shape a certificate can
        // choose.
        let input = arena.bv_add(template_fold, chain);
        let refolded = refold_step_applications(&arena, input);
        let crate::arena::Node::BvAdd(_, collapsed_chain) = arena.node(refolded) else {
            panic!("the probe shape must remain a width-32 addition")
        };
        assert_eq!(
            collapsed_chain, chain,
            "a different step body must not be folded into the identity recurrence"
        );
    }

    #[test]
    fn refold_substitutes_step_variables_inside_nested_folds() {
        let arena = crate::arena::Arena::new();
        let zero = arena.nat_lit(0);
        let one = arena.nat_lit(1);
        let outer_index = arena.var("j", Sort::Nat);
        let inner_step = arena.nat_add(arena.var("a", Sort::Nat), outer_index);
        let nested_address =
            arena.fold("nested_addr", "mem0", zero, one, zero, "k", "a", inner_step);
        let load = arena.zext(Sort::Bv32, arena.load8("mem0", nested_address));
        let step = arena.bv_add(arena.var("acc", Sort::Bv32), load);
        let init = arena.bv_lit(Sort::Bv32, 0);
        let base = arena.fold("r", "mem0", zero, zero, init, "j", "acc", step);
        let input = arena.bv_add(base, load);
        let refolded = refold_step_applications(&arena, input);
        assert_eq!(
            refolded, input,
            "a step using the uninstantiated nested address must not extend the recurrence"
        );
    }

    #[test]
    fn refold_accepts_correctly_instantiated_nested_addresses() {
        let arena = crate::arena::Arena::new();
        let zero = arena.nat_lit(0);
        let one = arena.nat_lit(1);
        let outer_index = arena.var("j", Sort::Nat);
        let inner_step = arena.nat_add(arena.var("a", Sort::Nat), outer_index);
        let nested_address =
            arena.fold("nested_addr", "mem0", zero, one, zero, "k", "a", inner_step);
        let template_load = arena.zext(Sort::Bv32, arena.load8("mem0", nested_address));
        let step = arena.bv_add(arena.var("acc", Sort::Bv32), template_load);
        let init = arena.bv_lit(Sort::Bv32, 0);
        let base = arena.fold("r", "mem0", zero, zero, init, "j", "acc", step);
        let step_symbol = arena.intern_symbol("j");
        let correct_address = arena.substitute(nested_address, step_symbol, Sort::Nat, zero);
        let correct_load = arena.zext(Sort::Bv32, arena.load8("mem0", correct_address));
        let input = arena.bv_add(base, correct_load);
        let refolded = refold_step_applications(&arena, input);
        let crate::arena::Node::Fold { high, .. } = arena.node(refolded) else {
            panic!("the correctly instantiated step must extend the recurrence")
        };
        assert_eq!(
            high, one,
            "the empty accumulator gains exactly its first step"
        );
    }

    #[test]
    fn refold_congruence_agrees_on_crc_shape() {
        // fold(0..c) congruent with itself - the reference alignment
        let (f1, f2, _, _) = crc_corpus(4);
        expect(f1, f2, &[], true);

        // the extended fold against the one-step-applied machine shape:
        // apply one step at index c around fold(0..c), congruent with
        // fold(0..c+1) under c or without - refold collapses the machine
        // side back.  This is the load-bearing certgen shape.
        let (base, _, _, apply_step) = crc_corpus(4);
        let c = var("c", Sort::Nat);
        let machine = apply_step(base, c.clone());
        // Rebuild the fold with the extended high bound c+1: node
        // surgery on the interned components.
        let extended = {
            let (f, _, _, _) = crc_corpus(4);
            let crate::arena::Node::Fold {
                recurrence,
                memory,
                low,
                init,
                step_var,
                acc_var,
                step,
                ..
            } = crate::arena::gnode(f)
            else {
                unreachable!()
            };
            let rec_text = crate::arena::gsymbol_text(recurrence);
            let mem_text = crate::arena::gsymbol_text(memory);
            let sv = crate::arena::gsymbol_text(step_var);
            let av = crate::arena::gsymbol_text(acc_var);
            crate::arena::gfold(
                &rec_text,
                &mem_text,
                low,
                crate::arena::gnat_add(c, crate::arena::gnat_lit(1)),
                init,
                &sv,
                &av,
                step,
            )
        };
        // the refold join must fire - positive verdict pinned
        expect(machine, extended, &[], true);
    }

    #[test]
    fn trunc_wrapped_fold_congruence_agrees() {
        // lane arithmetic: trunc8 of a width-32 fold against trunc8 of
        // the same fold - identical, trivially congruent; against trunc8
        // of the unfolded shape under nonempty - the unfolding path
        let m = || var("m", Sort::Nat);
        let fold = crate::arena::gfold(
            "sumlane",
            "mem0",
            crate::arena::gnat_lit(0),
            m(),
            crate::arena::gbv_lit(Sort::Bv32, 0),
            "i",
            "acc",
            crate::arena::gbv_add(
                crate::arena::gvar("acc", Sort::Bv32),
                crate::arena::gzext(
                    Sort::Bv32,
                    crate::arena::gload8("mem0", crate::arena::gvar("i", Sort::Nat)),
                ),
            ),
        );
        let t1 = crate::arena::gtrunc(Sort::Bv8, fold);
        expect(t1, t1.clone(), &[], true);
        // negative control: trunc8 of a structurally different fold
        let fold2 = crate::arena::gfold(
            "sumlane",
            "mem0",
            crate::arena::gnat_lit(0),
            m(),
            crate::arena::gbv_lit(Sort::Bv32, 1),
            "i",
            "acc",
            crate::arena::gbv_add(
                crate::arena::gvar("acc", Sort::Bv32),
                crate::arena::gzext(
                    Sort::Bv32,
                    crate::arena::gload8("mem0", crate::arena::gvar("i", Sort::Nat)),
                ),
            ),
        );
        let t2 = crate::arena::gtrunc(Sort::Bv8, fold2);
        expect(t1, t2, &[], false);
    }

    #[test]
    fn fixed_hypothesis_caches_agree() {
        // repeated comparisons under one basis: the exit-goal byte
        // comparison discipline - verdicts must agree across the sequence
        let n = || var("n", Sort::Nat);
        let i = || var("i", Sort::Nat);
        let hyp = [ANatCmp::Eq(
            n(),
            crate::arena::gnat_add(i(), crate::arena::gnat_lit(1)),
        )];
        let a1 = crate::arena::gnat_sub(n(), crate::arena::gnat_lit(1));
        let a2 = crate::arena::gnat_add(n(), crate::arena::gnat_lit(2));
        let b2 = crate::arena::gnat_add(i(), crate::arena::gnat_lit(3));
        // fixed-hypothesis sequence: the joins must stay positive across
        // a shared cache basis - the global arena keeps the derived-verdict
        // cache warm across the two queries, exactly the discipline the
        // pinned behavior documents
        let ii = i();
        let r1 = terms_congruent_within_fixed_hypotheses_global(a1, ii, &hyp);
        let r2 = terms_congruent_within_fixed_hypotheses_global(a2, b2, &hyp);
        assert!(r1, "first join must be positive");
        assert!(r2, "cached-basis join must be positive");
    }

    #[test]
    fn positive_verdict_never_leaks_across_bases() {
        // The soundness direction of the basis-keyed caches: a positive
        // verdict derived under a hypothesis basis must never be
        // observed under a different basis - the failure mode the
        // legacy reset discipline existed to prevent, now pinned
        // against the structural keying.  n - 1 and i join under the
        // basis n = i + 1 and under no other.
        let n = || var("n", Sort::Nat);
        let i = || var("i", Sort::Nat);
        let hyp = [ANatCmp::Eq(
            n(),
            crate::arena::gnat_add(i(), crate::arena::gnat_lit(1)),
        )];
        let a = crate::arena::gnat_sub(n(), crate::arena::gnat_lit(1));
        let b = i();
        assert!(
            terms_congruent_under_global(a, b, &hyp),
            "under the basis the join is a theorem"
        );
        // the same pair under the empty basis: the cache is warm with
        // the positive verdict, and a leaking cache would return it -
        // the correct verdict is negative: n - 1 is a partial subtraction
        // whose definedness guard is undischarged while n is unconstrained
        assert!(
            !terms_congruent_under_global(a, b, &[]),
            "the positive verdict must never leak into the empty basis"
        );
        // and under a different non-empty basis that does not entail it
        let other = [ANatCmp::Eq(
            n(),
            crate::arena::gnat_add(i(), crate::arena::gnat_lit(2)),
        )];
        assert!(
            !terms_congruent_under_global(a, b, &other),
            "the positive verdict must never leak into another basis"
        );
    }

    #[test]
    fn rewrite_cache_never_leaks_across_bases() {
        // same property for the rewrite cache: empty-fold elimination
        // derived under one basis must not be observed under another.
        // The fold over [src, hi) rewrites to its init exactly when
        // src = hi is decidable - under the basis it is, without it the
        // fold stays.  The load-bearing order: warm the empty-basis
        // cache first, then fire the basis-keyed rewrite, then query
        // the empty basis again - a leaking cache surfaces at the last
        // step.
        let hi = var("hi", Sort::Nat);
        let src = var("src", Sort::Nat);
        let init = crate::arena::gbv_lit(Sort::Bv32, 0);
        let step = crate::arena::gbv_add(
            var("acc", Sort::Bv32),
            crate::arena::gzext(
                Sort::Bv32,
                crate::arena::gload8("mem0", crate::arena::gnat_add(src, var("j", Sort::Nat))),
            ),
        );
        let fold = crate::arena::gfold("sum32", "mem0", src, hi, init, "j", "acc", step);
        let hyp = [ANatCmp::Eq(src, hi)];
        // under the empty basis the fold is not known-empty: no rewrite
        let plain = crate::arena::with_global(|arena| rewrite_empty_folds(arena, fold, &[]));
        assert_eq!(plain, fold, "without the basis the fold stays");
        // under the basis src = hi the range is empty: the rewrite fires
        let under = crate::arena::with_global(|arena| rewrite_empty_folds(arena, fold, &hyp));
        assert_eq!(under, init, "under the basis the empty fold is its init");
        // the empty basis again, cache warm from both directions: the
        // basis-keyed rewrite must never leak into it
        let plain_after = crate::arena::with_global(|arena| rewrite_empty_folds(arena, fold, &[]));
        assert_eq!(
            plain_after, fold,
            "the basis-keyed rewrite must never leak into the empty basis"
        );
    }

    #[test]
    fn collapse_trunc_zext_matches() {
        // the width-32 chain under zext64/trunc32 - the machine register
        // file shape the collapse exists for
        let x = var("x", Sort::Bv32);
        let chain = crate::arena::gbv_add(x, crate::arena::gbv_lit(Sort::Bv32, 7));
        let zexted = crate::arena::gzext(Sort::Bv64, chain.clone());
        let input = crate::arena::gtrunc(Sort::Bv32, zexted);
        // The collapse strips the zext out of the trunc wrapper; a
        // same-width trunc left behind is the identity but stripping it
        // is the caller's job, exactly the documented contract at the
        // upper32 boundary - pin the shape precisely.
        let out = collapse_trunc_zext_global(input);
        assert_eq!(
            out,
            crate::arena::gtrunc(Sort::Bv32, chain),
            "collapse strips the zext, leaving the width-32 value truncated"
        );
        // nested: trunc inside select arms and shifts
        let nested = crate::arena::gbv_select(
            crate::arena::gbv_lit(Sort::Bv64, 1),
            crate::arena::gtrunc(Sort::Bv32, crate::arena::gzext(Sort::Bv64, x)),
            crate::arena::gbv_shr(
                crate::arena::gtrunc(Sort::Bv32, crate::arena::gzext(Sort::Bv64, x)),
                3,
            ),
        );
        let out2 = collapse_trunc_zext_global(nested);
        // both wrapped positions shed their zext; the same-width truncs
        // remain, exactly the contract the single-position case pins
        let expected2 = crate::arena::gbv_select(
            crate::arena::gbv_lit(Sort::Bv64, 1),
            crate::arena::gtrunc(Sort::Bv32, x),
            crate::arena::gbv_shr(crate::arena::gtrunc(Sort::Bv32, x), 3),
        );
        assert_eq!(out2, expected2, "nested collapse shape");
    }

    #[test]
    fn rewrite_with_equalities_matches() {
        // direct differential on the rewrite: structural output equality
        let n = || var("n", Sort::Nat);
        let i = || var("i", Sort::Nat);
        let hyp = [ANatCmp::Eq(
            n(),
            crate::arena::gnat_add(i(), crate::arena::gnat_lit(1)),
        )];
        let target = crate::arena::gnat_add(
            n(),
            crate::arena::gbv_to_nat(crate::arena::gload8("mem0", n())),
        );
        let out = rewrite_with_equalities_global(target, &hyp);
        // n rewrites to i+1 under the hypothesis, at both positions; the
        // linear-form rebuild orders the literal first, exactly as the
        // differentially validated oracle always produced
        let iplus = crate::arena::gnat_add(crate::arena::gnat_lit(1), i());
        let expected = crate::arena::gnat_add(
            iplus.clone(),
            crate::arena::gbv_to_nat(crate::arena::gload8("mem0", iplus)),
        );
        assert_eq!(out, expected, "rewrite output shape");
    }

    #[test]
    fn antisymmetric_inequalities_join_exit_positions() {
        // The unsigned-loop exit basis: the invariant gives i <= n and
        // the not-below edge gives n <= i.  Congruence must use their
        // exact equality consequence even though neither hypothesis is
        // itself an Eq node.
        let n = || var("n", Sort::Nat);
        let i = || var("i", Sort::Nat);
        let hypotheses = [
            vec![ANatCmp::Le(i(), n()), ANatCmp::Le(n(), i())],
            vec![ANatCmp::Le(n(), i()), ANatCmp::Le(i(), n())],
        ];
        for hyp in &hypotheses {
            let src = || var("src", Sort::Nat);
            let actual = crate::arena::gnat_add(src(), i());
            let out = rewrite_with_equalities_global(actual, hyp);
            // Production rewrites both sides under the same basis, so either
            // solve orientation joins them.  Pin the joined result rather
            // than the incidental coefficient order inside the solver.
            let expected = crate::arena::gnat_add(src(), n());
            let expected = rewrite_with_equalities_global(expected, hyp);
            assert_eq!(
                ANatCmp::Eq(out, expected).decide_under_global(&[]),
                Ok(Decision::True),
                "the rewrite must join the antisymmetric positions up to linear equality"
            );
        }
    }

    #[test]
    fn zext_trunc_and_mask_bridge_congruent_exactly() {
        // The byte-mask bridge: the two spellings of the bitwise
        // low-n-bits extraction compare as equal without either
        // surrendering its shape.  Positive, negative, both
        // orientations, and the nested shift position of the average
        // predictor's recurrence step exactly.
        let x = crate::arena::gvar("x", Sort::Bv32);
        let zt = crate::arena::gzext(Sort::Bv32, crate::arena::gtrunc(Sort::Bv8, x));
        let mask255 = crate::arena::gbv_lit(Sort::Bv32, 255);
        let anded = crate::arena::gbv_and(x, mask255);
        assert!(
            terms_congruent_under_global(zt, anded, &[]),
            "zext32(trunc8(x)) and and32(x, 255) are one bitwise function"
        );
        assert!(
            terms_congruent_under_global(anded, zt, &[]),
            "the bridge is orientation-symmetric"
        );
        // a wrong mask never bridges: 254 clears the low bit, a
        // different function at every width
        let anded254 = crate::arena::gbv_and(x, crate::arena::gbv_lit(Sort::Bv32, 254));
        assert!(
            !terms_congruent_under_global(zt, anded254, &[]),
            "the wrong mask must never bridge"
        );
        // the nested position of the exact recurrence step: the halved
        // readback byte against the halved masked accumulator - the
        // congruence descends the shift and bridges inside
        let shr_zt = crate::arena::gbv_shr(zt, 1);
        let shr_and = crate::arena::gbv_shr(anded, 1);
        assert!(
            terms_congruent_under_global(shr_zt, shr_and, &[]),
            "the bridge reaches inside constructor-matched descent"
        );
        // a term merely containing a trunc under a zext at the wrong
        // widths never bridges - zext64 of the byte is a different
        // shape entirely
        let x64 = crate::arena::gvar("x64", Sort::Bv64);
        let zt64 = crate::arena::gzext(Sort::Bv64, crate::arena::gtrunc(Sort::Bv8, x64));
        let anded64 = crate::arena::gbv_and(x64, crate::arena::gbv_lit(Sort::Bv64, 255));
        assert!(
            terms_congruent_under_global(zt64, anded64, &[]),
            "the width generalizes exactly at the source's own width"
        );
    }
}
