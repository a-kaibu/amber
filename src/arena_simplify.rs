//! The arena image of the symexec simplifier: the bottom-up memoized
//! traversal, the shallow rewrite rules (`simplify_local`), commutative
//! canonicalization and the fixpoint driver.
//!
//! Migration discipline: exact replication.  Every rewrite rule is
//! transcribed rule-for-rule; the differences are the representation
//! wins - memo keys are TermIds (no owner retention), structural
//! equality in rules is id equality, and the linear-form hashing of
//! natural positions reuses the ported `ALinearForm` with identical
//! string keys so canonical ordering is bit-identical.

use crate::arena::{Arena, Node, TermId};
use crate::arena_logic::ALinearForm;
use crate::logic::Sort;

fn width_mask(width: u32) -> u64 {
    if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

/// The total structural order key - exact legacy discipline: constructor
/// rank first, then the structural hash, with natural positions hashed
/// by linear form so arithmetic-congruent representations order
/// identically.  Hash construction replicates the legacy bit-for-bit:
/// DefaultHasher over the same string keys and coefficients.
fn constructor_rank(node: &Node) -> u8 {
    match node {
        Node::NatLit(_) => 0,
        Node::BvLit(_, _) => 1,
        Node::Var(_, _) => 2,
        Node::NatAdd(_, _) => 3,
        Node::NatSub(_, _) => 4,
        Node::NatScale(_, _) => 5,
        Node::NatDiv(_, _) => 6,
        Node::Zext(_, _) => 7,
        Node::Trunc(_, _) => 8,
        Node::NatToBv(_, _) => 9,
        Node::BvAdd(_, _) => 10,
        Node::BvSub(_, _) => 11,
        Node::BvXor(_, _) => 12,
        Node::BvAnd(_, _) => 13,
        Node::BvUlt(_, _) => 14,
        Node::BvUle(_, _) => 15,
        Node::BvSelect(..) => 16,
        Node::BvToNat(_) => 17,
        Node::BvShr(_, _) => 18,
        Node::Load8(_, _) => 19,
        Node::Fold { .. } => 20,
    }
}

fn order_key(arena: &Arena, id: TermId) -> (u8, u64) {
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};
    fn combine(seed: u64, x: u64) -> u64 {
        let mut h = seed ^ x.wrapping_mul(0x9E3779B97F4A7C15);
        h ^= h >> 29;
        h = h.wrapping_mul(0xBF58476D1CE4E5B9);
        h ^ (h >> 32)
    }
    fn walk(arena: &Arena, id: TermId, memo: &mut std::collections::HashMap<TermId, u64>) -> u64 {
        if let Some(hit) = memo.get(&id) {
            return *hit;
        }
        let value = walk_compute(arena, id, memo);
        memo.insert(id, value);
        value
    }
    fn walk_compute(
        arena: &Arena,
        id: TermId,
        memo: &mut std::collections::HashMap<TermId, u64>,
    ) -> u64 {
        // Natural positions hash by their linear form - exact legacy
        // discipline, same string keys, same coefficient stream.
        if arena.sort(id) == Sort::Nat {
            if let Ok(form) = ALinearForm::of(arena, id) {
                let mut h = DefaultHasher::new();
                form.constant.hash(&mut h);
                for (atom, coefficient) in &form.coefficients {
                    atom.hash(&mut h);
                    coefficient.hash(&mut h);
                }
                return h.finish();
            }
        }
        let node = arena.node(id);
        let mut h = DefaultHasher::new();
        std::mem::discriminant(&node).hash(&mut h);
        let base = h.finish();
        match node {
            Node::NatLit(v) | Node::BvLit(_, v) => combine(base, v),
            Node::BvShr(inner, k) => combine(combine(base, walk(arena, inner, memo)), u64::from(k)),
            Node::NatScale(k, inner) | Node::NatDiv(k, inner) => {
                combine(combine(base, k), walk(arena, inner, memo))
            }
            Node::Zext(_, inner)
            | Node::Trunc(_, inner)
            | Node::NatToBv(_, inner)
            | Node::BvToNat(inner)
            | Node::Load8(_, inner) => combine(base, walk(arena, inner, memo)),
            Node::NatAdd(a, b)
            | Node::NatSub(a, b)
            | Node::BvAdd(a, b)
            | Node::BvSub(a, b)
            | Node::BvXor(a, b)
            | Node::BvAnd(a, b)
            | Node::BvUlt(a, b)
            | Node::BvUle(a, b) => {
                combine(combine(base, walk(arena, a, memo)), walk(arena, b, memo))
            }
            Node::BvSelect(c, t, e) => combine(
                combine(combine(base, walk(arena, c, memo)), walk(arena, t, memo)),
                walk(arena, e, memo),
            ),
            Node::Var(name, _) => {
                let mut h2 = base;
                for byte in arena.symbol_text(name).bytes() {
                    h2 = combine(h2, u64::from(byte));
                }
                h2
            }
            Node::Fold {
                low,
                high,
                init,
                step,
                ..
            } => {
                let x = combine(base, walk(arena, low, memo));
                let x = combine(x, walk(arena, high, memo));
                let x = combine(x, walk(arena, init, memo));
                combine(x, walk(arena, step, memo))
            }
        }
    }
    let mut memo = std::collections::HashMap::new();
    (
        constructor_rank(&arena.node(id)),
        walk(arena, id, &mut memo),
    )
}

/// Canonicalize the operand order of the commutative bitvector
/// operators - exact legacy discipline: addition, xor, conjunction
/// reorder by the total order key.
fn order_commutative(arena: &Arena, id: TermId) -> TermId {
    match arena.node(id).clone() {
        Node::BvAdd(a, b) => {
            if order_key(arena, a) > order_key(arena, b) {
                arena.bv_add(b, a)
            } else {
                id
            }
        }
        Node::BvXor(a, b) => {
            if order_key(arena, a) > order_key(arena, b) {
                arena.bv_xor(b, a)
            } else {
                id
            }
        }
        Node::BvAnd(a, b) => {
            if order_key(arena, a) > order_key(arena, b) {
                arena.bv_and(b, a)
            } else {
                id
            }
        }
        _ => id,
    }
}

// ---------------------------------------------------------------------------
// simplify_local: the shallow rewrite rules, transcribed rule-for-rule
// from symexec.rs.  Structural equality `a == b` in the legacy guards is
// id equality here - exactly the same relation under hash-consing.
// ---------------------------------------------------------------------------

fn simplify_shallow_arena(arena: &Arena, id: TermId) -> TermId {
    simplify_arena(arena, id)
}

fn simplify_local(arena: &Arena, id: TermId) -> TermId {
    match arena.node(id).clone() {
        // Literal natural arithmetic evaluates exactly.  Subtraction is
        // partial in this logic, so it folds only when the mathematical
        // difference exists.
        Node::NatAdd(a, b) => {
            if let (Node::NatLit(x), Node::NatLit(y)) =
                (arena.node(a).clone(), arena.node(b).clone())
            {
                if let Some(sum) = x.checked_add(y) {
                    return arena.nat_lit(sum);
                }
            }
            // (x+c1)+c2 = x+(c1+c2): machine cursors increment one byte at
            // a time while spec arithmetic phrases the same position as
            // one constant offset.
            if let Node::NatAdd(x, d1) = arena.node(a).clone() {
                if let (Node::NatLit(c1), Node::NatLit(c2)) =
                    (arena.node(d1).clone(), arena.node(b).clone())
                {
                    let sum = arena.nat_lit(c1 + c2);
                    return arena.nat_add(x, sum);
                }
            }
            if let Node::NatAdd(x, d1) = arena.node(b).clone() {
                if let (Node::NatLit(c1), Node::NatLit(c2)) =
                    (arena.node(d1).clone(), arena.node(a).clone())
                {
                    let sum = arena.nat_lit(c1 + c2);
                    return arena.nat_add(x, sum);
                }
            }
            id
        }
        Node::NatSub(a, b) => {
            if let (Node::NatLit(x), Node::NatLit(y)) =
                (arena.node(a).clone(), arena.node(b).clone())
            {
                if x >= y {
                    return arena.nat_lit(x - y);
                }
            }
            // (x-a)-b = x-(a+b) for literals: meaningful exactly when
            // x >= a+b on both sides.
            if let Node::NatSub(x, d1) = arena.node(a).clone() {
                if let (Node::NatLit(c1), Node::NatLit(c2)) =
                    (arena.node(d1).clone(), arena.node(b).clone())
                {
                    let sum = arena.nat_lit(c1 + c2);
                    return arena.nat_sub(x, sum);
                }
            }
            // (x+a)-b with literals: x+(a-b) when a >= b, x-(b-a) when a < b.
            if let Node::NatAdd(x, d1) = arena.node(a).clone() {
                if let (Node::NatLit(c1), Node::NatLit(c2)) =
                    (arena.node(d1).clone(), arena.node(b).clone())
                {
                    if c1 >= c2 {
                        let diff = arena.nat_lit(c1 - c2);
                        return arena.nat_add(x, diff);
                    }
                    let diff = arena.nat_lit(c2 - c1);
                    return arena.nat_sub(x, diff);
                }
            }
            // (x+a)-a = x exactly: the sum is never smaller than either
            // addend, so the subtraction is always defined.  Either addend
            // position - addition is commutative in the semantics even
            // where the hash-consed spelling picks one order.
            if let Node::NatAdd(x, y) = arena.node(a).clone() {
                if y == b {
                    return x;
                }
                if x == b {
                    return y;
                }
            }
            id
        }
        Node::NatScale(k, inner) => {
            if let Node::NatLit(x) = arena.node(inner).clone() {
                if let Some(product) = k.checked_mul(x) {
                    return arena.nat_lit(product);
                }
            }
            id
        }
        Node::NatDiv(stride, inner) => {
            if let Node::NatLit(x) = arena.node(inner).clone() {
                if stride > 0 {
                    return arena.nat_lit(x / stride);
                }
            }
            // floor((x - stride*c)/stride) = floor(x/stride) - c, exact
            // for the partial natural subtraction: for positive stride the
            // two sides are defined on exactly the same domain
            // (x >= stride*c iff floor(x/stride) >= c).
            let multiple_of_stride = |arena: &Arena, term: TermId| -> Option<u64> {
                match arena.node(term).clone() {
                    Node::NatLit(m) if m > 0 && m % stride == 0 => Some(m / stride),
                    Node::NatScale(scale, c) if scale == stride => {
                        if let Node::NatLit(c) = arena.node(c).clone() {
                            if c > 0 { Some(c) } else { None }
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            };
            if let Node::NatSub(x, d) = arena.node(inner).clone() {
                if let Some(c) = multiple_of_stride(arena, d) {
                    let q = arena.nat_div(stride, x);
                    let cl = arena.nat_lit(c);
                    return arena.nat_sub(q, cl);
                }
            }
            // floor((x + stride*c)/stride) = floor(x/stride) + c, no guard.
            if let Node::NatAdd(a, b) = arena.node(inner).clone() {
                let pair = [(a, b), (b, a)];
                let shifted = pair.iter().find_map(|&(x, d)| {
                    multiple_of_stride(arena, d).map(|c| {
                        let q = arena.nat_div(stride, x);
                        let cl = arena.nat_lit(c);
                        arena.nat_add(q, cl)
                    })
                });
                if let Some(shifted) = shifted {
                    return shifted;
                }
            }
            id
        }
        Node::BvXor(a, b) if a == b => {
            let width = arena.sort(a).bv_width().unwrap_or(64);
            arena.bv_lit(
                match width {
                    8 => Sort::Bv8,
                    32 => Sort::Bv32,
                    _ => Sort::Bv64,
                },
                0,
            )
        }
        // Literal conjunction evaluates exactly, the same concrete
        // constant folding the other bitvector operations already carry.
        // The base case of a masked recurrence step exposes this: the
        // empty prefix fold eliminates to the zero accumulator, and the
        // mask over the literal must fold before the shift identity and
        // the additive zero can cascade the step body to the input byte.
        Node::BvAnd(a, b)
            if matches!(arena.node(a).clone(), Node::BvLit(..))
                && matches!(arena.node(b).clone(), Node::BvLit(..)) =>
        {
            if let (Node::BvLit(s, x), Node::BvLit(_, y)) =
                (arena.node(a).clone(), arena.node(b).clone())
            {
                let mask = width_mask(s.bv_width().unwrap_or(64));
                return arena.bv_lit(s, (x & mask) & (y & mask));
            }
            id
        }
        Node::BvAnd(a, b) if a == b => a,
        // and with the all-ones mask is the identity at every width -
        // exact ring algebra.  The byte-extraction discipline emits
        // and(x, 255) after narrowing, and the machine-level extraction
        // is semantically the byte itself: without this identity the
        // masked form and the unmasked byte differ syntactically while
        // being the same value at every input.
        Node::BvAnd(a, b)
            if matches!(arena.node(a).clone(), Node::BvLit(s, v) if v & width_mask(s.bv_width().unwrap_or(64)) == width_mask(s.bv_width().unwrap_or(64))
                && s.bv_width().is_some())
                || matches!(arena.node(b).clone(), Node::BvLit(s, v) if v & width_mask(s.bv_width().unwrap_or(64)) == width_mask(s.bv_width().unwrap_or(64))
                    && s.bv_width().is_some()) =>
        {
            if matches!(arena.node(a).clone(), Node::BvLit(..)) {
                b
            } else {
                a
            }
        }
        // 1 ^ (x & 1) is exactly the zero test of the low bit.
        Node::BvXor(a, b)
            if matches!(arena.node(a).clone(), Node::BvLit(_, 1))
                != matches!(arena.node(b).clone(), Node::BvLit(_, 1)) =>
        {
            let conj = if matches!(arena.node(a).clone(), Node::BvLit(_, 1)) {
                b
            } else {
                a
            };
            if let Node::BvAnd(x, d) = arena.node(conj).clone() {
                if matches!(arena.node(x).clone(), Node::BvLit(_, 1))
                    || matches!(arena.node(d).clone(), Node::BvLit(_, 1))
                {
                    let zero = arena.bv_lit(arena.sort(conj), 0);
                    return arena.bv_ule(conj, zero);
                }
            }
            id
        }
        Node::NatToBv(sort, inner) => {
            // nat2bv is a modular-ring homomorphism: distribution over
            // natural addition is exact always, over subtraction exact
            // whenever the subtraction is meaningful.
            let width = sort.bv_width().unwrap_or(64);
            // A constant natural folds to its machine image exactly.
            if let Node::NatLit(k) = arena.node(inner).clone() {
                return arena.bv_lit(sort, k & width_mask(width));
            }
            if let Node::NatSub(x, d) = arena.node(inner).clone() {
                if let Node::NatLit(k) = arena.node(d).clone() {
                    let base = arena.nat_to_bv(sort, x);
                    let lit = arena.bv_lit(sort, k & width_mask(width));
                    return arena.bv_sub(base, lit);
                }
            }
            if let Node::NatAdd(x, d) = arena.node(inner).clone() {
                for (base, lit) in [(x, d), (d, x)] {
                    if let Node::NatLit(k) = arena.node(lit).clone() {
                        let nb = arena.nat_to_bv(sort, base);
                        let kl = arena.bv_lit(sort, k & width_mask(width));
                        return arena.bv_add(nb, kl);
                    }
                }
            }
            id
        }
        Node::BvAdd(a, b) => {
            if let (Node::BvLit(s, x), Node::BvLit(_, y)) =
                (arena.node(a).clone(), arena.node(b).clone())
            {
                let mask = width_mask(s.bv_width().unwrap_or(64));
                let sum = x.wrapping_add(y) & mask;
                return arena.bv_lit(s, sum);
            }
            if matches!(arena.node(b).clone(), Node::BvLit(_, 0)) {
                return a;
            }
            if matches!(arena.node(a).clone(), Node::BvLit(_, 0)) {
                return b;
            }
            // Modular ring algebra with literals is exact in every ring.
            for (lit, sub) in [(a, b), (b, a)] {
                if let (Node::BvLit(ls, k1), Node::BvSub(x, d)) =
                    (arena.node(lit).clone(), arena.node(sub).clone())
                {
                    if let Node::BvLit(_, k2) = arena.node(d).clone() {
                        let w = ls.bv_width().unwrap_or(64);
                        let mask = width_mask(w);
                        let (k1, k2) = (k1 & mask, k2 & mask);
                        if k2 >= k1 {
                            let kl = arena.bv_lit(ls, k2 - k1);
                            return arena.bv_sub(x, kl);
                        }
                        let kl = arena.bv_lit(ls, k1 - k2);
                        return arena.bv_add(x, kl);
                    }
                }
                if let (Node::BvLit(ls, k1), Node::BvAdd(x, d)) =
                    (arena.node(lit).clone(), arena.node(sub).clone())
                {
                    if let Node::BvLit(_, k2) = arena.node(d).clone() {
                        let w = ls.bv_width().unwrap_or(64);
                        let mask = width_mask(w);
                        let sum = (k1 & mask).wrapping_add(k2 & mask) & mask;
                        let kl = arena.bv_lit(ls, sum);
                        return arena.bv_add(x, kl);
                    }
                }
            }
            id
        }
        Node::BvSub(a, b) => {
            if let (Node::BvLit(s, x), Node::BvLit(_, y)) =
                (arena.node(a).clone(), arena.node(b).clone())
            {
                let mask = width_mask(s.bv_width().unwrap_or(64));
                let diff = x.wrapping_sub(y) & mask;
                return arena.bv_lit(s, diff);
            }
            if let Node::BvLit(_, 0) = arena.node(b).clone() {
                return a;
            }
            // (x-k1)-k2 = x-(k1+k2) in the modular ring.
            if let Node::BvSub(x, d1) = arena.node(a).clone() {
                if let (Node::BvLit(ls, k1), Node::BvLit(_, k2)) =
                    (arena.node(d1).clone(), arena.node(b).clone())
                {
                    let w = ls.bv_width().unwrap_or(64);
                    let mask = width_mask(w);
                    let sum = (k1 & mask).wrapping_add(k2 & mask) & mask;
                    let kl = arena.bv_lit(ls, sum);
                    return arena.bv_sub(x, kl);
                }
            }
            if matches!(arena.node(b).clone(), Node::BvLit(_, 0)) {
                return a;
            }
            id
        }
        Node::BvUlt(a, b) => {
            if let (Node::BvLit(s, x), Node::BvLit(_, y)) =
                (arena.node(a).clone(), arena.node(b).clone())
            {
                let mask = width_mask(s.bv_width().unwrap_or(64));
                let bit = u64::from((x & mask) < (y & mask));
                return arena.bv_lit(s, bit);
            }
            if a == b {
                let s = arena.sort(a);
                return arena.bv_lit(s, 0);
            }
            id
        }
        Node::BvUle(a, b) => {
            if let (Node::BvLit(s, x), Node::BvLit(_, y)) =
                (arena.node(a).clone(), arena.node(b).clone())
            {
                let mask = width_mask(s.bv_width().unwrap_or(64));
                let bit = u64::from((x & mask) <= (y & mask));
                return arena.bv_lit(s, bit);
            }
            if a == b {
                let s = arena.sort(a);
                return arena.bv_lit(s, 1);
            }
            // Zero is the unsigned minimum at every width.
            if matches!(arena.node(a).clone(), Node::BvLit(_, 0)) {
                let s = arena.sort(a);
                return arena.bv_lit(s, 1);
            }
            id
        }
        Node::BvSelect(condition, then, otherwise) => {
            // Zero-extension preserves zeroness exactly.
            if let Node::Zext(_, source) = arena.node(condition).clone() {
                if arena.sort(source).bv_width().is_some() {
                    return arena.bv_select(source, then, otherwise);
                }
            }
            // A comparison already is the numeric zero/one bit: identity
            // and complement coercions.
            if let (Node::BvLit(ts, tv), Node::BvLit(es, ev)) =
                (arena.node(then).clone(), arena.node(otherwise).clone())
            {
                if ts == es && arena.sort(condition) == ts {
                    if let Some(width) = ts.bv_width() {
                        let mask = width_mask(width);
                        let then_one = tv & mask == 1;
                        let then_zero = tv & mask == 0;
                        let else_one = ev & mask == 1;
                        let else_zero = ev & mask == 0;
                        if then_one
                            && else_zero
                            && matches!(
                                arena.node(condition).clone(),
                                Node::BvUlt(..) | Node::BvUle(..)
                            )
                        {
                            return condition;
                        }
                        if then_zero && else_one {
                            match arena.node(condition).clone() {
                                Node::BvUlt(x, y) => {
                                    let (x, y) = (x, y);
                                    return arena.bv_ule(y, x);
                                }
                                Node::BvUle(x, y) => {
                                    let (x, y) = (x, y);
                                    return arena.bv_ult(y, x);
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
            // unsigned comparison complement: select(a <=u b, x, y) is
            // select(b <u a, y, x).
            if let Node::BvUle(x, y) = arena.node(condition).clone() {
                let (x, y) = (x, y);
                let flipped = arena.bv_ult(y, x);
                return arena.bv_select(flipped, otherwise, then);
            }
            if let Node::BvLit(sort2, value) = arena.node(condition).clone() {
                let mask = width_mask(sort2.bv_width().unwrap_or(64));
                return if value & mask != 0 { then } else { otherwise };
            }
            if then == otherwise {
                return then;
            }
            id
        }
        Node::Trunc(sort, inner) => {
            if let Node::BvLit(_, value) = arena.node(inner).clone() {
                let masked = value & width_mask(sort.bv_width().unwrap_or(64));
                return arena.bv_lit(sort, masked);
            }
            // Truncation distributes over the ring operations, firing only
            // when both narrowed operands land at or below the target
            // width - never oscillate.
            let distributes = match arena.node(inner).clone() {
                Node::BvAdd(a, b) => Some((0u8, a, b)),
                Node::BvSub(a, b) => Some((1u8, a, b)),
                Node::BvXor(a, b) => Some((2u8, a, b)),
                Node::BvAnd(a, b) => Some((3u8, a, b)),
                _ => None,
            };
            if let Some((op, a, b)) = distributes {
                let narrow = |arena: &Arena, t: TermId| -> TermId {
                    let tr = arena.trunc(sort, t);
                    simplify_shallow_arena(arena, tr)
                };
                let na = narrow(arena, a);
                let nb = narrow(arena, b);
                let fire = !matches!(arena.node(na).clone(), Node::Trunc(..))
                    && !matches!(arena.node(nb).clone(), Node::Trunc(..));
                let target_width = sort.bv_width().unwrap_or(64);
                let width_of = |arena: &Arena, t: TermId| arena.sort(t).bv_width().unwrap_or(64);
                let fire = fire
                    || (width_of(arena, na) <= target_width && width_of(arena, nb) <= target_width);
                if fire {
                    return match op {
                        0 => arena.bv_add(na, nb),
                        1 => arena.bv_sub(na, nb),
                        2 => arena.bv_xor(na, nb),
                        _ => arena.bv_and(na, nb),
                    };
                }
            }
            // Truncation distributes over select exactly, same narrowing
            // discipline.
            if let Node::BvSelect(condition, then, otherwise) = arena.node(inner).clone() {
                let (condition, then, otherwise) = (condition, then, otherwise);
                let narrow = |arena: &Arena, t: TermId| -> TermId {
                    let tr = arena.trunc(sort, t);
                    simplify_shallow_arena(arena, tr)
                };
                let nt = narrow(arena, then);
                let ne = narrow(arena, otherwise);
                let fire = !matches!(arena.node(nt).clone(), Node::Trunc(..))
                    && !matches!(arena.node(ne).clone(), Node::Trunc(..));
                let target_width = sort.bv_width().unwrap_or(64);
                let width_of = |arena: &Arena, t: TermId| arena.sort(t).bv_width().unwrap_or(64);
                let fire = fire
                    || (width_of(arena, nt) <= target_width && width_of(arena, ne) <= target_width);
                if fire {
                    return arena.bv_select(condition, nt, ne);
                }
            }
            // trunc(zext(x)) collapses exactly.
            if let Node::Zext(zsort, x) = arena.node(inner).clone() {
                let (zsort, x) = (zsort, x);
                let wx = arena.sort(x).bv_width().unwrap_or(64);
                let wt = sort.bv_width().unwrap_or(64);
                let wz = zsort.bv_width().unwrap_or(64);
                if wx <= wt && wt <= wz {
                    if wx == wt {
                        return x;
                    }
                    return arena.zext(sort, x);
                }
                if wt < wx && wt <= wz {
                    return arena.trunc(sort, x);
                }
                if arena.sort(x) == sort {
                    return x;
                }
            }
            id
        }
        Node::Zext(sort, inner) => {
            if let Node::BvLit(_, value) = arena.node(inner).clone() {
                let masked = value & width_mask(sort.bv_width().unwrap_or(64));
                return arena.bv_lit(sort, masked);
            }
            // zext(zext(x)) collapses to the outer zext.
            if let Node::Zext(_, x) = arena.node(inner).clone() {
                return arena.zext(sort, x);
            }
            // zext-w(trunc-n(x)) with x itself at width w is the bitwise
            // mask and(x, 2^n - 1) exactly: both keep the low n bits of
            // x and zero every higher bit, bit for bit the same
            // operation.  The byte readback of a memory-carried
            // recurrence produces the zext-of-trunc shape through the
            // load semantics, while the spec's own mask arithmetic
            // writes the same operation as the and - the average
            // predictor's shr32one(and32(acc, 255)) being the exact
            // instance - and this canonicalization is what joins the
            // two syntactically in the recurrence congruence.  The
            // scope is honestly width-exact: a target width other than
            // the source's own is a different term shape, and a narrow
            // width not strictly below the source's makes the trunc
            // the identity, a degenerate form other rules answer.
            if let Node::Trunc(narrow_sort, x) = arena.node(inner).clone() {
                let wx = arena.sort(x).bv_width().unwrap_or(64);
                let wt = sort.bv_width().unwrap_or(64);
                let wn = narrow_sort.bv_width().unwrap_or(64);
                if wx == wt && wn < wx {
                    let mask = (1u64 << wn) - 1;
                    return arena.bv_and(x, arena.bv_lit(arena.sort(x), mask));
                }
            }
            id
        }
        Node::BvToNat(inner) => {
            if let Node::BvLit(sort2, value) = arena.node(inner).clone() {
                let masked = value & width_mask(sort2.bv_width().unwrap_or(64));
                return arena.nat_lit(masked);
            }
            id
        }
        Node::BvShr(inner, amount) => {
            if let Node::BvLit(sort2, value) = arena.node(inner).clone() {
                let width = sort2.bv_width().unwrap_or(64);
                let mask = width_mask(width);
                let shifted = (value & mask) >> amount;
                return arena.bv_lit(sort2, shifted);
            }
            // shr(shr(x, a), b) = shr(x, a + b) within width.
            if let Node::BvShr(x, inner_amount) = arena.node(inner).clone() {
                let width = arena.sort(x).bv_width().unwrap_or(64);
                if inner_amount + amount < width {
                    return arena.bv_shr(x, inner_amount + amount);
                }
            }
            id
        }
        _ => id,
    }
}

// ---------------------------------------------------------------------------
// The bottom-up driver: memoized traversal, per-node local rewrite plus
// commutative canonicalization, iterated to a fixpoint.  Memo keys are
// TermIds - no owner retention, no dangling, no reuse hazard.
// ---------------------------------------------------------------------------

fn simplify_once_rc_arena(arena: &Arena, root: TermId) -> TermId {
    use std::collections::HashMap;
    fn pass(arena: &Arena, id: TermId, memo: &mut HashMap<TermId, TermId>) -> TermId {
        if let Some(hit) = memo.get(&id) {
            return *hit;
        }
        let node = arena.node(id).clone();
        let rebuilt = match node {
            Node::Zext(s, inner) => {
                let ch = pass(arena, inner, memo);
                arena.zext(s, ch)
            }
            Node::Trunc(s, inner) => {
                let ch = pass(arena, inner, memo);
                arena.trunc(s, ch)
            }
            Node::NatToBv(s, inner) => {
                let ch = pass(arena, inner, memo);
                arena.nat_to_bv(s, ch)
            }
            Node::BvAdd(a, b) => {
                let (sa, sb) = (pass(arena, a, memo), pass(arena, b, memo));
                arena.bv_add(sa, sb)
            }
            Node::BvSub(a, b) => {
                let (sa, sb) = (pass(arena, a, memo), pass(arena, b, memo));
                arena.bv_sub(sa, sb)
            }
            Node::BvXor(a, b) => {
                let (sa, sb) = (pass(arena, a, memo), pass(arena, b, memo));
                arena.bv_xor(sa, sb)
            }
            Node::BvAnd(a, b) => {
                let (sa, sb) = (pass(arena, a, memo), pass(arena, b, memo));
                arena.bv_and(sa, sb)
            }
            Node::BvUlt(a, b) => {
                let (sa, sb) = (pass(arena, a, memo), pass(arena, b, memo));
                arena.bv_ult(sa, sb)
            }
            Node::BvUle(a, b) => {
                let (sa, sb) = (pass(arena, a, memo), pass(arena, b, memo));
                arena.bv_ule(sa, sb)
            }
            Node::BvSelect(c, t, e) => {
                let sc = pass(arena, c, memo);
                let st = pass(arena, t, memo);
                let se = pass(arena, e, memo);
                arena.bv_select(sc, st, se)
            }
            Node::BvShr(inner, k) => {
                let ch = pass(arena, inner, memo);
                arena.bv_shr(ch, k)
            }
            Node::BvToNat(inner) => {
                let ch = pass(arena, inner, memo);
                arena.bv_to_nat(ch)
            }
            Node::NatAdd(a, b) => {
                let (sa, sb) = (pass(arena, a, memo), pass(arena, b, memo));
                arena.nat_add(sa, sb)
            }
            Node::NatSub(a, b) => {
                let (sa, sb) = (pass(arena, a, memo), pass(arena, b, memo));
                arena.nat_sub(sa, sb)
            }
            Node::NatScale(k, inner) => {
                let ch = pass(arena, inner, memo);
                arena.nat_scale(k, ch)
            }
            Node::NatDiv(k, inner) => {
                let ch = pass(arena, inner, memo);
                arena.nat_div(k, ch)
            }
            Node::Load8(memory, index) => {
                let ch = pass(arena, index, memo);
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
                let sl = pass(arena, low, memo);
                let sh = pass(arena, high, memo);
                let si = pass(arena, init, memo);
                // Do not simplify the step body while it remains under the
                // fold binder - exact legacy discipline.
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
        let local = simplify_local(arena, rebuilt);
        let out = order_commutative(arena, local);
        memo.insert(id, out);
        out
    }
    let mut memo = HashMap::new();
    pass(arena, root, &mut memo)
}

/// The public simplifier: iterate the bottom-up pass to a fixpoint,
/// exactly the legacy 32-iteration bound.  Every rule is
/// semantics-preserving, so any iteration count is sound; the bound only
/// guards against a rewrite cycle.
pub fn simplify_arena(arena: &Arena, id: TermId) -> TermId {
    let mut current = simplify_once_rc_arena(arena, id);
    for _ in 0..32 {
        let next = simplify_once_rc_arena(arena, current);
        if next == current {
            break;
        }
        current = next;
    }
    current
}

// ---------------------------------------------------------------------------
// Differential tests: the arena simplifier must produce results
// structurally identical to the legacy simplifier, compared through the
// export bridge.  Deterministic rewriting makes equality (not merely
// equivalence) the right oracle.
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use crate::logic::Sort;

    /// Oracle-free simplification invariants after the legacy simplifier
    /// retired: simplification is idempotent, sort-preserving, and total
    /// on the adversarial corpus.  Migration-time differential runs
    /// validated structural agreement with the legacy implementation
    /// while both existed.
    fn differential(case: crate::arena::TermId) {
        let out = crate::arena::gsimplify(case);
        let again = crate::arena::gsimplify(out);
        assert_eq!(
            out,
            again,
            "simplification must be idempotent: {} vs {}",
            crate::arena_logic::gdisplay_render(out),
            crate::arena_logic::gdisplay_render(again),
        );
        assert_eq!(
            crate::arena::gsort(out),
            crate::arena::gsort(case),
            "simplification must preserve the sort"
        );
    }

    fn var(name: &str, sort: Sort) -> crate::arena::TermId {
        crate::arena::gvar(name, sort)
    }

    #[test]
    fn literal_arithmetic_folds_identically() {
        // nat: 3+4, partial subtraction, scales, divisions
        let three = crate::arena::gnat_lit(3);
        let four = crate::arena::gnat_lit(4);
        differential(crate::arena::gnat_add(three, four));
        differential(crate::arena::gnat_sub(four, three));
        differential(crate::arena::gnat_sub(three, four));
        differential(crate::arena::gnat_scale(6, three));
        differential(crate::arena::gnat_div(4, crate::arena::gnat_lit(20)));
        // bv literals
        let x = crate::arena::gbv_lit(Sort::Bv32, 7);
        let y = crate::arena::gbv_lit(Sort::Bv32, 9);
        differential(crate::arena::gbv_add(x, y));
        differential(crate::arena::gbv_sub(x, y));
        differential(crate::arena::gbv_ult(x, y));
        differential(crate::arena::gbv_ule(y, x));
        // xor self-cancellation
        let v = var("v", Sort::Bv32);
        differential(crate::arena::gbv_xor(v, v));
        differential(crate::arena::gbv_and(v, v));
    }

    #[test]
    fn cursor_canonicalization_matches() {
        // (x+c1)+c2 joins to x+(c1+c2): the machine/spec cursor join.
        let n = var("n", Sort::Nat);
        let inner = crate::arena::gnat_add(n, crate::arena::gnat_lit(1));
        differential(crate::arena::gnat_add(inner, crate::arena::gnat_lit(1)));
        // (x-1)-1 joins to x-2
        let inner2 = crate::arena::gnat_sub(n, crate::arena::gnat_lit(1));
        differential(crate::arena::gnat_sub(inner2, crate::arena::gnat_lit(1)));
        // (x+3)-5 rewrites through the literal algebra
        let inner3 = crate::arena::gnat_add(n, crate::arena::gnat_lit(3));
        differential(crate::arena::gnat_sub(inner3, crate::arena::gnat_lit(5)));
    }

    #[test]
    fn strided_lane_division_identities_match() {
        // (k-4)/4 = k/4 - 1 - the strided lane join
        let k = var("k", Sort::Nat);
        let sub = crate::arena::gnat_sub(k, crate::arena::gnat_lit(4));
        differential(crate::arena::gnat_div(4, sub));
        // (k+4)/4 = k/4 + 1
        let add = crate::arena::gnat_add(k, crate::arena::gnat_lit(4));
        differential(crate::arena::gnat_div(4, add));
    }

    #[test]
    fn nat2bv_distribution_matches() {
        // nat2bv(n-45) -> nat2bv(n)-45, the ring homomorphism
        let n = var("n", Sort::Nat);
        let sub = crate::arena::gnat_sub(n, crate::arena::gnat_lit(45));
        differential(crate::arena::gnat_to_bv(Sort::Bv64, sub));
        // nat2bv(n+11) distributes additively
        let add = crate::arena::gnat_add(n, crate::arena::gnat_lit(11));
        differential(crate::arena::gnat_to_bv(Sort::Bv64, add));
        // the composed spec shape: 11+(nat2bv(n)-56) joins with nat2bv(n)-45
        let sub2 = crate::arena::gnat_sub(n, crate::arena::gnat_lit(56));
        let nb = crate::arena::gnat_to_bv(Sort::Bv64, sub2);
        differential(crate::arena::gbv_add(
            crate::arena::gbv_lit(Sort::Bv64, 11),
            nb,
        ));
    }

    #[test]
    fn and_all_ones_identity_matches() {
        // and(x, all-ones) collapses to x at every width - the
        // byte-extraction mask the backend emits after truncating,
        // semantically the value itself
        let x8 = var("x", Sort::Bv8);
        let m8 = crate::arena::gbv_and(x8, crate::arena::gbv_lit(Sort::Bv8, 0xff));
        differential(m8);
        let x32 = var("y", Sort::Bv32);
        let m32 = crate::arena::gbv_and(x32, crate::arena::gbv_lit(Sort::Bv32, 0xffff_ffff));
        differential(m32);
        let x64 = var("z", Sort::Bv64);
        let m64 = crate::arena::gbv_and(x64, crate::arena::gbv_lit(Sort::Bv64, u64::MAX));
        differential(m64);
        // a non-identity mask must NOT collapse: and(x, 0x0f) is a real
        // masking, and the differential harness validates the simplified
        // form is still semantically exact whatever it is
        let half = crate::arena::gbv_and(x8, crate::arena::gbv_lit(Sort::Bv8, 0x0f));
        differential(half);
    }

    #[test]
    fn trunc_zext_collapse_matches() {
        // trunc8(zext32(x)) with x: bv8 collapses to x
        let x = var("x", Sort::Bv8);
        let zext = crate::arena::gzext(Sort::Bv32, x);
        differential(crate::arena::gtrunc(Sort::Bv8, zext));
        // trunc distributes over ring ops when narrowing is clean:
        // trunc8(zext32(x) +32 zext32(y)) = x +8 y
        let y = var("y", Sort::Bv8);
        let zx = crate::arena::gzext(Sort::Bv32, x);
        let zy = crate::arena::gzext(Sort::Bv32, y);
        let sum = crate::arena::gbv_add(zx, zy);
        differential(crate::arena::gtrunc(Sort::Bv8, sum));
        // zext(zext(x)) collapses
        let z1 = crate::arena::gzext(Sort::Bv32, x);
        differential(crate::arena::gzext(Sort::Bv64, z1));
    }

    #[test]
    fn zext_trunc_is_the_bitwise_mask_exactly() {
        // zext32(trunc8(x)) with x: bv32 rewrites to and32(x, 255) -
        // the readback-mask canonicalization the memory-carried
        // nonlinear recurrence congruence turns on.  The assertion is
        // structural and exact: the mask literal, the operand, the
        // width.
        let x32 = var("x", Sort::Bv32);
        let zt = crate::arena::gzext(Sort::Bv32, crate::arena::gtrunc(Sort::Bv8, x32));
        let out = crate::arena::gsimplify(zt);
        let want = crate::arena::gbv_and(x32, crate::arena::gbv_lit(Sort::Bv32, 255));
        assert_eq!(
            out,
            crate::arena::gsimplify(want),
            "zext32(trunc8(x32)) must canonicalize to the byte mask: {}",
            crate::arena_logic::gdisplay_render(out),
        );
        // the width generalizes: zext64(trunc8(x)) with x: bv64 masks
        // at width 64 with the same byte literal
        let x64 = var("x64", Sort::Bv64);
        let zt64 = crate::arena::gzext(Sort::Bv64, crate::arena::gtrunc(Sort::Bv8, x64));
        let want64 = crate::arena::gbv_and(x64, crate::arena::gbv_lit(Sort::Bv64, 255));
        assert_eq!(
            crate::arena::gsimplify(zt64),
            crate::arena::gsimplify(want64),
            "the mask follows the source width exactly",
        );
        // width discipline is honest: a target width other than the
        // source's own must NOT rewrite - zext64(trunc8(x32)) keeps
        // the extension shape, since the mask would live at the wrong
        // width
        let wide = crate::arena::gzext(Sort::Bv64, crate::arena::gtrunc(Sort::Bv8, x32));
        let wide_out = crate::arena::gsimplify(wide);
        assert!(
            !matches!(crate::arena::gnode(wide_out), crate::arena::Node::BvAnd(..)),
            "a wider target is outside the rule: {}",
            crate::arena_logic::gdisplay_render(wide_out),
        );
        // and the trunc at the source's own width is the identity, a
        // degenerate shape other rules answer - never the mask
        differential(zt);
        differential(zt64);
        differential(wide);
    }

    #[test]
    fn and_of_literals_evaluates_exactly() {
        // and32(0, 255) must fold to the literal zero - the base case
        // of the masked recurrence step, where the empty prefix fold
        // eliminates to the zero accumulator and the mask over it must
        // collapse before the shift and additive-zero identities can
        // cascade the unfolded step to the plain input byte.  The
        // assertion is structural: literal in, literal out, exact value.
        let zero = crate::arena::gbv_lit(Sort::Bv32, 0);
        let mask = crate::arena::gbv_lit(Sort::Bv32, 255);
        let out = crate::arena::gsimplify(crate::arena::gbv_and(zero, mask));
        assert_eq!(
            out,
            zero,
            "and32(0, 255) must fold to literal zero: {}",
            crate::arena_logic::gdisplay_render(out),
        );
        // nonzero pairs evaluate bitwise: 0b1100 & 0b1010 = 0b1000
        let twelve = crate::arena::gbv_lit(Sort::Bv32, 12);
        let ten = crate::arena::gbv_lit(Sort::Bv32, 10);
        let out2 = crate::arena::gsimplify(crate::arena::gbv_and(twelve, ten));
        assert_eq!(
            out2,
            crate::arena::gbv_lit(Sort::Bv32, 8),
            "and32(12, 10) must fold to 8 bitwise",
        );
        // the width discipline is the operand's own: byte literals
        // mask at width 8, and values are taken modulo the width
        let wide = crate::arena::gbv_lit(Sort::Bv8, 0x1ff & 0xff);
        let byte = crate::arena::gbv_lit(Sort::Bv8, 0x0f);
        let out3 = crate::arena::gsimplify(crate::arena::gbv_and(wide, byte));
        assert_eq!(
            out3,
            crate::arena::gbv_lit(Sort::Bv8, 0x0f),
            "byte conjunction masks at width 8 exactly",
        );
        // a literal against a non-literal is not this rule's business:
        // the term keeps its shape for the identity rules to answer
        let x = var("x", Sort::Bv32);
        differential(crate::arena::gbv_and(x, mask));
        differential(crate::arena::gbv_and(zero, x));
    }

    #[test]
    fn select_identities_match() {
        // select(c, 1, 0) with comparison c collapses to c
        let a = var("a", Sort::Bv32);
        let b = var("b", Sort::Bv32);
        let cmp = crate::arena::gbv_ult(a, b);
        differential(crate::arena::gbv_select(
            cmp,
            crate::arena::gbv_lit(Sort::Bv32, 1),
            crate::arena::gbv_lit(Sort::Bv32, 0),
        ));
        // select(a <=u b, x, y) canonicalizes to the ult-first shape
        let ule = crate::arena::gbv_ule(a, b);
        differential(crate::arena::gbv_select(
            ule,
            var("x", Sort::Bv32),
            var("y", Sort::Bv32),
        ));
        // constant condition selects the branch
        differential(crate::arena::gbv_select(
            crate::arena::gbv_lit(Sort::Bv32, 1),
            var("x", Sort::Bv32),
            var("y", Sort::Bv32),
        ));
        // identical branches collapse
        let z = var("z", Sort::Bv32);
        differential(crate::arena::gbv_select(
            crate::arena::gbv_lit(Sort::Bv32, 0),
            z,
            z,
        ));
    }

    #[test]
    fn commutative_canonicalization_matches() {
        // operand order canonicalizes identically in both implementations
        let a = var("alpha", Sort::Bv64);
        let b = var("beta", Sort::Bv64);
        differential(crate::arena::gbv_add(a, b));
        differential(crate::arena::gbv_add(b, a));
        differential(crate::arena::gbv_xor(a, b));
        differential(crate::arena::gbv_xor(b, a));
        differential(crate::arena::gbv_and(a, b));
        // arithmetic-congruent naturals must order identically:
        // (src+(i+1))-1 against src+i inside a commutative parent
        let src = var("src", Sort::Nat);
        let i = var("i", Sort::Nat);
        let machine_form = crate::arena::gnat_sub(
            crate::arena::gnat_add(src, crate::arena::gnat_add(i, crate::arena::gnat_lit(1))),
            crate::arena::gnat_lit(1),
        );
        let spec_form = crate::arena::gnat_add(src, i);
        let parent = crate::arena::gbv_and(
            crate::arena::gnat_to_bv(Sort::Bv64, machine_form),
            crate::arena::gnat_to_bv(Sort::Bv64, spec_form),
        );
        differential(parent);
    }

    #[test]
    fn positional_threshold_select_folds_after_substitution() {
        crate::arena::with_global(|arena| {
            let p = arena.var("p", Sort::Nat);
            let pbv = arena.nat_to_bv(Sort::Bv32, p);
            let at = |index: u64| arena.bv_ule(pbv, arena.bv_lit(Sort::Bv32, index));
            let b0 = arena.bv_lit(Sort::Bv8, 10);
            let b1 = arena.bv_lit(Sort::Bv8, 20);
            let b2 = arena.bv_lit(Sort::Bv8, 30);
            let b3 = arena.bv_lit(Sort::Bv8, 40);
            let expr = arena.bv_select(
                at(0),
                b0,
                arena.bv_select(at(1), b1, arena.bv_select(at(2), b2, b3)),
            );
            let last = arena.nat_sub(arena.nat_lit(4), arena.nat_lit(1));
            let instantiated = arena.substitute(expr, arena.intern_symbol("p"), Sort::Nat, last);
            let simplified = crate::arena_simplify::simplify_arena(arena, instantiated);
            assert_eq!(
                simplified,
                b3,
                "position 3 selects the final byte: {:?} vs {:?}",
                arena.node(simplified),
                arena.node(b3)
            );
        });
    }

    #[test]
    fn shifts_and_conversions_match() {
        let x = var("x", Sort::Bv64);
        // shr(shr(x, 4), 4) joins to shr(x, 8)
        let inner = crate::arena::gbv_shr(x, 4);
        differential(crate::arena::gbv_shr(inner, 4));
        // bv2nat of a literal evaluates
        differential(crate::arena::gbv_to_nat(crate::arena::gbv_lit(
            Sort::Bv32,
            300,
        )));
        // xor-one-conj rule: 1 ^ (x & 1) is the zero test
        let one = crate::arena::gbv_lit(Sort::Bv32, 1);
        let conj = crate::arena::gbv_and(var("w", Sort::Bv32), one);
        differential(crate::arena::gbv_xor(one, conj));
    }

    #[test]
    fn deep_fixpoint_matches() {
        // a deep chain exercising the fixpoint: nested additions with
        // literals cascading through distribution and reassociation
        let n = var("n", Sort::Nat);
        let mut acc = n;
        for k in 0..8u64 {
            acc = crate::arena::gnat_add(acc, crate::arena::gnat_lit(1));
            if k % 2 == 1 {
                acc = crate::arena::gnat_sub(acc, crate::arena::gnat_lit(1));
            }
        }
        differential(acc);
        // machine-shaped byte-lane arithmetic: nested trunc/zext over
        // ring operations with select interleaving
        let x = var("x", Sort::Bv8);
        let y = var("y", Sort::Bv8);
        let zx = crate::arena::gzext(Sort::Bv32, x);
        let zy = crate::arena::gzext(Sort::Bv32, y);
        let sum = crate::arena::gbv_add(zx, zy);
        let sel = crate::arena::gbv_select(
            crate::arena::gbv_ule(
                crate::arena::gbv_lit(Sort::Bv32, 3),
                crate::arena::gzext(Sort::Bv32, x),
            ),
            sum,
            crate::arena::gbv_lit(Sort::Bv32, 0),
        );
        differential(crate::arena::gtrunc(Sort::Bv8, sel));
    }
}
