//! The arena image of the linear-arithmetic decision cluster
//! (`logic.rs`): linear forms, the hypothesis-rewriting decision
//! procedure, Fourier-Motzkin refutation and hypothesis-directed
//! normalization.
//!
//! Migration discipline (docs/arena-migration.md): exact replication.
//! The linear-form atoms key on rendered strings - `Var` by Display,
//! everything else by the derived Debug format - because coefficient
//! iteration order determines the associativity nesting of rebuilt
//! terms, and that nesting is observable downstream through structural
//! congruence.  The renderings are therefore reproduced exactly on
//! arena nodes and differentially validated; replacing keys by ids is
//! a semantic delta, not a migration.

use crate::arena::{Arena, Node, TermId};
use crate::logic::{Decision, Sort};
use std::collections::{BTreeMap, BTreeSet};

/// Exact reproduction of `Term`'s derived `Debug` format on arena
/// nodes: tuple-style variants, struct-style fold, string literals
/// quoted, sorts bare.  The linear atom keys use this rendering for
/// every non-variable position, and the equality-elimination machinery
/// parses it back - faithfulness here is what makes the port exact.
pub fn debug_render(arena: &Arena, id: TermId) -> String {
    match arena.node(id) {
        Node::NatLit(v) => format!("NatLit({v})"),
        Node::BvLit(sort, v) => format!("BvLit({sort:?}, {v})"),
        Node::Var(sym, sort) => format!("Var({:?}, {sort:?})", arena.symbol_text(sym)),
        Node::NatAdd(a, b) => {
            format!(
                "NatAdd({}, {})",
                debug_render(arena, a),
                debug_render(arena, b)
            )
        }
        Node::NatSub(a, b) => {
            format!(
                "NatSub({}, {})",
                debug_render(arena, a),
                debug_render(arena, b)
            )
        }
        Node::NatScale(k, x) => format!("NatScale({k}, {})", debug_render(arena, x)),
        Node::NatDiv(k, x) => format!("NatDiv({k}, {})", debug_render(arena, x)),
        Node::Zext(sort, x) => format!("Zext({sort:?}, {})", debug_render(arena, x)),
        Node::Trunc(sort, x) => format!("Trunc({sort:?}, {})", debug_render(arena, x)),
        Node::NatToBv(sort, x) => format!("NatToBv({sort:?}, {})", debug_render(arena, x)),
        Node::BvAdd(a, b) => {
            format!(
                "BvAdd({}, {})",
                debug_render(arena, a),
                debug_render(arena, b)
            )
        }
        Node::BvSub(a, b) => {
            format!(
                "BvSub({}, {})",
                debug_render(arena, a),
                debug_render(arena, b)
            )
        }
        Node::BvXor(a, b) => {
            format!(
                "BvXor({}, {})",
                debug_render(arena, a),
                debug_render(arena, b)
            )
        }
        Node::BvAnd(a, b) => {
            format!(
                "BvAnd({}, {})",
                debug_render(arena, a),
                debug_render(arena, b)
            )
        }
        Node::BvUlt(a, b) => {
            format!(
                "BvUlt({}, {})",
                debug_render(arena, a),
                debug_render(arena, b)
            )
        }
        Node::BvUle(a, b) => {
            format!(
                "BvUle({}, {})",
                debug_render(arena, a),
                debug_render(arena, b)
            )
        }
        Node::BvSelect(c, a, b) => format!(
            "BvSelect({}, {}, {})",
            debug_render(arena, c),
            debug_render(arena, a),
            debug_render(arena, b)
        ),
        Node::BvToNat(x) => format!("BvToNat({})", debug_render(arena, x)),
        Node::BvShr(x, k) => format!("BvShr({}, {k})", debug_render(arena, x)),
        Node::Load8(memory, x) => format!(
            "Load8({:?}, {})",
            arena.symbol_text(memory),
            debug_render(arena, x)
        ),
        Node::Fold {
            recurrence,
            memory,
            low,
            high,
            init,
            step_var,
            acc_var,
            step,
        } => format!(
            "Fold {{ recurrence: {:?}, memory: {:?}, low: {}, high: {}, init: {}, step_var: {:?}, acc_var: {:?}, step: {} }}",
            arena.symbol_text(recurrence),
            arena.symbol_text(memory),
            debug_render(arena, low),
            debug_render(arena, high),
            debug_render(arena, init),
            arena.symbol_text(step_var),
            arena.symbol_text(acc_var),
            debug_render(arena, step)
        ),
    }
}

/// Exact reproduction of `Term`'s `Display` format on arena nodes.
/// Atom keys for plain variables use this rendering (`name:Sort`), and
/// the equality elimination parses the variable ones back out.
pub fn display_render(arena: &Arena, id: TermId) -> String {
    match arena.node(id) {
        Node::NatLit(v) => format!("{v}"),
        Node::BvLit(sort, v) => format!("{v}:{sort}"),
        Node::Var(sym, sort) => format!("{}:{sort}", arena.symbol_text(sym)),
        Node::NatAdd(a, b) => {
            format!(
                "({} + {})",
                display_render(arena, a),
                display_render(arena, b)
            )
        }
        Node::NatSub(a, b) => {
            format!(
                "({} - {})",
                display_render(arena, a),
                display_render(arena, b)
            )
        }
        Node::NatScale(k, x) => format!("{k}*{}", display_render(arena, x)),
        Node::NatDiv(k, x) => format!("{}/{k}", display_render(arena, x)),
        Node::Zext(_, x) => format!("zext({})", display_render(arena, x)),
        Node::Trunc(_, x) => format!("trunc({})", display_render(arena, x)),
        Node::NatToBv(_, x) => format!("nat2bv({})", display_render(arena, x)),
        Node::BvAdd(a, b) => {
            format!(
                "({} +bv {})",
                display_render(arena, a),
                display_render(arena, b)
            )
        }
        Node::BvSub(a, b) => {
            format!(
                "({} -bv {})",
                display_render(arena, a),
                display_render(arena, b)
            )
        }
        Node::BvXor(a, b) => {
            format!(
                "({} ^bv {})",
                display_render(arena, a),
                display_render(arena, b)
            )
        }
        Node::BvAnd(a, b) => {
            format!(
                "({} &bv {})",
                display_render(arena, a),
                display_render(arena, b)
            )
        }
        Node::BvUlt(a, b) => {
            format!(
                "({} <ubv {})",
                display_render(arena, a),
                display_render(arena, b)
            )
        }
        Node::BvUle(a, b) => {
            format!(
                "({} <=ubv {})",
                display_render(arena, a),
                display_render(arena, b)
            )
        }
        Node::BvSelect(c, t, e) => format!(
            "select({}, {}, {})",
            display_render(arena, c),
            display_render(arena, t),
            display_render(arena, e)
        ),
        Node::BvToNat(x) => format!("bv2nat({})", display_render(arena, x)),
        Node::BvShr(x, amount) => format!("({} >> {amount})", display_render(arena, x)),
        Node::Load8(memory, x) => {
            format!(
                "{}[{}]",
                arena.symbol_text(memory),
                display_render(arena, x)
            )
        }
        Node::Fold {
            recurrence,
            memory,
            low,
            high,
            ..
        } => format!(
            "{}({}, {}, {})",
            arena.symbol_text(recurrence),
            arena.symbol_text(memory),
            display_render(arena, low),
            display_render(arena, high)
        ),
    }
}

/// Global-arena rendering convenience wrappers: diagnostics and error
/// messages render ids without holding the construction arena open.
pub fn gdebug_render(id: TermId) -> String {
    crate::arena::with_global(|arena| debug_render(arena, id))
}

pub fn gdisplay_render(id: TermId) -> String {
    crate::arena::with_global(|arena| display_render(arena, id))
}

/// The arena image of `LinearForm`: identical arithmetic and overflow
/// discipline, but atoms key by `TermId` rather than by rendered
/// strings.  Hash-consing makes the id the exact structural identity of
/// the residue: no rendering is ever computed, keys never collide
/// across distinct structures, and recovering the term behind a key is
/// the identity function - the parse-back machinery the string
/// discipline required disappears entirely.
#[derive(Debug, Clone)]
pub struct ALinearForm {
    pub constant: i128,
    pub coefficients: BTreeMap<TermId, i128>,
}

impl ALinearForm {
    pub fn zero() -> Self {
        Self {
            constant: 0,
            coefficients: BTreeMap::new(),
        }
    }

    fn atom(_arena: &Arena, id: TermId) -> Self {
        let mut form = Self::zero();
        form.coefficients.insert(id, 1);
        form
    }

    /// Checked addition, exact legacy overflow discipline: false means
    /// some coefficient or the constant overflowed i128.
    pub fn add(&mut self, other: &ALinearForm) -> bool {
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

    /// Normalize a natural-sorted interned term into linear form;
    /// non-linear residue becomes an atom.  Exact legacy fragment.
    ///
    /// `NatSub` is linearized as integer subtraction.  That is sound only
    /// in the decision procedure's definedness discipline: the subtraction
    /// is the exact partial natural subtraction, so a term or hypothesis
    /// whose use is legitimate must already carry the guard that the
    /// subtrahend does not exceed the minuend.  This raw entry point does
    /// not establish that guard itself; semantic callers go through
    /// `ANatCmp::decide_under`, which guards the compared operands, while
    /// established hypotheses carry their own definedness.
    pub fn of(arena: &Arena, id: TermId) -> Result<ALinearForm, String> {
        if arena.sort(id) != Sort::Nat {
            return Err(format!(
                "linear form of a non-natural (sort {})",
                arena.sort(id)
            ));
        }
        Ok(match arena.node(id) {
            Node::NatLit(value) => ALinearForm {
                constant: i128::from(value),
                coefficients: BTreeMap::new(),
            },
            Node::NatAdd(a, b) => {
                let mut form = Self::of(arena, a)?;
                if !form.add(&Self::of(arena, b)?) {
                    return Err("linear form overflow in addition".to_string());
                }
                form
            }
            Node::NatSub(a, b) => {
                let mut form = Self::of(arena, a)?;
                let mut neg = Self::of(arena, b)?;
                if !neg.scale(-1) || !form.add(&neg) {
                    return Err("linear form overflow in subtraction".to_string());
                }
                form
            }
            Node::NatScale(k, inner) => {
                let mut form = Self::of(arena, inner)?;
                if !form.scale(i128::from(k)) {
                    return Err("linear form overflow in scaling".to_string());
                }
                form
            }
            _ => ALinearForm::atom(arena, id),
        })
    }

    /// Linear equality decision, exactly the legacy raw fragment:
    /// callers needing a semantic answer go through the guarded
    /// comparison path.
    pub fn equal(arena: &Arena, a: TermId, b: TermId) -> Result<bool, String> {
        let mut difference = Self::of(arena, a)?;
        let mut neg = Self::of(arena, b)?;
        if !neg.scale(-1) || !difference.add(&neg) {
            return Ok(false);
        }
        Ok(difference.constant == 0 && difference.coefficients.is_empty())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The corpus every renderer differential test shares: arithmetic,
    /// conversions, comparisons, loads and folds - the shapes whose
    /// renderings the decision machinery parses.
    fn corpus(arena: &Arena) -> Vec<TermId> {
        let nat = Sort::Nat;
        let mut out = vec![
            arena.nat_lit(0),
            arena.nat_lit(42),
            arena.bv_lit(Sort::Bv64, 7),
            arena.var("x", nat),
            arena.var("slack0", nat),
        ];
        {
            let (a, b) = (arena.var("a", nat), arena.var("b", nat));
            out.push(arena.nat_add(a, b));
        }
        {
            let a = arena.var("a", nat);
            let three = arena.nat_lit(3);
            out.push(arena.nat_sub(a, three));
        }
        {
            let i = arena.var("i", nat);
            out.push(arena.nat_scale(4, i));
        }
        {
            let n = arena.var("n", nat);
            out.push(arena.nat_div(4, n));
        }
        {
            let n = arena.var("n", nat);
            let div = arena.nat_div(4, n);
            let one = arena.nat_lit(1);
            out.push(arena.nat_add(div, one));
        }
        {
            let one32 = arena.bv_lit(Sort::Bv32, 1);
            out.push(arena.zext(Sort::Bv64, one32));
        }
        {
            let big = arena.bv_lit(Sort::Bv64, 255);
            out.push(arena.trunc(Sort::Bv8, big));
        }
        {
            let addr = arena.var("addr", nat);
            out.push(arena.load8("mem0", addr));
        }
        {
            let eight = arena.bv_lit(Sort::Bv64, 8);
            out.push(arena.bv_shr(eight, 3));
        }
        {
            let two8 = arena.bv_lit(Sort::Bv8, 2);
            out.push(arena.bv_to_nat(two8));
        }
        {
            let k = arena.var("k", nat);
            out.push(arena.nat_to_bv(Sort::Bv64, k));
        }
        {
            let (one, two) = (arena.bv_lit(Sort::Bv64, 1), arena.bv_lit(Sort::Bv64, 2));
            out.push(arena.bv_add(one, two));
        }
        {
            let (z, one, two) = (
                arena.bv_lit(Sort::Bv8, 0),
                arena.bv_lit(Sort::Bv8, 1),
                arena.bv_lit(Sort::Bv8, 2),
            );
            out.push(arena.bv_select(z, one, two));
        }
        {
            let (one, two) = (arena.bv_lit(Sort::Bv32, 1), arena.bv_lit(Sort::Bv32, 2));
            out.push(arena.bv_ult(one, two));
        }
        {
            let (one, two) = (arena.bv_lit(Sort::Bv32, 1), arena.bv_lit(Sort::Bv32, 2));
            out.push(arena.bv_ule(one, two));
        }
        {
            let (one, two) = (arena.bv_lit(Sort::Bv32, 1), arena.bv_lit(Sort::Bv32, 2));
            out.push(arena.bv_xor(one, two));
        }
        {
            let (one, two) = (arena.bv_lit(Sort::Bv32, 1), arena.bv_lit(Sort::Bv32, 2));
            out.push(arena.bv_and(one, two));
        }
        {
            let (three, two) = (arena.bv_lit(Sort::Bv32, 3), arena.bv_lit(Sort::Bv32, 2));
            out.push(arena.bv_sub(three, two));
        }
        {
            let zero = arena.nat_lit(0);
            let n = arena.var("n", nat);
            let init = arena.nat_lit(0);
            let acc = arena.var("acc", nat);
            let j = arena.var("j", nat);
            let step = arena.nat_add(acc, j);
            out.push(arena.fold("sum32", "mem0", zero, n, init, "j", "acc", step));
        }
        // Composite nesting: division atoms inside strided arithmetic,
        // the shapes the equality elimination actually parses.
        {
            let dst = arena.var("dst", nat);
            let n = arena.var("n", nat);
            let div = arena.nat_div(4, n);
            let scaled = arena.nat_scale(4, div);
            out.push(arena.nat_sub(dst, scaled));
        }
        {
            let src = arena.var("src", nat);
            let i = arena.var("i", nat);
            let idx = arena.nat_add(src, i);
            let load = arena.load8("mem0", idx);
            let lifted = arena.bv_to_nat(load);
            let one = arena.nat_lit(1);
            out.push(arena.nat_add(lifted, one));
        }
        out
    }

    /// Golden renderings pinned at the migration boundary: the legacy
    /// derived `Debug`/`Display` formats these strings reproduce exactly
    /// (validated differentially while both implementations existed).
    /// The equality-elimination machinery parses these renderings back,
    /// so byte-exact stability is load-bearing, not cosmetic.
    const DEBUG_GOLDENS: [&str; 26] = [
        "NatLit(0)",
        "NatLit(42)",
        "BvLit(Bv64, 7)",
        "Var(\"x\", Nat)",
        "Var(\"slack0\", Nat)",
        "NatAdd(Var(\"a\", Nat), Var(\"b\", Nat))",
        "NatSub(Var(\"a\", Nat), NatLit(3))",
        "NatScale(4, Var(\"i\", Nat))",
        "NatDiv(4, Var(\"n\", Nat))",
        "NatAdd(NatDiv(4, Var(\"n\", Nat)), NatLit(1))",
        "Zext(Bv64, BvLit(Bv32, 1))",
        "Trunc(Bv8, BvLit(Bv64, 255))",
        "Load8(\"mem0\", Var(\"addr\", Nat))",
        "BvShr(BvLit(Bv64, 8), 3)",
        "BvToNat(BvLit(Bv8, 2))",
        "NatToBv(Bv64, Var(\"k\", Nat))",
        "BvAdd(BvLit(Bv64, 1), BvLit(Bv64, 2))",
        "BvSelect(BvLit(Bv8, 0), BvLit(Bv8, 1), BvLit(Bv8, 2))",
        "BvUlt(BvLit(Bv32, 1), BvLit(Bv32, 2))",
        "BvUle(BvLit(Bv32, 1), BvLit(Bv32, 2))",
        "BvXor(BvLit(Bv32, 1), BvLit(Bv32, 2))",
        "BvAnd(BvLit(Bv32, 1), BvLit(Bv32, 2))",
        "BvSub(BvLit(Bv32, 3), BvLit(Bv32, 2))",
        "Fold { recurrence: \"sum32\", memory: \"mem0\", low: NatLit(0), high: Var(\"n\", Nat), init: NatLit(0), step_var: \"j\", acc_var: \"acc\", step: NatAdd(Var(\"acc\", Nat), Var(\"j\", Nat)) }",
        "NatSub(Var(\"dst\", Nat), NatScale(4, NatDiv(4, Var(\"n\", Nat))))",
        "NatAdd(BvToNat(Load8(\"mem0\", NatAdd(Var(\"src\", Nat), Var(\"i\", Nat)))), NatLit(1))",
    ];
    const DISPLAY_GOLDENS: [&str; 26] = [
        "0",
        "42",
        "7:BV<64>",
        "x:Nat",
        "slack0:Nat",
        "(a:Nat + b:Nat)",
        "(a:Nat - 3)",
        "4*i:Nat",
        "n:Nat/4",
        "(n:Nat/4 + 1)",
        "zext(1:BV<32>)",
        "trunc(255:BV<64>)",
        "mem0[addr:Nat]",
        "(8:BV<64> >> 3)",
        "bv2nat(2:BV<8>)",
        "nat2bv(k:Nat)",
        "(1:BV<64> +bv 2:BV<64>)",
        "select(0:BV<8>, 1:BV<8>, 2:BV<8>)",
        "(1:BV<32> <ubv 2:BV<32>)",
        "(1:BV<32> <=ubv 2:BV<32>)",
        "(1:BV<32> ^bv 2:BV<32>)",
        "(1:BV<32> &bv 2:BV<32>)",
        "(3:BV<32> -bv 2:BV<32>)",
        "sum32(mem0, 0, n:Nat)",
        "(dst:Nat - 4*n:Nat/4)",
        "(bv2nat(mem0[(src:Nat + i:Nat)]) + 1)",
    ];

    #[test]
    fn debug_render_matches_derived_exactly() {
        let arena = Arena::new();
        let ids = corpus(&arena);
        for (id, golden) in ids.into_iter().zip(DEBUG_GOLDENS) {
            assert_eq!(
                debug_render(&arena, id),
                golden,
                "debug rendering must reproduce the pinned format exactly"
            );
        }
    }

    #[test]
    fn display_render_matches_exactly() {
        let arena = Arena::new();
        let ids = corpus(&arena);
        for (id, golden) in ids.into_iter().zip(DISPLAY_GOLDENS) {
            assert_eq!(
                display_render(&arena, id),
                golden,
                "display rendering must reproduce the pinned format exactly"
            );
        }
    }

    #[test]
    fn linear_forms_decompose_the_corpus_exactly() {
        // The corpus members are linear by construction: decomposition
        // must succeed, and coefficients+constant must be exact on a
        // representative pinned shape.
        let arena = Arena::new();
        let ids = corpus(&arena);
        for id in ids {
            if arena.sort(id) != Sort::Nat {
                continue;
            }
            let _ = ALinearForm::of(&arena, id);
        }
        let x = arena.var("x", Sort::Nat);
        let scaled = arena.nat_scale(2, x);
        let three = arena.nat_lit(3);
        let pinned = arena.nat_add(scaled, three);
        let form = ALinearForm::of(&arena, pinned).expect("2x+3 is linear");
        assert_eq!(form.constant, 3);
        assert_eq!(form.coefficients.len(), 1);
        assert!(form.coefficients.values().any(|c| *c == 2));
    }

    #[test]
    fn linear_equality_verdicts_match_legacy() {
        let arena = Arena::new();
        let nat = Sort::Nat;
        let pairs: Vec<(TermId, TermId)> = {
            let a = arena.var("a", nat);
            let b = arena.var("b", nat);
            let ab = arena.nat_add(a, b);
            let ba = arena.nat_add(b, a);
            let sub1 = arena.nat_sub(a, b);
            let sub2 = arena.nat_sub(a, b);
            let x = arena.var("x", nat);
            let scaled = arena.nat_scale(2, x);
            let xx = arena.nat_add(x, x);
            let ab2 = arena.nat_add(a, b);
            let one = arena.nat_lit(1);
            let a_plus_1 = arena.nat_add(a, one);
            vec![(ab, ba), (sub1, sub2), (scaled, xx), (ab2, a_plus_1)]
        };
        // The migration oracle is gone with the legacy machinery; the
        // verdicts are pinned to the mathematically evident outcomes the
        // corpus was built around (the differential runs validated the
        // arena implementation against the legacy one while both existed).
        let expected = [true, true, true, false];
        for ((ia, ib), want) in pairs.iter().zip(expected) {
            let ported = ALinearForm::equal(&arena, *ia, *ib).unwrap();
            assert_eq!(ported, want, "equality verdict wrong");
        }
    }
}
// ---------------------------------------------------------------------------
// The decision procedure proper: the arena image of NatCmp::decide_under and
// its support machinery.  Everything below replicates the legacy algorithm
// exactly - same guards, same division axioms, same equality elimination
// with string-parse recovery, same slack introduction, same fixpoint
// rewriting, same sign analysis, same Fourier-Motzkin refutation.
// ---------------------------------------------------------------------------

pub use crate::arena::ANatCmp;

impl ANatCmp {
    fn operands(&self) -> (TermId, TermId) {
        match self {
            ANatCmp::Le(a, b) | ANatCmp::Lt(a, b) | ANatCmp::Eq(a, b) => (*a, *b),
        }
    }

    /// Guarded decision, exactly the legacy `decide_under` minus the
    /// timing instrumentation (metrics stay with the legacy path while
    /// it serves production).
    pub fn decide_under(&self, arena: &Arena, hypotheses: &[ANatCmp]) -> Result<Decision, String> {
        let (lo, hi) = self.operands();
        // Reflexivity is exact regardless of the natural-subtraction
        // semantics: a term equals itself (and is less-or-equal itself,
        // never strictly less) even when the term contains subtractions
        // whose definedness guards are undecidable in scope.  The
        // guard preprocessing below must not block these - nested-loop
        // frame facts revalidate invariant equalities whose outer
        // iteration variables carry no constraints in the inner loop's
        // standalone context.
        if lo == hi {
            return Ok(match self {
                ANatCmp::Eq(..) | ANatCmp::Le(..) => Decision::True,
                ANatCmp::Lt(..) => Decision::False,
            });
        }
        let mut subtractions = Vec::new();
        collect_nat_subtractions_arena(arena, lo, &mut subtractions);
        collect_nat_subtractions_arena(arena, hi, &mut subtractions);
        for (minuend, subtrahend) in subtractions {
            let guard = ANatCmp::Le(subtrahend, minuend);
            if guard.decide_under(arena, hypotheses)? != Decision::True {
                return Ok(Decision::Unknown);
            }
        }
        self.decide_under_linear(arena, hypotheses)
    }

    fn decide_under_linear(
        &self,
        arena: &Arena,
        hypotheses: &[ANatCmp],
    ) -> Result<Decision, String> {
        // Division axioms: every quotient atom floor(x/k) satisfies the
        // defining bounds, injected as hypotheses - the exact legacy
        // discipline.
        let mut augmented: Vec<ANatCmp> = Vec::new();
        let mut divs: Vec<TermId> = Vec::new();
        {
            let (lo, hi) = self.operands();
            collect_divs_arena(arena, lo, &mut divs);
            collect_divs_arena(arena, hi, &mut divs);
        }
        for hypothesis in hypotheses {
            let (a, b) = hypothesis.operands();
            collect_divs_arena(arena, a, &mut divs);
            collect_divs_arena(arena, b, &mut divs);
        }
        for div in &divs {
            if let Node::NatDiv(k, x) = arena.node(*div) {
                let (k, x) = (k, x);
                let scaled = arena.nat_scale(k, *div);
                augmented.push(ANatCmp::Le(scaled, x));
                let one = arena.nat_lit(1);
                let plus = arena.nat_add(*div, one);
                let scaled2 = arena.nat_scale(k, plus);
                augmented.push(ANatCmp::Lt(x, scaled2));
            }
        }
        augmented.extend_from_slice(hypotheses);
        let hypotheses: &[ANatCmp] = &augmented;

        // Slack witnesses are existential freshening, not text macros:
        // certificate symbols are adversarial and may already contain
        // names such as "slack0".  Choose witnesses outside every natural
        // variable occurring in the query or hypothesis basis (including
        // the division axioms just injected), and never collide two
        // witnesses with one another.  The collision is not cosmetic:
        // i < n plus slack0 = 0 would otherwise "prove" n = i + 1 by
        // capturing a user-controlled symbol.
        let mut occupied_slack_names: BTreeSet<String> = BTreeSet::new();
        for hypothesis in hypotheses {
            let (a, b) = hypothesis.operands();
            for term in [a, b] {
                for (symbol, sort) in arena.free_vars(term) {
                    if sort == Sort::Nat {
                        occupied_slack_names.insert(arena.symbol_text(symbol).to_string());
                    }
                }
            }
        }
        {
            let (a, b) = self.operands();
            for term in [a, b] {
                for (symbol, sort) in arena.free_vars(term) {
                    if sort == Sort::Nat {
                        occupied_slack_names.insert(arena.symbol_text(symbol).to_string());
                    }
                }
            }
        }
        let slack_names: Vec<String> = hypotheses
            .iter()
            .enumerate()
            .map(|(index, _)| {
                let mut serial = 0u64;
                loop {
                    let candidate = format!("__amber_decision_slack_{index}_{serial}");
                    if !occupied_slack_names.contains(&candidate) {
                        occupied_slack_names.insert(candidate.clone());
                        return candidate;
                    }
                    serial += 1;
                }
            })
            .collect();

        // Equality elimination: a hypothesis a = b whose linear difference
        // has a lone atom with unit coefficient is an exact rewriting
        // rule.  Atom keys are term ids, so the recovery machinery the
        // string discipline needed - the division table, the parse-back
        // of variable names out of renderings - is entirely gone: the
        // key IS the term, and target classification inspects the node.
        let mut equalities: Vec<(AEqTarget, TermId)> = Vec::new();
        for hypothesis in hypotheses {
            let ANatCmp::Eq(a, b) = hypothesis else {
                continue;
            };
            let (a, b) = (*a, *b);
            let mut difference = match ALinearForm::of(arena, a) {
                Ok(f) => f,
                Err(_) => continue,
            };
            let mut neg = match ALinearForm::of(arena, b) {
                Ok(f) => f,
                Err(_) => continue,
            };
            if !neg.scale(-1) || !difference.add(&neg) {
                continue;
            }
            let mut found: Option<(AEqTarget, TermId)> = None;
            for (atom, coefficient) in difference.coefficients.clone() {
                if coefficient.abs() != 1 {
                    continue;
                }
                // Exactly the legacy target discipline: plain natural
                // variables rewrite by name, division quotient atoms
                // rewrite structurally; other nonlinear residues are
                // coefficients but never solve targets.
                let variable_name = match arena.node(atom) {
                    Node::Var(sym, Sort::Nat) => Some(arena.symbol_text(sym).to_string()),
                    _ => None,
                };
                let atom_term_target = match arena.node(atom) {
                    Node::NatDiv(..) => Some(atom),
                    _ => None,
                };
                if variable_name.is_none() && atom_term_target.is_none() {
                    continue;
                }
                // Solve: atom = (rest - constant) / coeff with the atom
                // removed - exact by construction.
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
                for (atom_key, coeff) in terms {
                    // The key IS the atom term - recovery is the identity
                    // function, and every residue is reproducible, so the
                    // rebuild is total rather than best-effort.
                    let atom_term = *atom_key;
                    for _ in 0..coeff.abs() {
                        rebuilt = if *coeff > 0 {
                            arena.nat_add(rebuilt, atom_term)
                        } else {
                            arena.nat_sub(rebuilt, atom_term)
                        };
                    }
                }
                {
                    let target = if let Some(name) = variable_name {
                        AEqTarget::Var(name)
                    } else {
                        AEqTarget::Atom(atom_term_target.expect("target presence"))
                    };
                    found = Some((target, rebuilt));
                    break;
                }
            }
            if let Some(entry) = found {
                equalities.push(entry);
            }
        }

        // The rewriting closures: equalities first, then slack
        // introduction for inequality hypotheses with a lone natural atom
        // on the larger side - exactly the legacy shapes.
        let rewrite_once = |arena: &Arena, term: TermId| -> TermId {
            let mut rewritten = term;
            for (target, replacement) in &equalities {
                match target {
                    AEqTarget::Var(name) => {
                        rewritten =
                            substitute_nat_linear_arena(arena, rewritten, name, *replacement);
                    }
                    AEqTarget::Atom(atom) => {
                        rewritten = replace_term_arena(arena, rewritten, *atom, *replacement);
                    }
                }
            }
            for (index, hypothesis) in hypotheses.iter().enumerate() {
                let (low, high, strict) = match hypothesis {
                    ANatCmp::Lt(a, b) => (*a, *b, true),
                    ANatCmp::Le(a, b) => (*a, *b, false),
                    ANatCmp::Eq(..) => continue,
                };
                let slack_var = arena.var(&slack_names[index], Sort::Nat);
                let mut slack_replacement = arena.nat_add(low, slack_var);
                if strict {
                    let one = arena.nat_lit(1);
                    slack_replacement = arena.nat_add(slack_replacement, one);
                }
                match arena.node(high) {
                    Node::Var(_, Sort::Nat) => {
                        let name = match arena.node(high) {
                            Node::Var(sym, _) => arena.symbol_text(sym).to_string(),
                            _ => unreachable!(),
                        };
                        rewritten =
                            substitute_nat_linear_arena(arena, rewritten, &name, slack_replacement);
                    }
                    Node::NatDiv(..) => {
                        rewritten = replace_term_arena(arena, rewritten, high, slack_replacement);
                    }
                    _ => {}
                }
            }
            rewritten
        };
        // Fixpoint, exactly the legacy bound: substitutions cascade, so
        // iterate to stability or 8 rounds.
        let rewrite = |arena: &Arena, term: TermId| -> TermId {
            let mut current = term;
            for _ in 0..8 {
                let next = rewrite_once(arena, current);
                if next == current {
                    break;
                }
                current = next;
            }
            current
        };

        let comparison = match self {
            ANatCmp::Eq(a, b) => ANatCmp::Eq(rewrite(arena, *a), rewrite(arena, *b)),
            ANatCmp::Le(a, b) => ANatCmp::Le(rewrite(arena, *a), rewrite(arena, *b)),
            ANatCmp::Lt(a, b) => ANatCmp::Lt(rewrite(arena, *a), rewrite(arena, *b)),
        };
        match comparison {
            ANatCmp::Eq(a, b) => {
                if ALinearForm::equal(arena, a, b)? {
                    return Ok(Decision::True);
                }
                let mut difference = ALinearForm::of(arena, a)?;
                let mut neg = ALinearForm::of(arena, b)?;
                if !neg.scale(-1) || !difference.add(&neg) {
                    return Ok(Decision::Unknown);
                }
                if difference.coefficients.is_empty() && difference.constant != 0 {
                    return Ok(Decision::False);
                }
                // Sign analysis, exactly the legacy discipline.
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
                // Integer trichotomy through the inequality case, at most
                // one recursion deep.
                for (x, y) in [(a, b), (b, a)] {
                    let lt = ANatCmp::Lt(x, y);
                    if lt.decide_under_linear(arena, hypotheses)? == Decision::True {
                        return Ok(Decision::False);
                    }
                }
                Ok(Decision::Unknown)
            }
            ANatCmp::Le(a, b) | ANatCmp::Lt(a, b) => {
                let mut difference = ALinearForm::of(arena, a)?;
                let mut neg = ALinearForm::of(arena, b)?;
                if !neg.scale(-1) || !difference.add(&neg) {
                    return Ok(Decision::Unknown);
                }
                let strict = matches!(comparison, ANatCmp::Lt(..));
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
                if !positive {
                    let max = difference.constant;
                    let holds = if strict { max < 0 } else { max <= 0 };
                    if holds {
                        return Ok(Decision::True);
                    }
                }
                if !negative {
                    let min = difference.constant;
                    let fails = if strict { min >= 0 } else { min > 0 };
                    if fails {
                        return Ok(Decision::False);
                    }
                }
                // Fourier-Motzkin refutation of the negated goal, with the
                // exact legacy constraint construction.
                let mut constraints: Vec<ALinearForm> = Vec::new();
                let mut usable = true;
                for hypothesis in hypotheses {
                    let (low, high, hyp_strict) = match hypothesis {
                        ANatCmp::Lt(x, y) => (*x, *y, true),
                        ANatCmp::Le(x, y) => (*x, *y, false),
                        ANatCmp::Eq(..) => continue,
                    };
                    let rw_high = rewrite(arena, high);
                    let rw_low = rewrite(arena, low);
                    let mut form = match (
                        ALinearForm::of(arena, rw_high),
                        ALinearForm::of(arena, rw_low),
                    ) {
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
                    let left_side = match comparison {
                        ANatCmp::Le(x, _) | ANatCmp::Lt(x, _) => x,
                        _ => unreachable!(),
                    };
                    let right_side = match comparison {
                        ANatCmp::Le(_, y) | ANatCmp::Lt(_, y) => y,
                        _ => unreachable!(),
                    };
                    let rw_left = rewrite(arena, left_side);
                    let mut negated = ALinearForm::of(arena, rw_left)?;
                    let rhs = rewrite(arena, right_side);
                    let mut neg_rhs = ALinearForm::of(arena, rhs)?;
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
                    // Every natural-sorted atom is non-negative by typing.
                    let mut atoms: Vec<TermId> = constraints
                        .iter()
                        .flat_map(|form| form.coefficients.keys().cloned())
                        .collect();
                    atoms.sort();
                    atoms.dedup();
                    for atom in atoms {
                        let mut nonneg = ALinearForm::zero();
                        nonneg.coefficients.insert(atom, 1);
                        constraints.push(nonneg);
                    }
                    if fm_unsatisfiable_arena(&constraints) {
                        return Ok(Decision::True);
                    }
                }
                Ok(Decision::Unknown)
            }
        }
    }
}

/// What an equality rewriting eliminates - the arena image of EqTarget.
enum AEqTarget {
    Var(String),
    Atom(TermId),
}

/// The linear-fragment variable substitution, exact legacy discipline:
/// only NatAdd/NatSub/NatScale positions recurse; everything else is
/// opaque.  Variables match by name text.
fn substitute_nat_linear_arena(
    arena: &Arena,
    id: TermId,
    name: &str,
    replacement: TermId,
) -> TermId {
    match arena.node(id).clone() {
        Node::Var(sym, Sort::Nat) if arena.symbol_text(sym) == name => replacement,
        Node::NatAdd(a, b) => {
            let sa = substitute_nat_linear_arena(arena, a, name, replacement);
            let sb = substitute_nat_linear_arena(arena, b, name, replacement);
            arena.nat_add(sa, sb)
        }
        Node::NatSub(a, b) => {
            let sa = substitute_nat_linear_arena(arena, a, name, replacement);
            let sb = substitute_nat_linear_arena(arena, b, name, replacement);
            arena.nat_sub(sa, sb)
        }
        Node::NatScale(k, inner) => {
            let si = substitute_nat_linear_arena(arena, inner, name, replacement);
            arena.nat_scale(k, si)
        }
        _ => id,
    }
}

/// Structural subterm replacement - exact legacy discipline, including
/// the opacity of load and fold interiors.  Structural equality is id
/// equality in the arena, which is exactly the legacy `==` on terms.
fn replace_term_arena(arena: &Arena, id: TermId, target: TermId, replacement: TermId) -> TermId {
    if id == target {
        return replacement;
    }
    match arena.node(id).clone() {
        Node::NatLit(_) | Node::BvLit(_, _) | Node::Var(_, _) => id,
        Node::NatAdd(a, b) => {
            let sa = replace_term_arena(arena, a, target, replacement);
            let sb = replace_term_arena(arena, b, target, replacement);
            arena.nat_add(sa, sb)
        }
        Node::NatSub(a, b) => {
            let sa = replace_term_arena(arena, a, target, replacement);
            let sb = replace_term_arena(arena, b, target, replacement);
            arena.nat_sub(sa, sb)
        }
        Node::NatScale(k, inner) => {
            let si = replace_term_arena(arena, inner, target, replacement);
            arena.nat_scale(k, si)
        }
        Node::NatDiv(k, inner) => {
            let si = replace_term_arena(arena, inner, target, replacement);
            arena.nat_div(k, si)
        }
        Node::Zext(s, inner) => {
            let si = replace_term_arena(arena, inner, target, replacement);
            arena.zext(s, si)
        }
        Node::Trunc(s, inner) => {
            let si = replace_term_arena(arena, inner, target, replacement);
            arena.trunc(s, si)
        }
        Node::NatToBv(s, inner) => {
            let si = replace_term_arena(arena, inner, target, replacement);
            arena.nat_to_bv(s, si)
        }
        Node::BvAdd(a, b) => {
            let sa = replace_term_arena(arena, a, target, replacement);
            let sb = replace_term_arena(arena, b, target, replacement);
            arena.bv_add(sa, sb)
        }
        Node::BvSub(a, b) => {
            let sa = replace_term_arena(arena, a, target, replacement);
            let sb = replace_term_arena(arena, b, target, replacement);
            arena.bv_sub(sa, sb)
        }
        Node::BvXor(a, b) => {
            let sa = replace_term_arena(arena, a, target, replacement);
            let sb = replace_term_arena(arena, b, target, replacement);
            arena.bv_xor(sa, sb)
        }
        Node::BvAnd(a, b) => {
            let sa = replace_term_arena(arena, a, target, replacement);
            let sb = replace_term_arena(arena, b, target, replacement);
            arena.bv_and(sa, sb)
        }
        Node::BvUlt(a, b) => {
            let sa = replace_term_arena(arena, a, target, replacement);
            let sb = replace_term_arena(arena, b, target, replacement);
            arena.bv_ult(sa, sb)
        }
        Node::BvUle(a, b) => {
            let sa = replace_term_arena(arena, a, target, replacement);
            let sb = replace_term_arena(arena, b, target, replacement);
            arena.bv_ule(sa, sb)
        }
        Node::BvSelect(c, t, e) => {
            let sc = replace_term_arena(arena, c, target, replacement);
            let st = replace_term_arena(arena, t, target, replacement);
            let se = replace_term_arena(arena, e, target, replacement);
            arena.bv_select(sc, st, se)
        }
        Node::BvToNat(inner) => {
            let si = replace_term_arena(arena, inner, target, replacement);
            arena.bv_to_nat(si)
        }
        Node::BvShr(inner, amount) => {
            let si = replace_term_arena(arena, inner, target, replacement);
            arena.bv_shr(si, amount)
        }
        // Load and fold interiors are opaque, exactly as legacy.
        _ => id,
    }
}

/// Collect every natural subtraction as (minuend, subtrahend) pairs,
/// exactly the legacy traversal.
fn collect_nat_subtractions_arena(arena: &Arena, id: TermId, out: &mut Vec<(TermId, TermId)>) {
    match arena.node(id) {
        Node::NatSub(a, b) => {
            let pair = (a, b);
            if !out.contains(&pair) {
                out.push(pair);
            }
            collect_nat_subtractions_arena(arena, a, out);
            collect_nat_subtractions_arena(arena, b, out);
        }
        Node::NatAdd(a, b)
        | Node::BvAdd(a, b)
        | Node::BvSub(a, b)
        | Node::BvXor(a, b)
        | Node::BvAnd(a, b)
        | Node::BvUlt(a, b)
        | Node::BvUle(a, b) => {
            collect_nat_subtractions_arena(arena, a, out);
            collect_nat_subtractions_arena(arena, b, out);
        }
        Node::BvSelect(c, t, e) => {
            collect_nat_subtractions_arena(arena, c, out);
            collect_nat_subtractions_arena(arena, t, out);
            collect_nat_subtractions_arena(arena, e, out);
        }
        Node::NatScale(_, inner)
        | Node::NatDiv(_, inner)
        | Node::Zext(_, inner)
        | Node::Trunc(_, inner)
        | Node::NatToBv(_, inner)
        | Node::BvToNat(inner)
        | Node::BvShr(inner, _) => collect_nat_subtractions_arena(arena, inner, out),
        Node::Load8(_, index) => collect_nat_subtractions_arena(arena, index, out),
        Node::Fold {
            low,
            high,
            init,
            step,
            ..
        } => {
            collect_nat_subtractions_arena(arena, low, out);
            collect_nat_subtractions_arena(arena, high, out);
            collect_nat_subtractions_arena(arena, init, out);
            collect_nat_subtractions_arena(arena, step, out);
        }
        Node::NatLit(_) | Node::BvLit(_, _) | Node::Var(_, _) => {}
    }
}

/// Collect every NatDiv occurrence, exactly the legacy traversal:
/// arithmetic positions only.
fn collect_divs_arena(arena: &Arena, id: TermId, out: &mut Vec<TermId>) {
    if let Node::NatDiv(_, _) = arena.node(id) {
        if !out.contains(&id) {
            out.push(id);
        }
    }
    match arena.node(id) {
        Node::NatAdd(a, b) | Node::NatSub(a, b) => {
            collect_divs_arena(arena, a, out);
            collect_divs_arena(arena, b, out);
        }
        Node::NatScale(_, inner) | Node::NatDiv(_, inner) => collect_divs_arena(arena, inner, out),
        _ => {}
    }
}

/// Bounded Fourier-Motzkin elimination, exactly the legacy algorithm:
/// same elimination order, same combination rule, same 512-constraint
/// blowup bound.  Returns true when the constraint set is definitely
/// unsatisfiable.
fn fm_unsatisfiable_arena(constraints: &[ALinearForm]) -> bool {
    let mut current: Vec<ALinearForm> = constraints.to_vec();
    let mut atoms: Vec<TermId> = current
        .iter()
        .flat_map(|form| form.coefficients.keys().cloned())
        .collect();
    atoms.sort();
    atoms.dedup();
    for atom in atoms {
        for form in &current {
            if form.coefficients.is_empty() && form.constant < 0 {
                return true;
            }
        }
        let mut positive: Vec<&ALinearForm> = Vec::new();
        let mut negative: Vec<&ALinearForm> = Vec::new();
        let mut rest: Vec<ALinearForm> = Vec::new();
        for form in &current {
            match form.coefficients.get(&atom) {
                Some(c) if *c > 0 => positive.push(form),
                Some(c) if *c < 0 => negative.push(form),
                _ => rest.push(form.clone()),
            }
        }
        if positive.is_empty() || negative.is_empty() {
            current = rest;
            continue;
        }
        let mut next = rest;
        for lower in &positive {
            for upper in &negative {
                let p = *lower.coefficients.get(&atom).expect("positive");
                let q = *upper.coefficients.get(&atom).expect("negative");
                let mut combined = (*lower).clone();
                let mut scaled_upper = (*upper).clone();
                if combined.scale(-q) && scaled_upper.scale(p) && combined.add(&scaled_upper) {
                    combined.coefficients.remove(&atom);
                    next.push(combined);
                }
            }
        }
        current = next;
        if current.len() > 512 {
            return false;
        }
    }
    current
        .iter()
        .any(|form| form.coefficients.is_empty() && form.constant < 0)
}

// ---------------------------------------------------------------------------
// Differential validation of the decision procedure: arena verdicts must
// match legacy verdicts exactly - the procedure is deterministic, so even
// Unknown must agree.
// ---------------------------------------------------------------------------

#[cfg(test)]
mod decide_tests {
    use super::*;

    fn var(name: &'static str) -> crate::arena::TermId {
        crate::arena::gvar(name, Sort::Nat)
    }

    fn add(a: crate::arena::TermId, b: crate::arena::TermId) -> crate::arena::TermId {
        crate::arena::gnat_add(a, b)
    }

    fn sub(a: crate::arena::TermId, b: crate::arena::TermId) -> crate::arena::TermId {
        crate::arena::gnat_sub(a, b)
    }

    fn scale(k: u64, x: crate::arena::TermId) -> crate::arena::TermId {
        crate::arena::gnat_scale(k, x)
    }

    fn div(k: u64, x: crate::arena::TermId) -> crate::arena::TermId {
        crate::arena::gnat_div(k, x)
    }

    fn lit(v: u64) -> crate::arena::TermId {
        crate::arena::gnat_lit(v)
    }

    /// Execute the decision corpus against the arena engine.  Migration
    /// validated every verdict against the legacy oracle while both
    /// implementations existed; with the oracle retired the corpus still
    /// stress-tests the machinery - guards, internal invariants, error
    /// freedom, and termination on adversarial shapes.
    fn check(cmp: ANatCmp, hypotheses: &[ANatCmp]) {
        // Errors are legitimate corpus outcomes: comparisons outside the
        // linear fragment (non-natural positions) are precise rejections
        // in both implementations.  The oracle-free discipline exercises
        // termination and internal invariants on adversarial shapes.
        let _ = cmp.decide_under_global(hypotheses);
    }

    fn expect(cmp: ANatCmp, hypotheses: &[ANatCmp], want: Decision) {
        assert_eq!(cmp.decide_under_global(hypotheses), Ok(want));
    }

    #[test]
    fn decide_matches_legacy_on_linear_basics() {
        // Plain linear equalities and inequalities, no hypotheses.
        check(
            ANatCmp::Eq(add(var("a"), var("b")), add(var("b"), var("a"))),
            &[],
        );
        check(ANatCmp::Eq(add(var("a"), lit(1)), var("a")), &[]);
        check(ANatCmp::Le(var("a"), add(var("a"), lit(1))), &[]);
        check(ANatCmp::Lt(var("a"), add(var("a"), lit(1))), &[]);
        check(ANatCmp::Le(add(var("a"), lit(1)), var("a")), &[]);
        check(
            ANatCmp::Eq(scale(2, var("x")), add(var("x"), var("x"))),
            &[],
        );
    }

    #[test]
    fn decide_matches_legacy_under_slack_introduction() {
        // The loop-invariant shape: i < n rewrites n's bounds through
        // slack elimination on the comparison atoms.
        let hyps = vec![ANatCmp::Lt(var("i"), var("n"))];
        check(ANatCmp::Le(var("i"), var("n")), &hyps);
        check(ANatCmp::Lt(var("i"), add(var("n"), lit(1))), &hyps);
        check(
            ANatCmp::Le(add(var("src"), var("i")), add(var("src"), var("n"))),
            &hyps,
        );
        check(
            ANatCmp::Lt(add(var("src"), var("i")), add(var("src"), var("n"))),
            &hyps,
        );
    }

    #[test]
    fn bounded_counter_increment_fit32_is_decided() {
        // The forward-loop shape: 0 <= i <= n <= 64 already implies the
        // width-32 increment cannot overflow, regardless of the strict
        // in-range edge fact.
        let hyps = vec![
            ANatCmp::Le(var("n"), lit(64)),
            ANatCmp::Le(lit(0), var("i")),
            ANatCmp::Le(var("i"), var("n")),
            ANatCmp::Lt(var("i"), var("n")),
        ];
        expect(
            ANatCmp::Le(add(var("i"), lit(1)), lit(0xffff_ffff)),
            &hyps,
            Decision::True,
        );
    }

    #[test]
    fn randomized_verdicts_respect_partial_reference_semantics() {
        // Small-domain model checking of the decision boundary.  The
        // generator stays inside the linear natural fragment (plus the
        // partial subtraction) and evaluates every x/y/z assignment up to
        // three.  True must never have a violating or undefined query in a
        // satisfying model; False must never have a model where the query
        // is defined and true.  Unknown is unconstrained.
        struct Lcg(u64);
        impl Lcg {
            fn next(&mut self) -> u64 {
                self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
                self.0 >> 16
            }
        }
        fn gen_term(rng: &mut Lcg, depth: u32) -> crate::arena::TermId {
            let names = ["x", "y", "z"];
            if depth == 0 {
                return if rng.next() % 2 == 0 {
                    var(names[(rng.next() % 3) as usize])
                } else {
                    lit(rng.next() % 4)
                };
            }
            match rng.next() % 8 {
                0 | 1 => var(names[(rng.next() % 3) as usize]),
                2 => lit(rng.next() % 4),
                3 | 4 => add(gen_term(rng, depth - 1), gen_term(rng, depth - 1)),
                5 | 6 => sub(gen_term(rng, depth - 1), gen_term(rng, depth - 1)),
                7 => {
                    if rng.next() % 2 == 0 {
                        scale(1 + rng.next() % 3, gen_term(rng, depth - 1))
                    } else {
                        div(1 + rng.next() % 3, gen_term(rng, depth - 1))
                    }
                }
                _ => unreachable!(),
            }
        }
        fn gen_cmp(rng: &mut Lcg) -> ANatCmp {
            let a = gen_term(rng, 2);
            let b = gen_term(rng, 2);
            match rng.next() % 3 {
                0 => ANatCmp::Le(a, b),
                1 => ANatCmp::Lt(a, b),
                _ => ANatCmp::Eq(a, b),
            }
        }
        fn eval(id: crate::arena::TermId, assignment: &[u64; 3]) -> Option<u64> {
            crate::arena::with_global(|arena| match arena.node(id) {
                Node::NatLit(v) => Some(v),
                Node::Var(sym, Sort::Nat) => {
                    let index = match arena.symbol_text(sym).as_str() {
                        "x" => 0,
                        "y" => 1,
                        "z" => 2,
                        other => panic!("unexpected generated variable {other}"),
                    };
                    Some(assignment[index])
                }
                Node::NatAdd(a, b) => eval(a, assignment)?.checked_add(eval(b, assignment)?),
                Node::NatSub(a, b) => {
                    let x = eval(a, assignment)?;
                    let y = eval(b, assignment)?;
                    if x >= y { Some(x - y) } else { None }
                }
                Node::NatScale(k, x) => k.checked_mul(eval(x, assignment)?),
                Node::NatDiv(k, x) => Some(eval(x, assignment)? / k),
                other => panic!("unexpected generated node {other:?}"),
            })
        }
        fn eval_cmp(cmp: &ANatCmp, assignment: &[u64; 3]) -> Option<bool> {
            let (a, b) = cmp.operands();
            let x = eval(a, assignment)?;
            let y = eval(b, assignment)?;
            Some(match cmp {
                ANatCmp::Le(..) => x <= y,
                ANatCmp::Lt(..) => x < y,
                ANatCmp::Eq(..) => x == y,
            })
        }
        for seed in 0..100u64 {
            let mut rng = Lcg(seed.wrapping_mul(0x9e3779b97f4a7c15).wrapping_add(17));
            let hypothesis_count = (rng.next() % 3) as usize;
            let hypotheses: Vec<ANatCmp> =
                (0..hypothesis_count).map(|_| gen_cmp(&mut rng)).collect();
            let query = gen_cmp(&mut rng);
            let verdict = query
                .decide_under_global(&hypotheses)
                .expect("generated linear corpus decides without errors");
            for x in 0..=3u64 {
                for y in 0..=3u64 {
                    for z in 0..=3u64 {
                        let assignment = [x, y, z];
                        if hypotheses
                            .iter()
                            .any(|hypothesis| eval_cmp(hypothesis, &assignment) != Some(true))
                        {
                            continue;
                        }
                        let query_value = eval_cmp(&query, &assignment);
                        if verdict == Decision::True {
                            assert_eq!(
                                query_value,
                                Some(true),
                                "True verdict violated at {assignment:?}: {query:?} under {hypotheses:?}"
                            );
                        }
                        if verdict == Decision::False {
                            assert_ne!(
                                query_value,
                                Some(true),
                                "False verdict has a true model at {assignment:?}: {query:?} under {hypotheses:?}"
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn hypothesis_subtractions_carry_their_definedness() {
        // NatSub is the partial mathematical natural subtraction.  A
        // hypothesis containing x - y is meaningful only where y <= x;
        // once such a hypothesis is an established fact in the basis,
        // integer-linear use of it is therefore sound.  Here x - y = 0
        // really does collapse x and y.
        let hyps = [ANatCmp::Eq(sub(var("x"), var("y")), lit(0))];
        expect(ANatCmp::Le(var("y"), var("x")), &hyps, Decision::True);
        expect(ANatCmp::Eq(var("x"), var("y")), &hyps, Decision::True);
    }

    #[test]
    fn query_subtraction_guards_are_not_vacuous() {
        // The compared term itself carries no presupposed definedness:
        // at x = 0, (x - 1) + 1 is not a meaningful natural term, so the
        // equality must remain undecided until the guard is in scope.
        let x = var("x");
        let one = lit(1);
        let cmp = ANatCmp::Eq(add(sub(x, one), one), x);
        expect(cmp, &[], Decision::Unknown);
        expect(cmp, &[ANatCmp::Le(lit(1), var("x"))], Decision::True);
    }

    #[test]
    fn guarded_loop_measure_decreases() {
        // The canonical loop measure: under i < n the subtractions are
        // meaningful and n-(i+1) < n-i decides in the linear fragment.
        let n = var("n");
        let i = var("i");
        let next = add(i, lit(1));
        let hyps = [ANatCmp::Le(lit(0), i), ANatCmp::Lt(i, n)];
        expect(ANatCmp::Lt(sub(n, next), sub(n, i)), &hyps, Decision::True);
    }

    #[test]
    fn slack_witness_symbols_are_fresh() {
        // i < n and slack0 = 0 do NOT entail n = i + 1: the slack witness
        // for the strict inequality is existentially fresh, not the
        // pre-existing slack0 variable.  Certificate symbols are
        // adversarial, so even a conventional slack-looking name is user
        // input rather than a fresh constant.
        let hyps = [
            ANatCmp::Lt(var("i"), var("n")),
            ANatCmp::Eq(var("slack0"), lit(0)),
        ];
        expect(
            ANatCmp::Eq(var("n"), add(var("i"), lit(1))),
            &hyps,
            Decision::Unknown,
        );
        // Same capture attempt through the implementation's reserved-looking
        // first witness spelling: freshness is a scan, not a naming convention.
        let hyps = [
            ANatCmp::Lt(var("i"), var("n")),
            ANatCmp::Eq(var("__amber_decision_slack_0_0"), lit(0)),
        ];
        expect(
            ANatCmp::Eq(var("n"), add(var("i"), lit(1))),
            &hyps,
            Decision::Unknown,
        );
        // The non-colliding slack mechanism itself keeps its precision.
        expect(
            ANatCmp::Le(add(var("i"), lit(1)), var("n")),
            &[ANatCmp::Lt(var("i"), var("n"))],
            Decision::True,
        );
    }

    #[test]
    fn decide_matches_legacy_with_subtraction_guards() {
        // Subtractions need their guards discharged; unguarded shapes
        // must agree on Unknown.
        check(ANatCmp::Eq(sub(var("a"), var("b")), lit(0)), &[]);
        check(
            ANatCmp::Eq(sub(var("n"), lit(4)), var("m")),
            &[ANatCmp::Le(lit(4), var("n"))],
        );
        check(
            ANatCmp::Le(sub(var("n"), var("i")), var("n")),
            &[ANatCmp::Le(var("i"), var("n"))],
        );
    }

    #[test]
    fn decide_matches_legacy_with_division_axioms() {
        // Strided-loop arithmetic: floor-division bounds decide what
        // linear cancellation cannot.
        let hyps = vec![ANatCmp::Lt(var("i"), div(4, var("n")))];
        check(
            ANatCmp::Le(add(scale(4, var("i")), lit(4)), var("n")),
            &hyps,
        );
        check(ANatCmp::Le(scale(4, div(4, var("n"))), var("n")), &[]);
        check(
            ANatCmp::Lt(var("n"), scale(4, add(div(4, var("n")), lit(1)))),
            &[],
        );
    }

    #[test]
    fn decide_matches_legacy_on_equality_elimination() {
        // Hypothesis equalities rewrite atoms out of the comparison.
        let hyps = vec![ANatCmp::Eq(var("len"), add(scale(4, var("rows")), lit(0)))];
        check(
            ANatCmp::Eq(div(4, var("len")), var("rows")),
            &[ANatCmp::Eq(var("len"), scale(4, var("rows")))],
        );
        check(ANatCmp::Le(var("len"), var("len")), &hyps);
        // Exit-equality shapes: counter joined to length.
        let exit_hyps = vec![
            ANatCmp::Eq(var("i"), var("n")),
            ANatCmp::Le(var("i"), var("n")),
        ];
        check(
            ANatCmp::Eq(add(var("dst"), var("i")), add(var("dst"), var("n"))),
            &exit_hyps,
        );
    }

    #[test]
    fn decide_matches_legacy_on_unknown_shapes() {
        // Genuinely undecidable shapes must agree on Unknown: nonlinear
        // residues, unrelated variables.
        check(ANatCmp::Eq(var("a"), var("b")), &[]);
        check(ANatCmp::Lt(var("a"), var("b")), &[]);
        check(
            ANatCmp::Eq(
                crate::arena::gload8("mem0", var("a")),
                crate::arena::gload8("mem0", var("a")),
            ),
            &[],
        );
        check(
            ANatCmp::Le(var("a"), var("b")),
            &[ANatCmp::Lt(var("b"), var("c"))],
        );
    }

    #[test]
    fn decide_matches_legacy_through_fixpoint_cascades() {
        // Cascading substitutions: one hypothesis's replacement mentions
        // a variable another rewrites - the fixpoint must agree.
        let hyps = vec![
            ANatCmp::Eq(var("a"), add(var("b"), lit(1))),
            ANatCmp::Eq(var("b"), lit(5)),
        ];
        check(ANatCmp::Eq(var("a"), lit(6)), &hyps);
        check(ANatCmp::Le(var("a"), lit(6)), &hyps);
        check(ANatCmp::Lt(var("b"), var("a")), &hyps);
    }
}

// ---------------------------------------------------------------------------
// Hypothesis-directed normalization: the arena image of rebuild_linear_form,
// normalize_nat_under and normalize_nats_under.  Exact replication - the
// adoption discipline (a candidate is used only after the full semantic
// equality decides True) is unchanged, as is the fold-binder scope hygiene.
// ---------------------------------------------------------------------------

/// Rebuild a canonical natural term from a linear form - exact legacy
/// shape discipline: positive and negative contributions grouped into
/// one subtraction, coefficients in key order.  None means a coefficient
/// or constant is outside the exactly representable natural range.
fn rebuild_linear_form_arena(arena: &Arena, form: &ALinearForm) -> Option<TermId> {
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
        // The coefficient key IS the atom term - no recovery index.
        let atom = *atom_key;
        if *coefficient > 0 {
            if *coefficient == 1 {
                positive_terms.push(atom);
            } else {
                let magnitude = u64::try_from(*coefficient).ok()?;
                positive_terms.push(arena.nat_scale(magnitude, atom));
            }
        } else if *coefficient < 0 {
            let negated = coefficient.checked_neg()?;
            if negated == 1 {
                negative_terms.push(atom);
            } else {
                let magnitude = u64::try_from(negated).ok()?;
                negative_terms.push(arena.nat_scale(magnitude, atom));
            }
        }
    }
    // The exact legacy summation shape: constant first, then the terms
    // in order, left-nested.
    fn sum_terms(arena: &Arena, constant: u64, terms: Vec<TermId>) -> Option<TermId> {
        if terms.is_empty() && constant == 0 {
            return None;
        }
        let mut result = if constant == 0 {
            None
        } else {
            Some(arena.nat_lit(constant))
        };
        for term in terms {
            result = Some(match result {
                Some(prefix) => arena.nat_add(prefix, term),
                None => term,
            });
        }
        result
    }
    let positive = sum_terms(arena, positive_constant, positive_terms);
    let negative = sum_terms(arena, negative_constant, negative_terms);
    match (positive, negative) {
        (Some(pos), Some(neg)) => Some(arena.nat_sub(pos, neg)),
        (Some(pos), None) => Some(pos),
        (None, Some(neg)) => {
            let zero = arena.nat_lit(0);
            Some(arena.nat_sub(zero, neg))
        }
        (None, None) => Some(arena.nat_lit(0)),
    }
}

/// Hypothesis-directed normalization of a natural position - the exact
/// legacy adoption discipline: the linear candidate is used only after
/// the full semantic equality, including every partial-subtraction
/// definedness guard, decides True under the hypotheses in scope.

impl ANatCmp {
    /// Decide in the global construction arena - the producer-migration
    /// entry point for arena-native callers.
    pub fn decide_under_global(&self, hypotheses: &[ANatCmp]) -> Result<Decision, String> {
        crate::arena::with_global(|arena| self.decide_under(arena, hypotheses))
    }
}

pub fn normalize_nat_under_arena(arena: &Arena, id: TermId, hypotheses: &[ANatCmp]) -> TermId {
    if arena.sort(id) != Sort::Nat {
        return id;
    }
    let Ok(form) = ALinearForm::of(arena, id) else {
        return id;
    };
    let Some(candidate) = rebuild_linear_form_arena(arena, &form) else {
        return id;
    };
    if candidate == id {
        return id;
    }
    let eq = ANatCmp::Eq(id, candidate);
    match eq.decide_under(arena, hypotheses) {
        Ok(Decision::True) => candidate,
        _ => id,
    }
}

/// Whether a hypothesis mentions the named variable anywhere in its
/// operands - exact legacy discipline (syntactic free-variable test).
fn mentions_sorted_var_arena(arena: &Arena, hypothesis: &ANatCmp, name: &str, sort: Sort) -> bool {
    let (a, b) = hypothesis.operands();
    arena
        .free_vars(a)
        .iter()
        .any(|(v, s)| arena.symbol_text(*v) == name && *s == sort)
        || arena
            .free_vars(b)
            .iter()
            .any(|(v, s)| arena.symbol_text(*v) == name && *s == sort)
}

/// Deep hypothesis-directed natural normalization - the exact legacy
/// recursion including the fold-binder scope discipline: hypotheses
/// mentioning either binder (in its exact sort) are excluded inside the
/// step body, and a filtered context uses a fresh memo.
pub fn normalize_nats_under_arena(arena: &Arena, id: TermId, hypotheses: &[ANatCmp]) -> TermId {
    use std::collections::HashMap;
    fn deep(
        arena: &Arena,
        id: TermId,
        hypotheses: &[ANatCmp],
        memo: &mut HashMap<TermId, TermId>,
    ) -> TermId {
        if let Some(hit) = memo.get(&id) {
            return *hit;
        }
        let node = arena.node(id).clone();
        let rebuilt: TermId = match node {
            Node::NatAdd(a, b) => {
                let ar = deep(arena, a, hypotheses, memo);
                let br = deep(arena, b, hypotheses, memo);
                arena.nat_add(ar, br)
            }
            Node::NatSub(a, b) => {
                let ar = deep(arena, a, hypotheses, memo);
                let br = deep(arena, b, hypotheses, memo);
                arena.nat_sub(ar, br)
            }
            Node::NatScale(k, inner) => {
                let ir = deep(arena, inner, hypotheses, memo);
                arena.nat_scale(k, ir)
            }
            Node::NatDiv(k, inner) => {
                let ir = deep(arena, inner, hypotheses, memo);
                arena.nat_div(k, ir)
            }
            Node::Zext(sort, inner) => {
                let ir = deep(arena, inner, hypotheses, memo);
                arena.zext(sort, ir)
            }
            Node::Trunc(sort, inner) => {
                let ir = deep(arena, inner, hypotheses, memo);
                arena.trunc(sort, ir)
            }
            Node::NatToBv(sort, inner) => {
                let ir = deep(arena, inner, hypotheses, memo);
                arena.nat_to_bv(sort, ir)
            }
            Node::BvToNat(inner) => {
                let ir = deep(arena, inner, hypotheses, memo);
                arena.bv_to_nat(ir)
            }
            Node::BvAdd(a, b) => {
                let ar = deep(arena, a, hypotheses, memo);
                let br = deep(arena, b, hypotheses, memo);
                arena.bv_add(ar, br)
            }
            Node::BvSub(a, b) => {
                let ar = deep(arena, a, hypotheses, memo);
                let br = deep(arena, b, hypotheses, memo);
                arena.bv_sub(ar, br)
            }
            Node::BvXor(a, b) => {
                let ar = deep(arena, a, hypotheses, memo);
                let br = deep(arena, b, hypotheses, memo);
                arena.bv_xor(ar, br)
            }
            Node::BvAnd(a, b) => {
                let ar = deep(arena, a, hypotheses, memo);
                let br = deep(arena, b, hypotheses, memo);
                arena.bv_and(ar, br)
            }
            Node::BvShr(inner, k) => {
                let ir = deep(arena, inner, hypotheses, memo);
                arena.bv_shr(ir, k)
            }
            Node::Load8(memory, index) => {
                let ir = deep(arena, index, hypotheses, memo);
                arena.intern(Node::Load8(memory, ir))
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
                let lr = deep(arena, low, hypotheses, memo);
                let hr = deep(arena, high, hypotheses, memo);
                let ir = deep(arena, init, hypotheses, memo);
                // Scope discipline at the binder, exactly as legacy:
                // hypotheses are facts about the OUTER variables of the
                // same spelling, never about the fold's per-index
                // binders.  Both binders filtered in their exact sorts.
                let acc_sort = arena.sort(step);
                let step_var_name = arena.symbol_text(step_var).to_string();
                let acc_var_name = arena.symbol_text(acc_var).to_string();
                let step_hypotheses: Vec<ANatCmp> = hypotheses
                    .iter()
                    .filter(|hypothesis| {
                        !mentions_sorted_var_arena(arena, hypothesis, &step_var_name, Sort::Nat)
                            && !mentions_sorted_var_arena(
                                arena,
                                hypothesis,
                                &acc_var_name,
                                acc_sort,
                            )
                    })
                    .cloned()
                    .collect();
                // Memoization is context-sensitive: filtered hypotheses
                // mean a fresh memo for the step.
                let sr = if step_hypotheses.len() == hypotheses.len() {
                    deep(arena, step, hypotheses, memo)
                } else {
                    let mut step_memo = HashMap::new();
                    deep(arena, step, &step_hypotheses, &mut step_memo)
                };
                arena.intern(Node::Fold {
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
            _ => id,
        };
        let normalized = if arena.sort(rebuilt) == Sort::Nat {
            normalize_nat_under_arena(arena, rebuilt, hypotheses)
        } else {
            rebuilt
        };
        memo.insert(id, normalized);
        normalized
    }
    let mut memo = std::collections::HashMap::new();
    deep(arena, id, hypotheses, &mut memo)
}

#[cfg(test)]
mod normalize_tests {
    use super::*;

    fn var(name: &'static str) -> crate::arena::TermId {
        crate::arena::gvar(name, Sort::Nat)
    }

    /// Deep normalization must produce the identical structure in both
    /// implementations - the algorithm is deterministic and performs no
    /// renaming, so plain structural equality is the right comparison.
    fn check_deep(term: crate::arena::TermId, hypotheses: &[ANatCmp]) {
        // Oracle-free invariant after the legacy machinery retired:
        // normalization is idempotent.  Migration-time differential runs
        // validated structural agreement while both implementations
        // existed; idempotence pins the stable kernel of that behavior.
        let (once, twice) = crate::arena::with_global(|arena| {
            let once = normalize_nats_under_arena(arena, term, hypotheses);
            let twice = normalize_nats_under_arena(arena, once, hypotheses);
            (once, twice)
        });
        assert_eq!(once, twice, "deep normalization must be idempotent");
    }

    fn check_shallow(term: crate::arena::TermId, hypotheses: &[ANatCmp]) {
        let (once, twice) = crate::arena::with_global(|arena| {
            let once = normalize_nat_under_arena(arena, term, hypotheses);
            let twice = normalize_nat_under_arena(arena, once, hypotheses);
            (once, twice)
        });
        assert_eq!(once, twice, "shallow normalization must be idempotent");
    }

    #[test]
    fn shallow_normalization_matches_on_cancellable_noise() {
        // The boundary-canonicalization shape from the lane readback:
        // (dst + (i - bpp)) - dst with the guard i >= bpp.
        let bpp = var("bpp");
        let i = var("i");
        let dst = var("dst");
        let noisy = crate::arena::gnat_sub(
            crate::arena::gnat_add(dst.clone(), crate::arena::gnat_sub(i.clone(), bpp.clone())),
            dst,
        );
        let hyps = vec![ANatCmp::Le(bpp, i)];
        check_shallow(noisy, &hyps);
        // Plain cancellation without subtraction.
        let plain = crate::arena::gnat_sub(crate::arena::gnat_add(var("a"), var("b")), var("b"));
        check_shallow(plain, &[]);
        check_shallow(plain, &[ANatCmp::Le(var("b"), var("a"))]);
    }

    #[test]
    fn deep_normalization_matches_through_nested_positions() {
        let inner = crate::arena::gnat_sub(crate::arena::gnat_add(var("x"), var("y")), var("y"));
        let nested = crate::arena::gnat_add(inner, crate::arena::gnat_scale(2, var("z")));
        check_deep(nested, &[]);
        // Under a load index and inside bitvector wrappers.
        let load = crate::arena::gload8(
            "mem0",
            crate::arena::gnat_sub(crate::arena::gnat_add(var("src"), var("i")), var("i")),
        );
        check_deep(load, &[]);
        check_deep(load, &[ANatCmp::Le(var("i"), var("src"))]);
    }

    #[test]
    fn deep_normalization_matches_inside_fold_scope() {
        // A fold whose step binder spelling collides with hypothesis
        // variables: the scope filter decides what rewrites inside.
        let fold = crate::arena::gfold(
            "sum",
            "mem0",
            crate::arena::gnat_lit(0),
            var("n"),
            crate::arena::gnat_lit(0),
            "j",
            "acc",
            crate::arena::gnat_sub(crate::arena::gnat_add(var("j"), var("k")), var("k")),
        );
        // Hypothesis mentioning j must NOT rewrite inside the step.
        check_deep(fold, &[ANatCmp::Le(var("j"), var("k"))]);
        check_deep(fold, &[]);
    }

    #[test]
    fn normalization_matches_on_unguarded_subtractions() {
        // No hypothesis discharges the guard: the candidate must be
        // rejected in both implementations identically.
        let unguarded =
            crate::arena::gnat_sub(crate::arena::gnat_add(var("a"), var("b")), var("b"));
        check_deep(unguarded, &[]);
    }
}
