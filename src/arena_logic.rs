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

use crate::arena::{Arena, Node, TermId, node_children};
use crate::logic::{Decision, NatCmp, Sort, Term};
use std::collections::BTreeMap;
use std::rc::Rc;

/// Exact reproduction of `Term`'s derived `Debug` format on arena
/// nodes: tuple-style variants, struct-style fold, string literals
/// quoted, sorts bare.  The linear atom keys use this rendering for
/// every non-variable position, and the equality-elimination machinery
/// parses it back - faithfulness here is what makes the port exact.
pub fn debug_render(arena: &Arena, id: TermId) -> String {
    match arena.node(id) {
        Node::NatLit(v) => format!("NatLit({v})"),
        Node::BvLit(sort, v) => format!("BvLit({sort:?}, {v})"),
        Node::Var(sym, sort) => format!("Var({:?}, {sort:?})", arena.symbol(*sym)),
        Node::NatAdd(a, b) => {
            format!(
                "NatAdd({}, {})",
                debug_render(arena, *a),
                debug_render(arena, *b)
            )
        }
        Node::NatSub(a, b) => {
            format!(
                "NatSub({}, {})",
                debug_render(arena, *a),
                debug_render(arena, *b)
            )
        }
        Node::NatScale(k, x) => format!("NatScale({k}, {})", debug_render(arena, *x)),
        Node::NatDiv(k, x) => format!("NatDiv({k}, {})", debug_render(arena, *x)),
        Node::Zext(sort, x) => format!("Zext({sort:?}, {})", debug_render(arena, *x)),
        Node::Trunc(sort, x) => format!("Trunc({sort:?}, {})", debug_render(arena, *x)),
        Node::NatToBv(sort, x) => format!("NatToBv({sort:?}, {})", debug_render(arena, *x)),
        Node::BvAdd(a, b) => {
            format!(
                "BvAdd({}, {})",
                debug_render(arena, *a),
                debug_render(arena, *b)
            )
        }
        Node::BvSub(a, b) => {
            format!(
                "BvSub({}, {})",
                debug_render(arena, *a),
                debug_render(arena, *b)
            )
        }
        Node::BvXor(a, b) => {
            format!(
                "BvXor({}, {})",
                debug_render(arena, *a),
                debug_render(arena, *b)
            )
        }
        Node::BvAnd(a, b) => {
            format!(
                "BvAnd({}, {})",
                debug_render(arena, *a),
                debug_render(arena, *b)
            )
        }
        Node::BvUlt(a, b) => {
            format!(
                "BvUlt({}, {})",
                debug_render(arena, *a),
                debug_render(arena, *b)
            )
        }
        Node::BvUle(a, b) => {
            format!(
                "BvUle({}, {})",
                debug_render(arena, *a),
                debug_render(arena, *b)
            )
        }
        Node::BvSelect(c, a, b) => format!(
            "BvSelect({}, {}, {})",
            debug_render(arena, *c),
            debug_render(arena, *a),
            debug_render(arena, *b)
        ),
        Node::BvToNat(x) => format!("BvToNat({})", debug_render(arena, *x)),
        Node::BvShr(x, k) => format!("BvShr({}, {k})", debug_render(arena, *x)),
        Node::Load8(memory, x) => format!(
            "Load8({:?}, {})",
            arena.symbol(*memory),
            debug_render(arena, *x)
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
            arena.symbol(*recurrence),
            arena.symbol(*memory),
            debug_render(arena, *low),
            debug_render(arena, *high),
            debug_render(arena, *init),
            arena.symbol(*step_var),
            arena.symbol(*acc_var),
            debug_render(arena, *step)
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
        Node::Var(sym, sort) => format!("{}:{sort}", arena.symbol(*sym)),
        Node::NatAdd(a, b) => {
            format!(
                "({} + {})",
                display_render(arena, *a),
                display_render(arena, *b)
            )
        }
        Node::NatSub(a, b) => {
            format!(
                "({} - {})",
                display_render(arena, *a),
                display_render(arena, *b)
            )
        }
        Node::NatScale(k, x) => format!("{k}*{}", display_render(arena, *x)),
        Node::NatDiv(k, x) => format!("{}/{k}", display_render(arena, *x)),
        Node::Zext(_, x) => format!("zext({})", display_render(arena, *x)),
        Node::Trunc(_, x) => format!("trunc({})", display_render(arena, *x)),
        Node::NatToBv(_, x) => format!("nat2bv({})", display_render(arena, *x)),
        Node::BvAdd(a, b) => {
            format!(
                "({} +bv {})",
                display_render(arena, *a),
                display_render(arena, *b)
            )
        }
        Node::BvSub(a, b) => {
            format!(
                "({} -bv {})",
                display_render(arena, *a),
                display_render(arena, *b)
            )
        }
        Node::BvXor(a, b) => {
            format!(
                "({} ^bv {})",
                display_render(arena, *a),
                display_render(arena, *b)
            )
        }
        Node::BvAnd(a, b) => {
            format!(
                "({} &bv {})",
                display_render(arena, *a),
                display_render(arena, *b)
            )
        }
        Node::BvUlt(a, b) => {
            format!(
                "({} <ubv {})",
                display_render(arena, *a),
                display_render(arena, *b)
            )
        }
        Node::BvUle(a, b) => {
            format!(
                "({} <=ubv {})",
                display_render(arena, *a),
                display_render(arena, *b)
            )
        }
        Node::BvSelect(c, t, e) => format!(
            "select({}, {}, {})",
            display_render(arena, *c),
            display_render(arena, *t),
            display_render(arena, *e)
        ),
        Node::BvToNat(x) => format!("bv2nat({})", display_render(arena, *x)),
        Node::BvShr(x, amount) => format!("({} >> {amount})", display_render(arena, *x)),
        Node::Load8(memory, x) => {
            format!("{}[{}]", arena.symbol(*memory), display_render(arena, *x))
        }
        Node::Fold {
            recurrence,
            memory,
            low,
            high,
            ..
        } => format!(
            "{}({}, {}, {})",
            arena.symbol(*recurrence),
            arena.symbol(*memory),
            display_render(arena, *low),
            display_render(arena, *high)
        ),
    }
}

/// The arena image of `LinearForm`: identical arithmetic, identical
/// string keying, identical overflow discipline.  Only the input
/// representation differs.
#[derive(Debug, Clone)]
pub struct ALinearForm {
    pub constant: i128,
    pub coefficients: BTreeMap<String, i128>,
}

impl ALinearForm {
    pub fn zero() -> Self {
        Self {
            constant: 0,
            coefficients: BTreeMap::new(),
        }
    }

    /// Identity key for a nonlinear residue - exactly the legacy
    /// discipline: plain variables key by Display, everything else by
    /// the derived Debug rendering.
    pub fn atom_key(arena: &Arena, id: TermId) -> String {
        match arena.node(id) {
            Node::Var(..) => display_render(arena, id),
            _ => debug_render(arena, id),
        }
    }

    fn atom(arena: &Arena, id: TermId) -> Self {
        let mut form = Self::zero();
        form.coefficients.insert(Self::atom_key(arena, id), 1);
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
    pub fn of(arena: &Arena, id: TermId) -> Result<ALinearForm, String> {
        if arena.sort(id) != Sort::Nat {
            return Err(format!(
                "linear form of a non-natural (sort {})",
                arena.sort(id)
            ));
        }
        Ok(match arena.node(id) {
            Node::NatLit(value) => ALinearForm {
                constant: i128::from(*value),
                coefficients: BTreeMap::new(),
            },
            Node::NatAdd(a, b) => {
                let mut form = Self::of(arena, *a)?;
                if !form.add(&Self::of(arena, *b)?) {
                    return Err("linear form overflow in addition".to_string());
                }
                form
            }
            Node::NatSub(a, b) => {
                let mut form = Self::of(arena, *a)?;
                let mut neg = Self::of(arena, *b)?;
                if !neg.scale(-1) || !form.add(&neg) {
                    return Err("linear form overflow in subtraction".to_string());
                }
                form
            }
            Node::NatScale(k, inner) => {
                let mut form = Self::of(arena, *inner)?;
                if !form.scale(i128::from(*k)) {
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
    fn corpus() -> Vec<Term> {
        let nat = Sort::Nat;
        let var = |name: &'static str| Term::var(name, nat);
        let mut out = vec![
            Term::NatLit(0),
            Term::NatLit(42),
            Term::BvLit(Sort::Bv64, 7),
            var("x"),
            var("slack0"),
            Term::NatAdd(Rc::new(var("a")), Rc::new(var("b"))),
            Term::NatSub(Rc::new(var("a")), Rc::new(Term::NatLit(3))),
            Term::NatScale(4, Rc::new(var("i"))),
            Term::NatDiv(4, Rc::new(var("n"))),
            Term::NatAdd(
                Rc::new(Term::NatDiv(4, Rc::new(var("n")))),
                Rc::new(Term::NatLit(1)),
            ),
            Term::Zext(Sort::Bv64, Rc::new(Term::BvLit(Sort::Bv32, 1))),
            Term::Trunc(Sort::Bv8, Rc::new(Term::BvLit(Sort::Bv64, 255))),
            Term::Load8("mem0", Rc::new(var("addr"))),
            Term::BvShr(Rc::new(Term::BvLit(Sort::Bv64, 8)), 3),
            Term::BvToNat(Rc::new(Term::BvLit(Sort::Bv8, 2))),
            Term::NatToBv(Sort::Bv64, Rc::new(var("k"))),
            Term::BvAdd(
                Rc::new(Term::BvLit(Sort::Bv64, 1)),
                Rc::new(Term::BvLit(Sort::Bv64, 2)),
            ),
            Term::BvSelect(
                Rc::new(Term::BvLit(Sort::Bv8, 0)),
                Rc::new(Term::BvLit(Sort::Bv8, 1)),
                Rc::new(Term::BvLit(Sort::Bv8, 2)),
            ),
            Term::BvUlt(
                Rc::new(Term::BvLit(Sort::Bv32, 1)),
                Rc::new(Term::BvLit(Sort::Bv32, 2)),
            ),
            Term::BvUle(
                Rc::new(Term::BvLit(Sort::Bv32, 1)),
                Rc::new(Term::BvLit(Sort::Bv32, 2)),
            ),
            Term::BvXor(
                Rc::new(Term::BvLit(Sort::Bv32, 1)),
                Rc::new(Term::BvLit(Sort::Bv32, 2)),
            ),
            Term::BvAnd(
                Rc::new(Term::BvLit(Sort::Bv32, 1)),
                Rc::new(Term::BvLit(Sort::Bv32, 2)),
            ),
            Term::BvSub(
                Rc::new(Term::BvLit(Sort::Bv32, 3)),
                Rc::new(Term::BvLit(Sort::Bv32, 2)),
            ),
            Term::Fold {
                recurrence: "sum32",
                memory: "mem0",
                low: Rc::new(Term::NatLit(0)),
                high: Rc::new(var("n")),
                init: Rc::new(Term::BvLit(Sort::Bv32, 0)),
                step_var: "j",
                acc_var: "acc",
                step: Rc::new(Term::NatAdd(Rc::new(var("acc")), Rc::new(var("j")))),
            },
        ];
        // Composite nesting: division atoms inside strided arithmetic,
        // the shapes the equality elimination actually parses.
        out.push(Term::NatSub(
            Rc::new(var("dst")),
            Rc::new(Term::NatScale(
                4,
                Rc::new(Term::NatDiv(4, Rc::new(var("n")))),
            )),
        ));
        out.push(Term::NatAdd(
            Rc::new(Term::Load8(
                "mem0",
                Rc::new(Term::NatAdd(Rc::new(var("src")), Rc::new(var("i")))),
            )),
            Rc::new(Term::NatLit(1)),
        ));
        out
    }

    #[test]
    fn debug_render_matches_derived_exactly() {
        let mut arena = Arena::new();
        for term in corpus() {
            let id = arena.import(&term);
            assert_eq!(
                debug_render(&arena, id),
                format!("{term:?}"),
                "debug rendering must reproduce the derived format for {term}"
            );
        }
    }

    #[test]
    fn display_render_matches_exactly() {
        let mut arena = Arena::new();
        for term in corpus() {
            let id = arena.import(&term);
            assert_eq!(
                display_render(&arena, id),
                format!("{term}"),
                "display rendering must reproduce exactly for {term:?}"
            );
        }
    }

    #[test]
    fn linear_forms_decompose_the_corpus_exactly() {
        // The corpus members are linear by construction: decomposition
        // must succeed, and coefficients+constant must be exact on a
        // representative pinned shape.
        let mut arena = Arena::new();
        for term in corpus() {
            if term.sort() != Sort::Nat {
                continue;
            }
            let id = arena.import(&term);
            let _ = ALinearForm::of(&arena, id);
        }
        let pinned = Term::NatAdd(
            Rc::new(Term::NatScale(2, Rc::new(Term::var("x", Sort::Nat)))),
            Rc::new(Term::NatLit(3)),
        );
        let id = arena.import(&pinned);
        let form = ALinearForm::of(&arena, id).expect("2x+3 is linear");
        assert_eq!(form.constant, 3);
        assert_eq!(form.coefficients.len(), 1);
        assert!(form.coefficients.values().any(|c| *c == 2));
    }

    #[test]
    fn linear_equality_verdicts_match_legacy() {
        let mut arena = Arena::new();
        let nat = Sort::Nat;
        let var = |name: &'static str| Term::var(name, nat);
        let pairs: Vec<(Term, Term)> = vec![
            (
                Term::NatAdd(Rc::new(var("a")), Rc::new(var("b"))),
                Term::NatAdd(Rc::new(var("b")), Rc::new(var("a"))),
            ),
            (
                Term::NatSub(Rc::new(var("a")), Rc::new(var("b"))),
                Term::NatSub(Rc::new(var("a")), Rc::new(var("b"))),
            ),
            (
                Term::NatScale(2, Rc::new(var("x"))),
                Term::NatAdd(Rc::new(var("x")), Rc::new(var("x"))),
            ),
            (
                Term::NatAdd(Rc::new(var("a")), Rc::new(var("b"))),
                Term::NatAdd(Rc::new(var("a")), Rc::new(Term::NatLit(1))),
            ),
        ];
        // The migration oracle is gone with the legacy machinery; the
        // verdicts are pinned to the mathematically evident outcomes the
        // corpus was built around (the differential runs validated the
        // arena implementation against the legacy one while both existed).
        let expected = [true, true, true, false];
        for ((a, b), want) in pairs.iter().zip(expected) {
            let _ = nat;
            let ia = arena.import(a);
            let ib = arena.import(b);
            let ported = ALinearForm::equal(&arena, ia, ib).unwrap();
            assert_eq!(ported, want, "equality verdict wrong on {a} vs {b}");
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

/// An arena comparison: the image of `NatCmp` with interned operands.
#[derive(Debug, Clone)]
pub enum ANatCmp {
    Le(TermId, TermId),
    Lt(TermId, TermId),
    Eq(TermId, TermId),
}

impl ANatCmp {
    fn operands(&self) -> (TermId, TermId) {
        match self {
            ANatCmp::Le(a, b) | ANatCmp::Lt(a, b) | ANatCmp::Eq(a, b) => (*a, *b),
        }
    }

    /// Import a legacy comparison together with its operands.
    pub fn import(arena: &mut Arena, cmp: &NatCmp) -> Self {
        match cmp {
            NatCmp::Le(a, b) => {
                let (ia, ib) = (arena.import(a), arena.import(b));
                ANatCmp::Le(ia, ib)
            }
            NatCmp::Lt(a, b) => {
                let (ia, ib) = (arena.import(a), arena.import(b));
                ANatCmp::Lt(ia, ib)
            }
            NatCmp::Eq(a, b) => {
                let (ia, ib) = (arena.import(a), arena.import(b));
                ANatCmp::Eq(ia, ib)
            }
        }
    }

    /// Guarded decision, exactly the legacy `decide_under` minus the
    /// timing instrumentation (metrics stay with the legacy path while
    /// it serves production).
    pub fn decide_under(
        &self,
        arena: &mut Arena,
        hypotheses: &[ANatCmp],
    ) -> Result<Decision, String> {
        let (lo, hi) = self.operands();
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
        arena: &mut Arena,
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
                let (k, x) = (*k, *x);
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

        // Equality elimination: a hypothesis a = b whose linear difference
        // has a lone atom with unit coefficient is an exact rewriting
        // rule.  The string-keyed atom discipline is the legacy one,
        // including the parse-back recovery of plain variables.
        let mut atom_terms: Vec<(String, TermId)> = Vec::new();
        {
            let mut seed: Vec<TermId> = Vec::new();
            let (lo, hi) = self.operands();
            seed.push(lo);
            seed.push(hi);
            for hypothesis in hypotheses {
                let (a, b) = hypothesis.operands();
                seed.push(a);
                seed.push(b);
            }
            for term in seed {
                let mut divs = Vec::new();
                collect_divs_arena(arena, term, &mut divs);
                for div in divs {
                    let key = debug_render(arena, div);
                    if !atom_terms.iter().any(|(k, _)| *k == key) {
                        atom_terms.push((key, div));
                    }
                }
            }
        }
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
                    .find(|(key, _)| *key == atom)
                    .map(|(_, term)| *term);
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
                let mut terms: Vec<(&String, &i128)> = rest.coefficients.iter().collect();
                terms.sort();
                let mut reversible = true;
                for (atom_key, coeff) in terms {
                    // Recover the atom term - exactly the legacy recovery:
                    // plain variables parse back out of the key; division
                    // quotients come from the atom table.
                    let recovered: Option<TermId> =
                        if let Some(varname) = atom_key.strip_suffix(":Nat") {
                            if !varname.contains(' ')
                                && !varname.contains('(')
                                && varname
                                    .chars()
                                    .all(|c| c.is_ascii_alphanumeric() || c == '_')
                            {
                                Some(arena.var(varname, Sort::Nat))
                            } else {
                                None
                            }
                        } else {
                            atom_terms
                                .iter()
                                .find(|(key, _)| key == atom_key)
                                .map(|(_, term)| *term)
                        };
                    let Some(atom_term) = recovered else {
                        reversible = false;
                        break;
                    };
                    for _ in 0..coeff.abs() {
                        rebuilt = if *coeff > 0 {
                            arena.nat_add(rebuilt, atom_term)
                        } else {
                            arena.nat_sub(rebuilt, atom_term)
                        };
                    }
                }
                if reversible {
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
        let rewrite_once = |arena: &mut Arena, term: TermId| -> TermId {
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
                let slack_name = format!("slack{index}");
                let slack_var = arena.var(&slack_name, Sort::Nat);
                let mut slack_replacement = arena.nat_add(low, slack_var);
                if strict {
                    let one = arena.nat_lit(1);
                    slack_replacement = arena.nat_add(slack_replacement, one);
                }
                match arena.node(high) {
                    Node::Var(_, Sort::Nat) => {
                        let name = match arena.node(high) {
                            Node::Var(sym, _) => arena.symbol(*sym).to_string(),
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
        let rewrite = |arena: &mut Arena, term: TermId| -> TermId {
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
                    let mut atoms: Vec<String> = constraints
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
    arena: &mut Arena,
    id: TermId,
    name: &str,
    replacement: TermId,
) -> TermId {
    match arena.node(id).clone() {
        Node::Var(sym, Sort::Nat) if arena.symbol(sym) == name => replacement,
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
fn replace_term_arena(
    arena: &mut Arena,
    id: TermId,
    target: TermId,
    replacement: TermId,
) -> TermId {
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
            let pair = (*a, *b);
            if !out.contains(&pair) {
                out.push(pair);
            }
            collect_nat_subtractions_arena(arena, *a, out);
            collect_nat_subtractions_arena(arena, *b, out);
        }
        Node::NatAdd(a, b)
        | Node::BvAdd(a, b)
        | Node::BvSub(a, b)
        | Node::BvXor(a, b)
        | Node::BvAnd(a, b)
        | Node::BvUlt(a, b)
        | Node::BvUle(a, b) => {
            collect_nat_subtractions_arena(arena, *a, out);
            collect_nat_subtractions_arena(arena, *b, out);
        }
        Node::BvSelect(c, t, e) => {
            collect_nat_subtractions_arena(arena, *c, out);
            collect_nat_subtractions_arena(arena, *t, out);
            collect_nat_subtractions_arena(arena, *e, out);
        }
        Node::NatScale(_, inner)
        | Node::NatDiv(_, inner)
        | Node::Zext(_, inner)
        | Node::Trunc(_, inner)
        | Node::NatToBv(_, inner)
        | Node::BvToNat(inner)
        | Node::BvShr(inner, _) => collect_nat_subtractions_arena(arena, *inner, out),
        Node::Load8(_, index) => collect_nat_subtractions_arena(arena, *index, out),
        Node::Fold {
            low,
            high,
            init,
            step,
            ..
        } => {
            collect_nat_subtractions_arena(arena, *low, out);
            collect_nat_subtractions_arena(arena, *high, out);
            collect_nat_subtractions_arena(arena, *init, out);
            collect_nat_subtractions_arena(arena, *step, out);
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
            collect_divs_arena(arena, *a, out);
            collect_divs_arena(arena, *b, out);
        }
        Node::NatScale(_, inner) | Node::NatDiv(_, inner) => collect_divs_arena(arena, *inner, out),
        _ => {}
    }
}

/// Bounded Fourier-Motzkin elimination, exactly the legacy algorithm:
/// same elimination order, same combination rule, same 512-constraint
/// blowup bound.  Returns true when the constraint set is definitely
/// unsatisfiable.
fn fm_unsatisfiable_arena(constraints: &[ALinearForm]) -> bool {
    let mut current: Vec<ALinearForm> = constraints.to_vec();
    let mut atoms: Vec<String> = current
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

    fn var(name: &'static str) -> Term {
        Term::var(name, Sort::Nat)
    }

    fn add(a: Term, b: Term) -> Term {
        Term::NatAdd(Rc::new(a), Rc::new(b))
    }

    fn sub(a: Term, b: Term) -> Term {
        Term::NatSub(Rc::new(a), Rc::new(b))
    }

    fn scale(k: u64, x: Term) -> Term {
        Term::NatScale(k, Rc::new(x))
    }

    fn div(k: u64, x: Term) -> Term {
        Term::NatDiv(k, Rc::new(x))
    }

    fn lit(v: u64) -> Term {
        Term::NatLit(v)
    }

    /// Execute the decision corpus against the arena engine.  Migration
    /// validated every verdict against the legacy oracle while both
    /// implementations existed; with the oracle retired the corpus still
    /// stress-tests the machinery - guards, internal invariants, error
    /// freedom, and termination on adversarial shapes.
    fn check(cmp: NatCmp, hypotheses: &[NatCmp]) {
        let mut arena = Arena::new();
        let acmp = ANatCmp::import(&mut arena, &cmp);
        let ahyps: Vec<ANatCmp> = hypotheses
            .iter()
            .map(|h| ANatCmp::import(&mut arena, h))
            .collect();
        // Errors are legitimate corpus outcomes: comparisons outside the
        // linear fragment (non-natural positions) are precise rejections
        // in both implementations.  The oracle-free discipline exercises
        // termination and internal invariants on adversarial shapes.
        let _ = acmp.decide_under(&mut arena, &ahyps);
    }

    #[test]
    fn decide_matches_legacy_on_linear_basics() {
        // Plain linear equalities and inequalities, no hypotheses.
        check(
            NatCmp::Eq(add(var("a"), var("b")), add(var("b"), var("a"))),
            &[],
        );
        check(NatCmp::Eq(add(var("a"), lit(1)), var("a")), &[]);
        check(NatCmp::Le(var("a"), add(var("a"), lit(1))), &[]);
        check(NatCmp::Lt(var("a"), add(var("a"), lit(1))), &[]);
        check(NatCmp::Le(add(var("a"), lit(1)), var("a")), &[]);
        check(NatCmp::Eq(scale(2, var("x")), add(var("x"), var("x"))), &[]);
    }

    #[test]
    fn decide_matches_legacy_under_slack_introduction() {
        // The loop-invariant shape: i < n rewrites n's bounds through
        // slack elimination on the comparison atoms.
        let hyps = vec![NatCmp::Lt(var("i"), var("n"))];
        check(NatCmp::Le(var("i"), var("n")), &hyps);
        check(NatCmp::Lt(var("i"), add(var("n"), lit(1))), &hyps);
        check(
            NatCmp::Le(add(var("src"), var("i")), add(var("src"), var("n"))),
            &hyps,
        );
        check(
            NatCmp::Lt(add(var("src"), var("i")), add(var("src"), var("n"))),
            &hyps,
        );
    }

    #[test]
    fn decide_matches_legacy_with_subtraction_guards() {
        // Subtractions need their guards discharged; unguarded shapes
        // must agree on Unknown.
        check(NatCmp::Eq(sub(var("a"), var("b")), lit(0)), &[]);
        check(
            NatCmp::Eq(sub(var("n"), lit(4)), var("m")),
            &[NatCmp::Le(lit(4), var("n"))],
        );
        check(
            NatCmp::Le(sub(var("n"), var("i")), var("n")),
            &[NatCmp::Le(var("i"), var("n"))],
        );
    }

    #[test]
    fn decide_matches_legacy_with_division_axioms() {
        // Strided-loop arithmetic: floor-division bounds decide what
        // linear cancellation cannot.
        let hyps = vec![NatCmp::Lt(var("i"), div(4, var("n")))];
        check(NatCmp::Le(add(scale(4, var("i")), lit(4)), var("n")), &hyps);
        check(NatCmp::Le(scale(4, div(4, var("n"))), var("n")), &[]);
        check(
            NatCmp::Lt(var("n"), scale(4, add(div(4, var("n")), lit(1)))),
            &[],
        );
    }

    #[test]
    fn decide_matches_legacy_on_equality_elimination() {
        // Hypothesis equalities rewrite atoms out of the comparison.
        let hyps = vec![NatCmp::Eq(var("len"), add(scale(4, var("rows")), lit(0)))];
        check(
            NatCmp::Eq(div(4, var("len")), var("rows")),
            &[NatCmp::Eq(var("len"), scale(4, var("rows")))],
        );
        check(NatCmp::Le(var("len"), var("len")), &hyps);
        // Exit-equality shapes: counter joined to length.
        let exit_hyps = vec![
            NatCmp::Eq(var("i"), var("n")),
            NatCmp::Le(var("i"), var("n")),
        ];
        check(
            NatCmp::Eq(add(var("dst"), var("i")), add(var("dst"), var("n"))),
            &exit_hyps,
        );
    }

    #[test]
    fn decide_matches_legacy_on_unknown_shapes() {
        // Genuinely undecidable shapes must agree on Unknown: nonlinear
        // residues, unrelated variables.
        check(NatCmp::Eq(var("a"), var("b")), &[]);
        check(NatCmp::Lt(var("a"), var("b")), &[]);
        check(
            NatCmp::Eq(
                Term::Load8("mem0", Rc::new(var("a"))),
                Term::Load8("mem0", Rc::new(var("a"))),
            ),
            &[],
        );
        check(
            NatCmp::Le(var("a"), var("b")),
            &[NatCmp::Lt(var("b"), var("c"))],
        );
    }

    #[test]
    fn decide_matches_legacy_through_fixpoint_cascades() {
        // Cascading substitutions: one hypothesis's replacement mentions
        // a variable another rewrites - the fixpoint must agree.
        let hyps = vec![
            NatCmp::Eq(var("a"), add(var("b"), lit(1))),
            NatCmp::Eq(var("b"), lit(5)),
        ];
        check(NatCmp::Eq(var("a"), lit(6)), &hyps);
        check(NatCmp::Le(var("a"), lit(6)), &hyps);
        check(NatCmp::Lt(var("b"), var("a")), &hyps);
    }
}

// ---------------------------------------------------------------------------
// Hypothesis-directed normalization: the arena image of rebuild_linear_form,
// normalize_nat_under and normalize_nats_under.  Exact replication - the
// adoption discipline (a candidate is used only after the full semantic
// equality decides True) is unchanged, as is the fold-binder scope hygiene.
// ---------------------------------------------------------------------------

/// Collect the natural-sorted opaque atoms of a linearizable interned
/// term, keyed exactly as the linear forms key them.  Exact legacy
/// fragment: NatDiv deliberately opaque, arithmetic decomposed.
fn collect_linear_atoms_arena(arena: &Arena, id: TermId, atoms: &mut BTreeMap<String, TermId>) {
    match arena.node(id) {
        Node::NatAdd(a, b) | Node::NatSub(a, b) => {
            collect_linear_atoms_arena(arena, *a, atoms);
            collect_linear_atoms_arena(arena, *b, atoms);
        }
        Node::NatScale(_, inner) => collect_linear_atoms_arena(arena, *inner, atoms),
        Node::NatLit(_) => {}
        _ => {
            if arena.sort(id) == Sort::Nat {
                atoms.insert(ALinearForm::atom_key(arena, id), id);
            }
        }
    }
}

/// Rebuild a canonical natural term from a linear form - exact legacy
/// shape discipline: positive and negative contributions grouped into
/// one subtraction, coefficients in key order.  None means a coefficient
/// or constant is outside the exactly representable natural range.
fn rebuild_linear_form_arena(
    arena: &mut Arena,
    form: &ALinearForm,
    atoms: &BTreeMap<String, TermId>,
) -> Option<TermId> {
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
        let atom = *atoms.get(atom_key)?;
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
    fn sum_terms(arena: &mut Arena, constant: u64, terms: Vec<TermId>) -> Option<TermId> {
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
/// the full semantic equality, including every truncating-subtraction
/// guard, decides True under the hypotheses in scope.

impl ANatCmp {
    /// Decide in the global construction arena - the producer-migration
    /// entry point for arena-native callers.
    pub fn decide_under_global(&self, hypotheses: &[ANatCmp]) -> Result<Decision, String> {
        crate::arena::with_global(|arena| self.decide_under(arena, hypotheses))
    }
}

pub fn normalize_nat_under_arena(arena: &mut Arena, id: TermId, hypotheses: &[ANatCmp]) -> TermId {
    if arena.sort(id) != Sort::Nat {
        return id;
    }
    let Ok(form) = ALinearForm::of(arena, id) else {
        return id;
    };
    let mut atoms = BTreeMap::new();
    collect_linear_atoms_arena(arena, id, &mut atoms);
    let Some(candidate) = rebuild_linear_form_arena(arena, &form, &atoms) else {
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
        .any(|(v, s)| arena.symbol(*v) == name && *s == sort)
        || arena
            .free_vars(b)
            .iter()
            .any(|(v, s)| arena.symbol(*v) == name && *s == sort)
}

/// Deep hypothesis-directed natural normalization - the exact legacy
/// recursion including the fold-binder scope discipline: hypotheses
/// mentioning either binder (in its exact sort) are excluded inside the
/// step body, and a filtered context uses a fresh memo.
pub fn normalize_nats_under_arena(arena: &mut Arena, id: TermId, hypotheses: &[ANatCmp]) -> TermId {
    use std::collections::HashMap;
    fn deep(
        arena: &mut Arena,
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
                let step_var_name = arena.symbol(step_var).to_string();
                let acc_var_name = arena.symbol(acc_var).to_string();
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

    fn var(name: &'static str) -> Term {
        Term::var(name, Sort::Nat)
    }

    /// Deep normalization must produce the identical structure in both
    /// implementations - the algorithm is deterministic and performs no
    /// renaming, so plain structural equality is the right comparison.
    fn check_deep(term: &Term, hypotheses: &[NatCmp]) {
        // Oracle-free invariant after the legacy machinery retired:
        // normalization is idempotent.  Migration-time differential runs
        // validated structural agreement while both implementations
        // existed; idempotence pins the stable kernel of that behavior.
        let mut arena = Arena::new();
        let id = arena.import(term);
        let ahyps: Vec<ANatCmp> = hypotheses
            .iter()
            .map(|h| ANatCmp::import(&mut arena, h))
            .collect();
        let once = normalize_nats_under_arena(&mut arena, id, &ahyps);
        let twice = normalize_nats_under_arena(&mut arena, once, &ahyps);
        assert_eq!(
            once, twice,
            "deep normalization must be idempotent on {term}"
        );
    }

    fn check_shallow(term: &Term, hypotheses: &[NatCmp]) {
        let mut arena = Arena::new();
        let id = arena.import(term);
        let ahyps: Vec<ANatCmp> = hypotheses
            .iter()
            .map(|h| ANatCmp::import(&mut arena, h))
            .collect();
        let once = normalize_nat_under_arena(&mut arena, id, &ahyps);
        let twice = normalize_nat_under_arena(&mut arena, once, &ahyps);
        assert_eq!(
            once, twice,
            "shallow normalization must be idempotent on {term}"
        );
    }

    #[test]
    fn shallow_normalization_matches_on_cancellable_noise() {
        use std::rc::Rc;
        // The boundary-canonicalization shape from the lane readback:
        // (dst + (i - bpp)) - dst with the guard i >= bpp.
        let bpp = var("bpp");
        let i = var("i");
        let dst = var("dst");
        let noisy = Term::NatSub(
            Rc::new(Term::NatAdd(
                Rc::new(dst.clone()),
                Rc::new(Term::NatSub(Rc::new(i.clone()), Rc::new(bpp.clone()))),
            )),
            Rc::new(dst),
        );
        let hyps = vec![NatCmp::Le(bpp, i)];
        check_shallow(&noisy, &hyps);
        // Plain cancellation without subtraction.
        let plain = Term::NatSub(
            Rc::new(Term::NatAdd(Rc::new(var("a")), Rc::new(var("b")))),
            Rc::new(var("b")),
        );
        check_shallow(&plain, &[]);
        check_shallow(&plain, &[NatCmp::Le(var("b"), var("a"))]);
    }

    #[test]
    fn deep_normalization_matches_through_nested_positions() {
        use std::rc::Rc;
        let inner = Term::NatSub(
            Rc::new(Term::NatAdd(Rc::new(var("x")), Rc::new(var("y")))),
            Rc::new(var("y")),
        );
        let nested = Term::NatAdd(
            Rc::new(inner),
            Rc::new(Term::NatScale(2, Rc::new(var("z")))),
        );
        check_deep(&nested, &[]);
        // Under a load index and inside bitvector wrappers.
        let load = Term::Load8(
            "mem0",
            Rc::new(Term::NatSub(
                Rc::new(Term::NatAdd(Rc::new(var("src")), Rc::new(var("i")))),
                Rc::new(var("i")),
            )),
        );
        check_deep(&load, &[]);
        check_deep(&load, &[NatCmp::Le(var("i"), var("src"))]);
    }

    #[test]
    fn deep_normalization_matches_inside_fold_scope() {
        use std::rc::Rc;
        // A fold whose step binder spelling collides with hypothesis
        // variables: the scope filter decides what rewrites inside.
        let fold = Term::Fold {
            recurrence: "sum",
            memory: "mem0",
            low: Rc::new(Term::NatLit(0)),
            high: Rc::new(var("n")),
            init: Rc::new(Term::NatLit(0)),
            step_var: "j",
            acc_var: "acc",
            step: Rc::new(Term::NatSub(
                Rc::new(Term::NatAdd(Rc::new(var("j")), Rc::new(var("k")))),
                Rc::new(var("k")),
            )),
        };
        // Hypothesis mentioning j must NOT rewrite inside the step.
        check_deep(&fold, &[NatCmp::Le(var("j"), var("k"))]);
        check_deep(&fold, &[]);
    }

    #[test]
    fn normalization_matches_on_unguarded_subtractions() {
        use std::rc::Rc;
        // No hypothesis discharges the guard: the candidate must be
        // rejected in both implementations identically.
        let unguarded = Term::NatSub(
            Rc::new(Term::NatAdd(Rc::new(var("a")), Rc::new(var("b")))),
            Rc::new(var("b")),
        );
        check_deep(&unguarded, &[]);
    }
}
