//! The in-memory term arena: hash-consed, maximal-sharing nodes with
//! stable integer identity.
//!
//! Why this exists: the `Rc<Term>` representation forces every memo
//! table keyed on pointer identity to prove the keyed nodes outlive
//! their entries - the substitution memo's ephemeral alpha-renaming
//! tree violated exactly that and produced nondeterministic wrong hits
//! (fixed in 8c580c1 by owner retention).  A `TermId` is a small integer
//! whose referent is immortal for the arena's lifetime, so ids can
//! neither dangle nor be reused, and structural equality is integer
//! comparison.  The node shape mirrors the CBOR wire arena
//! (`certcbor.rs`) so canonicality becomes an always-on internal
//! property rather than a wire-only validation concern.
//!
//! Migration discipline (docs/arena-migration.md): no algorithm changes.
//! This module carries representation and conversions only; the logical
//! operations migrate call-site by call-site against this substrate.

use crate::logic::{Sort, Term};
use std::collections::HashMap;
use std::rc::Rc;

/// Stable identity of a term node inside one arena.  `Copy`, `Eq` by
/// integer equality - which IS structural equality, because construction
/// is hash-consed: structurally identical nodes are the same id.
pub type TermId = u32;

/// Stable identity of an interned symbol (variable, recurrence, memory
/// object names).  Replaces the leaked `&'static str` discipline: the
/// arena owns the string storage and long-running processes stop
/// leaking.
pub type SymbolId = u32;

/// One arena node: the exact variant inventory of `Term`, with child
/// positions as ids and every name an interned symbol.  Operands are
/// fixed-size so the node stays small; children always precede parents
/// in the table because constructor arguments must already be interned,
/// which is exactly the wire format's topological invariant.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Node {
    NatLit(u64),
    BvLit(Sort, u64),
    Var(SymbolId, Sort),
    NatAdd(TermId, TermId),
    NatSub(TermId, TermId),
    NatScale(u64, TermId),
    NatDiv(u64, TermId),
    Zext(Sort, TermId),
    Trunc(Sort, TermId),
    NatToBv(Sort, TermId),
    BvAdd(TermId, TermId),
    BvSub(TermId, TermId),
    BvXor(TermId, TermId),
    BvAnd(TermId, TermId),
    BvUlt(TermId, TermId),
    BvUle(TermId, TermId),
    BvSelect(TermId, TermId, TermId),
    BvToNat(TermId),
    BvShr(TermId, u32),
    Load8(SymbolId, TermId),
    Fold {
        recurrence: SymbolId,
        memory: SymbolId,
        low: TermId,
        high: TermId,
        init: TermId,
        step_var: SymbolId,
        acc_var: SymbolId,
        step: TermId,
    },
}

/// The arena: an append-only node table plus its hash-consing index, and
/// the symbol table with its own interning index.  Nodes are immutable
/// once pushed; nothing is ever removed, so an id's referent cannot
/// change or be reused - the property the whole migration rests on.
#[derive(Debug, Default)]
pub struct Arena {
    nodes: Vec<Node>,
    cons: HashMap<Node, TermId>,
    symbols: Vec<Box<str>>,
    symcons: HashMap<Box<str>, SymbolId>,
    /// Hypothesis-scoped congruence verdict cache.  Owned by the arena
    /// because bare ids are only meaningful within one arena: a
    /// thread-local cache keyed by ids would collide across arena
    /// instances - unsound positive hits on unrelated terms.  Reset
    /// discipline is unchanged: cleared exactly where the legacy
    /// thread-local was cleared.
    pub(crate) cong_cache: std::cell::RefCell<HashMap<(TermId, TermId), bool>>,
    /// The rewrite_empty_folds memo, same ownership argument.
    pub(crate) rewrite_cache: std::cell::RefCell<HashMap<TermId, TermId>>,
}

impl Arena {
    pub fn new() -> Self {
        Self::default()
    }

    /// Intern a symbol name: the same text is always the same id within
    /// this arena.
    pub fn intern_symbol(&mut self, name: &str) -> SymbolId {
        if let Some(id) = self.symcons.get(name) {
            return *id;
        }
        let id = self.symbols.len() as SymbolId;
        let owned: Box<str> = name.into();
        self.symbols.push(owned.clone());
        self.symcons.insert(owned, id);
        id
    }

    /// The text behind a symbol id.
    pub fn symbol(&self, id: SymbolId) -> &str {
        &self.symbols[id as usize]
    }

    /// Hash-consing constructor: structurally identical nodes are the
    /// same id, so the table is maximal-sharing by construction and
    /// structural equality is integer equality on ids.
    pub fn intern(&mut self, node: Node) -> TermId {
        if let Some(id) = self.cons.get(&node) {
            return *id;
        }
        let id = self.nodes.len() as TermId;
        self.nodes.push(node.clone());
        self.cons.insert(node, id);
        id
    }

    /// The node behind an id.
    pub fn node(&self, id: TermId) -> &Node {
        &self.nodes[id as usize]
    }

    /// Number of interned nodes - maximal sharing means this counts
    /// distinct structures, not occurrences.
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    // Per-variant constructors: the call sites of the migration read
    // like the old `Term::` constructors, and the hash-consing is in
    // exactly one place.

    pub fn nat_lit(&mut self, value: u64) -> TermId {
        self.intern(Node::NatLit(value))
    }

    pub fn bv_lit(&mut self, sort: Sort, value: u64) -> TermId {
        self.intern(Node::BvLit(sort, value))
    }

    pub fn var(&mut self, name: &str, sort: Sort) -> TermId {
        let sym = self.intern_symbol(name);
        self.intern(Node::Var(sym, sort))
    }

    pub fn nat_add(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::NatAdd(a, b))
    }

    pub fn nat_sub(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::NatSub(a, b))
    }

    pub fn nat_scale(&mut self, k: u64, x: TermId) -> TermId {
        self.intern(Node::NatScale(k, x))
    }

    pub fn nat_div(&mut self, k: u64, x: TermId) -> TermId {
        self.intern(Node::NatDiv(k, x))
    }

    pub fn zext(&mut self, sort: Sort, x: TermId) -> TermId {
        self.intern(Node::Zext(sort, x))
    }

    pub fn trunc(&mut self, sort: Sort, x: TermId) -> TermId {
        self.intern(Node::Trunc(sort, x))
    }

    pub fn nat_to_bv(&mut self, sort: Sort, x: TermId) -> TermId {
        self.intern(Node::NatToBv(sort, x))
    }

    pub fn bv_add(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::BvAdd(a, b))
    }

    pub fn bv_sub(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::BvSub(a, b))
    }

    pub fn bv_xor(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::BvXor(a, b))
    }

    pub fn bv_and(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::BvAnd(a, b))
    }

    pub fn bv_ult(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::BvUlt(a, b))
    }

    pub fn bv_ule(&mut self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::BvUle(a, b))
    }

    pub fn bv_select(&mut self, c: TermId, a: TermId, b: TermId) -> TermId {
        self.intern(Node::BvSelect(c, a, b))
    }

    pub fn bv_to_nat(&mut self, x: TermId) -> TermId {
        self.intern(Node::BvToNat(x))
    }

    pub fn bv_shr(&mut self, x: TermId, k: u32) -> TermId {
        self.intern(Node::BvShr(x, k))
    }

    pub fn load8(&mut self, memory: &str, index: TermId) -> TermId {
        let sym = self.intern_symbol(memory);
        self.intern(Node::Load8(sym, index))
    }

    #[allow(clippy::too_many_arguments)]
    pub fn fold(
        &mut self,
        recurrence: &str,
        memory: &str,
        low: TermId,
        high: TermId,
        init: TermId,
        step_var: &str,
        acc_var: &str,
        step: TermId,
    ) -> TermId {
        let recurrence = self.intern_symbol(recurrence);
        let memory = self.intern_symbol(memory);
        let step_var = self.intern_symbol(step_var);
        let acc_var = self.intern_symbol(acc_var);
        self.intern(Node::Fold {
            recurrence,
            memory,
            low,
            high,
            init,
            step_var,
            acc_var,
            step,
        })
    }

    /// Construct a fold whose binder symbols are already interned - the
    /// reuse path for transforms that preserve binding structure.
    pub fn fold_reuse(
        &mut self,
        recurrence: SymbolId,
        memory: SymbolId,
        low: TermId,
        high: TermId,
        init: TermId,
        step_var: SymbolId,
        acc_var: SymbolId,
        step: TermId,
    ) -> TermId {
        self.intern(Node::Fold {
            recurrence,
            memory,
            low,
            high,
            init,
            step_var,
            acc_var,
            step,
        })
    }

    /// Import a `Term` tree: the exact same structure, interned.  The
    /// traversal is iterative post-order because the machine builds
    /// chains tens of thousands deep - the recursion depth of a naive
    /// walker is a stack overflow there, and the wire codec already
    /// carries the same discipline.
    pub fn import(&mut self, term: &Term) -> TermId {
        // Explicit work stack; `expanded` records whether a frame's
        // children have been pushed.  Results are memoized by pointer
        // identity of the source tree ONLY for the duration of this one
        // import - the memo never escapes, so the ephemeral keying is
        // exact here (unlike the long-lived caches this module exists
        // to replace).
        let mut memo: HashMap<*const Term, TermId> = HashMap::new();
        let mut stack: Vec<(&Term, bool)> = vec![(term, false)];
        while let Some((node, expanded)) = stack.pop() {
            let key = node as *const Term;
            if memo.contains_key(&key) {
                continue;
            }
            if !expanded {
                stack.push((node, true));
                for child in node.children() {
                    let ck = &**child as *const Term;
                    if !memo.contains_key(&ck) {
                        stack.push((&**child, false));
                    }
                }
                continue;
            }
            let lookup = |memo: &HashMap<*const Term, TermId>, child: &Rc<Term>| -> TermId {
                memo[&(&**child as *const Term)]
            };
            let interned = match node {
                Term::NatLit(v) => self.intern(Node::NatLit(*v)),
                Term::BvLit(sort, v) => self.intern(Node::BvLit(*sort, *v)),
                Term::Var(name, sort) => {
                    let sym = self.intern_symbol(name);
                    self.intern(Node::Var(sym, *sort))
                }
                Term::NatAdd(a, b) => {
                    let (a, b) = (lookup(&memo, a), lookup(&memo, b));
                    self.intern(Node::NatAdd(a, b))
                }
                Term::NatSub(a, b) => {
                    let (a, b) = (lookup(&memo, a), lookup(&memo, b));
                    self.intern(Node::NatSub(a, b))
                }
                Term::NatScale(k, x) => {
                    let x = lookup(&memo, x);
                    self.intern(Node::NatScale(*k, x))
                }
                Term::NatDiv(k, x) => {
                    let x = lookup(&memo, x);
                    self.intern(Node::NatDiv(*k, x))
                }
                Term::Zext(sort, x) => {
                    let x = lookup(&memo, x);
                    self.intern(Node::Zext(*sort, x))
                }
                Term::Trunc(sort, x) => {
                    let x = lookup(&memo, x);
                    self.intern(Node::Trunc(*sort, x))
                }
                Term::NatToBv(sort, x) => {
                    let x = lookup(&memo, x);
                    self.intern(Node::NatToBv(*sort, x))
                }
                Term::BvAdd(a, b) => {
                    let (a, b) = (lookup(&memo, a), lookup(&memo, b));
                    self.intern(Node::BvAdd(a, b))
                }
                Term::BvSub(a, b) => {
                    let (a, b) = (lookup(&memo, a), lookup(&memo, b));
                    self.intern(Node::BvSub(a, b))
                }
                Term::BvXor(a, b) => {
                    let (a, b) = (lookup(&memo, a), lookup(&memo, b));
                    self.intern(Node::BvXor(a, b))
                }
                Term::BvAnd(a, b) => {
                    let (a, b) = (lookup(&memo, a), lookup(&memo, b));
                    self.intern(Node::BvAnd(a, b))
                }
                Term::BvUlt(a, b) => {
                    let (a, b) = (lookup(&memo, a), lookup(&memo, b));
                    self.intern(Node::BvUlt(a, b))
                }
                Term::BvUle(a, b) => {
                    let (a, b) = (lookup(&memo, a), lookup(&memo, b));
                    self.intern(Node::BvUle(a, b))
                }
                Term::BvSelect(c, a, b) => {
                    let (c, a, b) = (lookup(&memo, c), lookup(&memo, a), lookup(&memo, b));
                    self.intern(Node::BvSelect(c, a, b))
                }
                Term::BvToNat(x) => {
                    let x = lookup(&memo, x);
                    self.intern(Node::BvToNat(x))
                }
                Term::BvShr(x, k) => {
                    let x = lookup(&memo, x);
                    self.intern(Node::BvShr(x, *k))
                }
                Term::Load8(memory, x) => {
                    let x = lookup(&memo, x);
                    let sym = self.intern_symbol(memory);
                    self.intern(Node::Load8(sym, x))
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
                    let (low, high, init, step) = (
                        lookup(&memo, low),
                        lookup(&memo, high),
                        lookup(&memo, init),
                        lookup(&memo, step),
                    );
                    let recurrence = self.intern_symbol(recurrence);
                    let memory = self.intern_symbol(memory);
                    let step_var = self.intern_symbol(step_var);
                    let acc_var = self.intern_symbol(acc_var);
                    self.intern(Node::Fold {
                        recurrence,
                        memory,
                        low,
                        high,
                        init,
                        step_var,
                        acc_var,
                        step,
                    })
                }
            };
            memo.insert(key, interned);
        }
        memo[&(term as *const Term)]
    }

    /// Export an id back to the legacy `Term` tree.  Transitional: the
    /// end state has no export because no consumer remains on `Rc`.
    /// Memoized on ids - maximal sharing in the arena means the export
    /// is a dag walk, not a tree expansion - and iterative for the same
    /// depth discipline as the import.
    pub fn export(&self, root: TermId) -> Term {
        let mut memo: HashMap<TermId, Rc<Term>> = HashMap::new();
        let mut stack: Vec<(TermId, bool)> = vec![(root, false)];
        while let Some((id, expanded)) = stack.pop() {
            if memo.contains_key(&id) {
                continue;
            }
            let node = self.node(id);
            let children = node_children(node);
            if !expanded {
                stack.push((id, true));
                for child in children {
                    if !memo.contains_key(&child) {
                        stack.push((child, false));
                    }
                }
                continue;
            }
            let lookup = |memo: &HashMap<TermId, Rc<Term>>, child: TermId| -> Rc<Term> {
                memo[&child].clone()
            };
            let exported = match node {
                Node::NatLit(v) => Term::NatLit(*v),
                Node::BvLit(sort, v) => Term::BvLit(*sort, *v),
                Node::Var(sym, sort) => Term::Var(leak_name(self.symbol(*sym)), *sort),
                Node::NatAdd(a, b) => Term::NatAdd(lookup(&memo, *a), lookup(&memo, *b)),
                Node::NatSub(a, b) => Term::NatSub(lookup(&memo, *a), lookup(&memo, *b)),
                Node::NatScale(k, x) => Term::NatScale(*k, lookup(&memo, *x)),
                Node::NatDiv(k, x) => Term::NatDiv(*k, lookup(&memo, *x)),
                Node::Zext(sort, x) => Term::Zext(*sort, lookup(&memo, *x)),
                Node::Trunc(sort, x) => Term::Trunc(*sort, lookup(&memo, *x)),
                Node::NatToBv(sort, x) => Term::NatToBv(*sort, lookup(&memo, *x)),
                Node::BvAdd(a, b) => Term::BvAdd(lookup(&memo, *a), lookup(&memo, *b)),
                Node::BvSub(a, b) => Term::BvSub(lookup(&memo, *a), lookup(&memo, *b)),
                Node::BvXor(a, b) => Term::BvXor(lookup(&memo, *a), lookup(&memo, *b)),
                Node::BvAnd(a, b) => Term::BvAnd(lookup(&memo, *a), lookup(&memo, *b)),
                Node::BvUlt(a, b) => Term::BvUlt(lookup(&memo, *a), lookup(&memo, *b)),
                Node::BvUle(a, b) => Term::BvUle(lookup(&memo, *a), lookup(&memo, *b)),
                Node::BvSelect(c, a, b) => {
                    Term::BvSelect(lookup(&memo, *c), lookup(&memo, *a), lookup(&memo, *b))
                }
                Node::BvToNat(x) => Term::BvToNat(lookup(&memo, *x)),
                Node::BvShr(x, k) => Term::BvShr(lookup(&memo, *x), *k),
                Node::Load8(memory, x) => {
                    Term::Load8(leak_name(self.symbol(*memory)), lookup(&memo, *x))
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
                } => Term::Fold {
                    recurrence: leak_name(self.symbol(*recurrence)),
                    memory: leak_name(self.symbol(*memory)),
                    low: lookup(&memo, *low),
                    high: lookup(&memo, *high),
                    init: lookup(&memo, *init),
                    step_var: leak_name(self.symbol(*step_var)),
                    acc_var: leak_name(self.symbol(*acc_var)),
                    step: lookup(&memo, *step),
                },
            };
            memo.insert(id, Rc::new(exported));
        }
        let root_rc = memo[&root].clone();
        // Rc::try_unwrap is out - the memo holds a clone - so clone the
        // structure shallowly: the root node itself is rebuilt, children
        // shared.  Cheap and exact.
        clone_shallow(&root_rc)
    }

    /// The sort of an interned node - same classification as
    /// `Term::sort`.
    pub fn sort(&self, id: TermId) -> Sort {
        match self.node(id) {
            Node::NatLit(_)
            | Node::NatAdd(_, _)
            | Node::NatSub(_, _)
            | Node::NatScale(_, _)
            | Node::NatDiv(_, _)
            | Node::BvToNat(_) => Sort::Nat,
            Node::BvLit(sort, _) | Node::Var(_, sort) => *sort,
            Node::Zext(sort, _) | Node::Trunc(sort, _) | Node::NatToBv(sort, _) => *sort,
            Node::BvAdd(a, _)
            | Node::BvSub(a, _)
            | Node::BvXor(a, _)
            | Node::BvAnd(a, _)
            | Node::BvUlt(a, _)
            | Node::BvUle(a, _) => self.sort(*a),
            Node::BvSelect(_, a, _) => self.sort(*a),
            Node::BvShr(x, _) => self.sort(*x),
            Node::Load8(_, _) => Sort::Bv8,
            Node::Fold { step, .. } => self.sort(*step),
        }
    }
}

impl Arena {
    /// The free variables of an interned term, exactly the legacy
    /// `Term::free_vars` semantics: sorted, deduplicated, and with the
    /// fold step's occurrences of its own binders removed *by name* -
    /// the legacy comparison does not discriminate sorts there, and the
    /// migration replicates the discipline byte-for-byte, quirks
    /// included.  Sorted by symbol id rather than text; consumers of
    /// the migration only test membership, so the ordering is
    /// unobservable.
    pub fn free_vars(&self, root: TermId) -> Vec<(SymbolId, Sort)> {
        let mut out = Vec::new();
        self.collect_free(root, &mut out);
        out.sort();
        out.dedup();
        out
    }

    fn collect_free(&self, id: TermId, out: &mut Vec<(SymbolId, Sort)>) {
        match self.node(id) {
            Node::Var(name, sort) => out.push((*name, *sort)),
            Node::Fold {
                low,
                high,
                init,
                step_var,
                acc_var,
                step,
                ..
            } => {
                self.collect_free(*low, out);
                self.collect_free(*high, out);
                self.collect_free(*init, out);
                let mut inner = Vec::new();
                self.collect_free(*step, &mut inner);
                for (var, sort) in inner {
                    if var != *step_var && var != *acc_var {
                        out.push((var, sort));
                    }
                }
            }
            Node::NatLit(_) | Node::BvLit(_, _) => {}
            other => {
                for child in node_children(other) {
                    self.collect_free(child, out);
                }
            }
        }
    }

    /// Capture-avoiding substitution, the exact arena image of
    /// `Term::substitute`: same shadowing rule, same renaming discipline,
    /// same freshness naming.  Every difference is the representation
    /// win the migration exists for:
    ///
    /// - memoization keys are `TermId`s, which can neither dangle nor be
    ///   reused - the owner-retention machinery of the legacy memo is
    ///   simply gone, along with the bug class it patched;
    /// - unchanged subtrees are shared automatically because interning
    ///   a structurally identical reconstruction returns the same id,
    ///   so the legacy `Rc::ptr_eq` sharing dance is gone too.
    ///
    /// Depth discipline matches the legacy recursion exactly - deep
    /// terms need the big-stack threading the binaries already use.
    pub fn substitute(
        &mut self,
        root: TermId,
        name: SymbolId,
        sort: Sort,
        value: TermId,
    ) -> TermId {
        let mut memo: HashMap<TermId, TermId> = HashMap::new();
        self.subst_rc(root, name, sort, value, &mut memo)
    }

    fn subst_rc(
        &mut self,
        id: TermId,
        name: SymbolId,
        sort: Sort,
        value: TermId,
        memo: &mut HashMap<TermId, TermId>,
    ) -> TermId {
        if let Some(hit) = memo.get(&id) {
            return *hit;
        }
        let node = self.node(id).clone();
        let result = match node {
            Node::Var(var, var_sort) if var == name && var_sort == sort => value,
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
                let shadowed = step_var == name || acc_var == name;
                let low_s = self.subst_rc(low, name, sort, value, memo);
                let high_s = self.subst_rc(high, name, sort, value, memo);
                let init_s = self.subst_rc(init, name, sort, value, memo);
                if shadowed {
                    // The binder shadows the substitution target inside
                    // the step body: only the range and initial value
                    // substitute.  Hash-consing shares the reconstruction
                    // automatically when nothing changed.
                    let step_var_name = self.symbol(step_var).to_string();
                    let acc_var_name = self.symbol(acc_var).to_string();
                    let recurrence_name = self.symbol(recurrence).to_string();
                    let memory_name = self.symbol(memory).to_string();
                    self.fold(
                        &recurrence_name,
                        &memory_name,
                        low_s,
                        high_s,
                        init_s,
                        &step_var_name,
                        &acc_var_name,
                        step,
                    )
                } else {
                    // Renaming for capture avoidance: any binder occurring
                    // free in the substituted value must not bind the
                    // occurrences the substitution brings in - the exact
                    // legacy discipline, including the freshness naming.
                    use std::sync::atomic::{AtomicU64, Ordering};
                    static FRESH: AtomicU64 = AtomicU64::new(0);
                    let free = self.free_vars(value);
                    let mut step_var = step_var;
                    let mut acc_var = acc_var;
                    let acc_sort = self.sort(step);
                    let step_binder_sorts = [(step_var, Sort::Nat), (acc_var, acc_sort)];
                    let mut step_owned = step;
                    let mut renamed: Vec<(SymbolId, SymbolId, Sort)> = Vec::new();
                    for (binder, binder_sort) in step_binder_sorts {
                        if free.iter().any(|(v, s)| *v == binder && *s == binder_sort) {
                            let fresh_name = format!(
                                "{}$f{}",
                                self.symbol(binder),
                                FRESH.fetch_add(1, Ordering::Relaxed)
                            );
                            let fresh = self.intern_symbol(&fresh_name);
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
                        // memo, exactly as in the legacy recursion.  In
                        // the arena there is no owner hazard either way:
                        // every intermediate node is interned and immortal.
                        let fresh_var = self.intern(Node::Var(fresh, binder_sort));
                        step_owned = self.substitute(step_owned, binder, binder_sort, fresh_var);
                    }
                    let step_s = self.subst_rc(step_owned, name, sort, value, memo);
                    let step_var_name = self.symbol(step_var).to_string();
                    let acc_var_name = self.symbol(acc_var).to_string();
                    let recurrence_name = self.symbol(recurrence).to_string();
                    let memory_name = self.symbol(memory).to_string();
                    self.fold(
                        &recurrence_name,
                        &memory_name,
                        low_s,
                        high_s,
                        init_s,
                        &step_var_name,
                        &acc_var_name,
                        step_s,
                    )
                }
            }
            other => {
                // Structural recursion over the fixed child enumeration.
                // The legacy implementation spelled out every variant
                // with per-variant sharing checks; the enumeration plus
                // hash-consing is the same semantics in one place.  The
                // reconstruction must rebuild the same variant, which the
                // children-and-rebuild table below preserves exactly.
                self.substitute_structural(&other, id, name, sort, value, memo)
            }
        };
        memo.insert(id, result);
        result
    }

    /// The structural recursion for every non-variable non-fold node:
    /// substitute each child position, rebuild the same variant over the
    /// results.  Hash-consing makes an all-unchanged reconstruction the
    /// same id, so sharing preservation needs no explicit test.
    fn substitute_structural(
        &mut self,
        node: &Node,
        id: TermId,
        name: SymbolId,
        sort: Sort,
        value: TermId,
        memo: &mut HashMap<TermId, TermId>,
    ) -> TermId {
        // Var is handled by the caller's match arm; a Var reaching here
        // simply did not match the substitution target.
        if matches!(node, Node::Var(_, _)) {
            return id;
        }
        let mut substituted = Vec::new();
        for child in node_children(node) {
            substituted.push(self.subst_rc(child, name, sort, value, memo));
        }
        let mut it = substituted.into_iter();
        let mut next = || it.next().expect("child count is fixed per variant");
        match node {
            Node::NatLit(_) | Node::BvLit(_, _) | Node::Var(_, _) => id,
            Node::NatAdd(_, _) => {
                let (a, b) = (next(), next());
                self.intern(Node::NatAdd(a, b))
            }
            Node::NatSub(_, _) => {
                let (a, b) = (next(), next());
                self.intern(Node::NatSub(a, b))
            }
            Node::NatScale(k, _) => {
                let x = next();
                self.intern(Node::NatScale(*k, x))
            }
            Node::NatDiv(k, _) => {
                let x = next();
                self.intern(Node::NatDiv(*k, x))
            }
            Node::Zext(s2, _) => {
                let x = next();
                self.intern(Node::Zext(*s2, x))
            }
            Node::Trunc(s2, _) => {
                let x = next();
                self.intern(Node::Trunc(*s2, x))
            }
            Node::NatToBv(s2, _) => {
                let x = next();
                self.intern(Node::NatToBv(*s2, x))
            }
            Node::BvAdd(_, _) => {
                let (a, b) = (next(), next());
                self.intern(Node::BvAdd(a, b))
            }
            Node::BvSub(_, _) => {
                let (a, b) = (next(), next());
                self.intern(Node::BvSub(a, b))
            }
            Node::BvXor(_, _) => {
                let (a, b) = (next(), next());
                self.intern(Node::BvXor(a, b))
            }
            Node::BvAnd(_, _) => {
                let (a, b) = (next(), next());
                self.intern(Node::BvAnd(a, b))
            }
            Node::BvUlt(_, _) => {
                let (a, b) = (next(), next());
                self.intern(Node::BvUlt(a, b))
            }
            Node::BvUle(_, _) => {
                let (a, b) = (next(), next());
                self.intern(Node::BvUle(a, b))
            }
            Node::BvSelect(_, _, _) => {
                let (c, a, b) = (next(), next(), next());
                self.intern(Node::BvSelect(c, a, b))
            }
            Node::BvToNat(_) => {
                let x = next();
                self.intern(Node::BvToNat(x))
            }
            Node::BvShr(_, k) => {
                let x = next();
                self.intern(Node::BvShr(x, *k))
            }
            Node::Load8(memory, _) => {
                let x = next();
                self.intern(Node::Load8(*memory, x))
            }
            Node::Fold { .. } => unreachable!("folds are handled before the structural recursion"),
        }
    }

    /// Alpha-equivalence of two interned terms: structural equality up to
    /// consistent renaming of fold binders.  Names outside binders -
    /// free variables, memories, recurrences - are significant and
    /// compare by identity.  Needed wherever the migration validates
    /// capture-avoiding machinery, because freshness naming makes
    /// structurally-equal answers the exception, not the rule.
    pub fn alpha_equiv(&self, a: TermId, b: TermId) -> bool {
        let mut left: HashMap<SymbolId, SymbolId> = HashMap::new();
        let mut right: HashMap<SymbolId, SymbolId> = HashMap::new();
        self.alpha_under(a, b, &mut left, &mut right)
    }

    fn alpha_under(
        &self,
        a: TermId,
        b: TermId,
        left: &mut HashMap<SymbolId, SymbolId>,
        right: &mut HashMap<SymbolId, SymbolId>,
    ) -> bool {
        if a == b {
            return true;
        }
        match (self.node(a), self.node(b)) {
            (Node::Var(va, sa), Node::Var(vb, sb)) => {
                if sa != sb {
                    return false;
                }
                // Both bound consistently, or both free and identical.
                match (left.get(va), right.get(vb)) {
                    (Some(mapped), _) => *mapped == *vb,
                    (_, Some(mapped)) => *mapped == *va,
                    (None, None) => va == vb,
                }
            }
            (
                Node::Fold {
                    recurrence: ra,
                    memory: ma,
                    low: la,
                    high: ha,
                    init: ia,
                    step_var: sva,
                    acc_var: ava,
                    step: ta,
                },
                Node::Fold {
                    recurrence: rb,
                    memory: mb,
                    low: lb,
                    high: hb,
                    init: ib,
                    step_var: svb,
                    acc_var: avb,
                    step: tb,
                },
            ) => {
                if ra != rb || ma != mb {
                    return false;
                }
                if !self.alpha_under(*la, *lb, left, right)
                    || !self.alpha_under(*ha, *hb, left, right)
                    || !self.alpha_under(*ia, *ib, left, right)
                {
                    return false;
                }
                // Compare the step bodies under the binder correspondence;
                // the binders themselves need not share names.  The acc
                // sorts must match - they are the step's sort - and the
                // step sort equality is implied if the bodies compare.
                let (sva, ava, svb, avb) = (*sva, *ava, *svb, *avb);
                let prior_l1 = left.insert(sva, svb);
                let prior_l2 = left.insert(ava, avb);
                let prior_r1 = right.insert(svb, sva);
                let prior_r2 = right.insert(avb, ava);
                let bodies = self.alpha_under(*ta, *tb, left, right);
                match prior_l1 {
                    Some(v) => {
                        left.insert(sva, v);
                    }
                    None => {
                        left.remove(&sva);
                    }
                }
                match prior_l2 {
                    Some(v) => {
                        left.insert(ava, v);
                    }
                    None => {
                        left.remove(&ava);
                    }
                }
                match prior_r1 {
                    Some(v) => {
                        right.insert(svb, v);
                    }
                    None => {
                        right.remove(&svb);
                    }
                }
                match prior_r2 {
                    Some(v) => {
                        right.insert(avb, v);
                    }
                    None => {
                        right.remove(&avb);
                    }
                }
                bodies
            }
            (x, y) => {
                // Same constructor, pairwise alpha-equal children.  The
                // variant inventory is fixed, so a discriminant check plus
                // the child enumeration is exhaustive.
                if std::mem::discriminant(x) != std::mem::discriminant(y) {
                    return false;
                }
                // Non-child payload must match exactly: literal values,
                // sorts, scale/division constants, shift amounts, memory
                // symbols.
                if !same_payload(x, y) {
                    return false;
                }
                let xc = node_children(x);
                let yc = node_children(y);
                xc.len() == yc.len()
                    && xc
                        .into_iter()
                        .zip(yc)
                        .all(|(cx, cy)| self.alpha_under(cx, cy, left, right))
            }
        }
    }
}

/// The non-child payload comparison for the structural alpha-equivalence
/// case: everything the child enumeration does not carry.
fn same_payload(x: &Node, y: &Node) -> bool {
    match (x, y) {
        (Node::NatLit(v), Node::NatLit(w)) => v == w,
        (Node::BvLit(s1, v), Node::BvLit(s2, w)) => s1 == s2 && v == w,
        (Node::NatScale(k, _), Node::NatScale(k2, _)) => k == k2,
        (Node::NatDiv(k, _), Node::NatDiv(k2, _)) => k == k2,
        (Node::Zext(s1, _), Node::Zext(s2, _))
        | (Node::Trunc(s1, _), Node::Trunc(s2, _))
        | (Node::NatToBv(s1, _), Node::NatToBv(s2, _)) => s1 == s2,
        (Node::BvShr(_, k), Node::BvShr(_, k2)) => k == k2,
        (Node::Load8(m1, _), Node::Load8(m2, _)) => m1 == m2,
        _ => true,
    }
}

/// The immediate child ids in the same fixed order as
/// `Term::children` - the single enumeration every structural recursion
/// over arena nodes is built on.

// ---------------------------------------------------------------------------
// The process-wide construction arena.  Producer migration architecture:
// machine execution, invariant construction and evidence decoding build
// their terms in ONE thread-local arena, so terms born anywhere in the
// verification pipeline are directly comparable by the arena-native
// engines without any conversion boundary.  The arena is append-only
// and never reset within a thread: verification tasks are one-shot
// processes (or bounded test scopes), and the immortality guarantee is
// precisely what makes every id-keyed cache sound.
//
// Access discipline: `with_global` scopes the borrow to the closure, so
// reentrant use is safe as long as no borrow is held across an
// algorithmic call - construction helpers take and release the borrow
// per operation, while the engines receive the &mut Arena inside one
// outer closure and never touch the global themselves.
// ---------------------------------------------------------------------------

thread_local! {
    static GLOBAL_ARENA: std::cell::RefCell<Arena> = std::cell::RefCell::new(Arena::new());
}

/// Run `f` with exclusive access to the thread's construction arena.
pub fn with_global<R>(f: impl FnOnce(&mut Arena) -> R) -> R {
    GLOBAL_ARENA.with(|arena| f(&mut arena.borrow_mut()))
}

/// Read-only node access scoped to a clone: the clone is cheap (nodes
/// are small fixed-size enums) and the borrow never escapes, keeping
/// the reentrancy discipline trivially correct.
pub fn gnode(id: TermId) -> Node {
    with_global(|arena| arena.node(id).clone())
}

/// The sort of a global-arena term.
pub fn gsort(id: TermId) -> Sort {
    with_global(|arena| arena.sort(id))
}

// ---------------------------------------------------------------------------
// Memoized boundary conversions.  During the producer migration the
// legacy `Rc<Term>` and the arena coexist, and conversion sits on hot
// paths (invariant application reads state fields repeatedly).  Both
// directions memoize:
//
// - export_cache is keyed by TermId - trivially sound, ids are stable
//   and immutable in the append-only arena.
// - import_cache is keyed by the legacy node pointer with owner
//   retention, exactly the discipline the legacy engine already
//   documents: the retained Rc keeps the entire source tree alive, so
//   the key can neither dangle nor be reused while the entry lives.
//   This cache is transitional by design - it leaves with the legacy
//   representation.  Entries never invalidate because terms are
//   immutable.
// ---------------------------------------------------------------------------

thread_local! {
    static EXPORT_CACHE: std::cell::RefCell<HashMap<TermId, Rc<Term>>> =
        std::cell::RefCell::new(HashMap::new());
    static IMPORT_CACHE: std::cell::RefCell<HashMap<*const Term, TermId>> =
        std::cell::RefCell::new(HashMap::new());
    static IMPORT_OWNERS: std::cell::RefCell<Vec<Rc<Term>>> =
        std::cell::RefCell::new(Vec::new());
}

/// Import into the global arena with memoization across calls.  The
/// memo key is the root pointer; retaining a shallow clone keeps the
/// whole tree alive (cloning a Term bumps the reference counts of its
/// immediate Rc children transitively).
pub fn import_global_cached(term: &Rc<Term>) -> TermId {
    let key = Rc::as_ptr(term);
    if let Some(hit) = IMPORT_CACHE.with(|c| c.borrow().get(&key).copied()) {
        return hit;
    }
    let id = with_global(|arena| arena.import(term));
    IMPORT_OWNERS.with(|o| o.borrow_mut().push(term.clone()));
    IMPORT_CACHE.with(|c| c.borrow_mut().insert(key, id));
    id
}

/// Export a global-arena term as a legacy tree, memoized.  The output
/// is a shared immutable structure, so handing out the same Rc to
/// every caller is exact.
pub fn export_global_cached(id: TermId) -> Rc<Term> {
    if let Some(hit) = EXPORT_CACHE.with(|c| c.borrow().get(&id).cloned()) {
        return hit;
    }
    let exported = Rc::new(with_global(|arena| arena.export(id)));
    EXPORT_CACHE.with(|c| c.borrow_mut().insert(id, exported.clone()));
    exported
}

// ---------------------------------------------------------------------------
// Global-arena construction helpers: one scoped borrow per operation.
// Producers never hold the arena borrow across an algorithmic call, so
// the reentrancy discipline is structural - every construction is its
// own short closure, and the engines receive the arena explicitly.
// ---------------------------------------------------------------------------

pub fn gnat_lit(v: u64) -> TermId {
    with_global(|ar| ar.nat_lit(v))
}
pub fn gbv_lit(sort: Sort, v: u64) -> TermId {
    with_global(|ar| ar.bv_lit(sort, v))
}
pub fn gvar(name: &str, sort: Sort) -> TermId {
    with_global(|ar| ar.var(name, sort))
}
pub fn gnat_add(a: TermId, b: TermId) -> TermId {
    with_global(|ar| ar.nat_add(a, b))
}
pub fn gnat_sub(a: TermId, b: TermId) -> TermId {
    with_global(|ar| ar.nat_sub(a, b))
}
pub fn gnat_scale(k: u64, x: TermId) -> TermId {
    with_global(|ar| ar.nat_scale(k, x))
}
pub fn gnat_div(k: u64, x: TermId) -> TermId {
    with_global(|ar| ar.nat_div(k, x))
}
pub fn gzext(sort: Sort, x: TermId) -> TermId {
    with_global(|ar| ar.zext(sort, x))
}
pub fn gtrunc(sort: Sort, x: TermId) -> TermId {
    with_global(|ar| ar.trunc(sort, x))
}
pub fn gnat_to_bv(sort: Sort, x: TermId) -> TermId {
    with_global(|ar| ar.nat_to_bv(sort, x))
}
pub fn gbv_add(a: TermId, b: TermId) -> TermId {
    with_global(|ar| ar.bv_add(a, b))
}
pub fn gbv_sub(a: TermId, b: TermId) -> TermId {
    with_global(|ar| ar.bv_sub(a, b))
}
pub fn gbv_xor(a: TermId, b: TermId) -> TermId {
    with_global(|ar| ar.bv_xor(a, b))
}
pub fn gbv_and(a: TermId, b: TermId) -> TermId {
    with_global(|ar| ar.bv_and(a, b))
}
pub fn gbv_ult(a: TermId, b: TermId) -> TermId {
    with_global(|ar| ar.bv_ult(a, b))
}
pub fn gbv_ule(a: TermId, b: TermId) -> TermId {
    with_global(|ar| ar.bv_ule(a, b))
}
pub fn gbv_select(c: TermId, t: TermId, e: TermId) -> TermId {
    with_global(|ar| ar.bv_select(c, t, e))
}
pub fn gbv_to_nat(x: TermId) -> TermId {
    with_global(|ar| ar.bv_to_nat(x))
}
pub fn gbv_shr(x: TermId, k: u32) -> TermId {
    with_global(|ar| ar.bv_shr(x, k))
}
pub fn gload8(memory: &str, index: TermId) -> TermId {
    with_global(|ar| ar.load8(memory, index))
}
pub fn gfold(
    recurrence: &str,
    memory: &str,
    low: TermId,
    high: TermId,
    init: TermId,
    step_var: &str,
    acc_var: &str,
    step: TermId,
) -> TermId {
    with_global(|ar| ar.fold(recurrence, memory, low, high, init, step_var, acc_var, step))
}
pub fn gsubstitute(
    root: TermId,
    name: crate::arena::SymbolId,
    sort: Sort,
    value: TermId,
) -> TermId {
    with_global(|ar| ar.substitute(root, name, sort, value))
}
pub fn gintern_symbol(name: &str) -> crate::arena::SymbolId {
    with_global(|ar| ar.intern_symbol(name))
}

/// The text behind a symbol id in the global arena - the encode side of
/// the certificate codec needs names, not ids.
pub fn gsymbol_text(id: crate::arena::SymbolId) -> String {
    with_global(|ar| ar.symbol(id).to_string())
}
/// Simplify in the global arena - the production simplifier for
/// arena-native producers.
pub fn gsimplify(id: TermId) -> TermId {
    with_global(|ar| crate::arena_simplify::simplify_arena(ar, id))
}

pub fn node_children(node: &Node) -> Vec<TermId> {
    match node {
        Node::NatLit(_) | Node::BvLit(_, _) | Node::Var(_, _) => Vec::new(),
        Node::NatScale(_, x)
        | Node::NatDiv(_, x)
        | Node::Zext(_, x)
        | Node::Trunc(_, x)
        | Node::NatToBv(_, x)
        | Node::BvToNat(x)
        | Node::BvShr(x, _)
        | Node::Load8(_, x) => vec![*x],
        Node::NatAdd(a, b)
        | Node::NatSub(a, b)
        | Node::BvAdd(a, b)
        | Node::BvSub(a, b)
        | Node::BvXor(a, b)
        | Node::BvAnd(a, b)
        | Node::BvUlt(a, b)
        | Node::BvUle(a, b) => vec![*a, *b],
        Node::BvSelect(c, a, b) => vec![*c, *a, *b],
        Node::Fold {
            low,
            high,
            init,
            step,
            ..
        } => vec![*low, *high, *init, *step],
    }
}

/// Export bridges back to a representation whose names are leaked
/// `&'static str`.  The leak is exactly as permanent as the legacy
/// representation itself and disappears with it; interning through the
/// arena means each distinct text leaks at most once per export
/// process, matching the legacy discipline.
fn leak_name(name: &str) -> &'static str {
    Box::leak(name.to_string().into_boxed_str())
}

/// Clone the root node shallowly - children shared - so the export
/// returns an owned `Term` rather than a reference into a memo entry.
fn clone_shallow(term: &Rc<Term>) -> Term {
    match &**term {
        Term::NatLit(v) => Term::NatLit(*v),
        Term::BvLit(sort, v) => Term::BvLit(*sort, *v),
        Term::Var(name, sort) => Term::Var(name, *sort),
        Term::NatAdd(a, b) => Term::NatAdd(a.clone(), b.clone()),
        Term::NatSub(a, b) => Term::NatSub(a.clone(), b.clone()),
        Term::NatScale(k, x) => Term::NatScale(*k, x.clone()),
        Term::NatDiv(k, x) => Term::NatDiv(*k, x.clone()),
        Term::Zext(sort, x) => Term::Zext(*sort, x.clone()),
        Term::Trunc(sort, x) => Term::Trunc(*sort, x.clone()),
        Term::NatToBv(sort, x) => Term::NatToBv(*sort, x.clone()),
        Term::BvAdd(a, b) => Term::BvAdd(a.clone(), b.clone()),
        Term::BvSub(a, b) => Term::BvSub(a.clone(), b.clone()),
        Term::BvXor(a, b) => Term::BvXor(a.clone(), b.clone()),
        Term::BvAnd(a, b) => Term::BvAnd(a.clone(), b.clone()),
        Term::BvUlt(a, b) => Term::BvUlt(a.clone(), b.clone()),
        Term::BvUle(a, b) => Term::BvUle(a.clone(), b.clone()),
        Term::BvSelect(c, a, b) => Term::BvSelect(c.clone(), a.clone(), b.clone()),
        Term::BvToNat(x) => Term::BvToNat(x.clone()),
        Term::BvShr(x, k) => Term::BvShr(x.clone(), *k),
        Term::Load8(memory, x) => Term::Load8(memory, x.clone()),
        Term::Fold {
            recurrence,
            memory,
            low,
            high,
            init,
            step_var,
            acc_var,
            step,
        } => Term::Fold {
            recurrence,
            memory,
            low: low.clone(),
            high: high.clone(),
            init: init.clone(),
            step_var,
            acc_var,
            step: step.clone(),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_term() -> Term {
        // A representative mix: arithmetic, bitvector ops, a load and a
        // fold - every construction shape the roundtrip must preserve.
        let i = Rc::new(Term::var("i", Sort::Nat));
        let len = Rc::new(Term::var("len", Sort::Nat));
        let addr = Term::NatAdd(Rc::new(Term::var("src", Sort::Nat)), i.clone());
        let byte = Term::Load8("mem0", Rc::new(addr));
        let wide = Term::Zext(Sort::Bv64, Rc::new(byte));
        let sum = Term::BvAdd(Rc::new(wide), Rc::new(Term::BvLit(Sort::Bv64, 7)));
        Term::Fold {
            recurrence: "sum64",
            memory: "mem0",
            low: Rc::new(Term::NatLit(0)),
            high: len,
            init: Rc::new(Term::BvLit(Sort::Bv64, 0)),
            step_var: "k",
            acc_var: "acc",
            step: Rc::new(sum),
        }
    }

    #[test]
    fn interning_is_maximal_sharing() {
        let mut arena = Arena::new();
        let a = arena.var("x", Sort::Nat);
        let b = arena.var("x", Sort::Nat);
        assert_eq!(a, b, "structurally identical nodes must share one id");
        let one1 = arena.nat_lit(1);
        let one2 = arena.nat_lit(1);
        let sum1 = arena.nat_add(a, one1);
        let sum2 = arena.nat_add(b, one2);
        assert_eq!(sum1, sum2, "equal parents of equal children share");
        // Different structures never share.
        let diff = arena.nat_add(a, sum1);
        assert_ne!(sum1, diff);
    }

    #[test]
    fn import_export_roundtrip_reinterns_to_same_id() {
        let mut arena = Arena::new();
        let term = sample_term();
        let id = arena.import(&term);
        let exported = arena.export(id);
        let id2 = arena.import(&exported);
        assert_eq!(
            id, id2,
            "import-export-import must land on the same id: the conversion is exact"
        );
    }

    #[test]
    fn import_preserves_maximal_sharing_of_shared_subtrees() {
        let mut arena = Arena::new();
        // `shared` appears twice in the tree; the import must intern one
        // node, and the exported tree must reuse the same Rc at both
        // positions - structural positions share, exactly like the
        // source dag.
        let shared = Rc::new(Term::var("shared", Sort::Nat));
        let tree = Term::NatAdd(shared.clone(), shared.clone());
        let id = arena.import(&tree);
        let exported = arena.export(id);
        match &exported {
            Term::NatAdd(a, b) => {
                assert!(
                    Rc::ptr_eq(a, b),
                    "export must preserve the sharing of equal subtrees"
                );
            }
            other => panic!("unexpected export shape: {other:?}"),
        }
    }

    #[test]
    fn deep_chains_import_and_export_iteratively() {
        // 50k-deep addition chains.  The conversions themselves are
        // iterative, but the legacy tree's recursive *drop* needs the
        // same big-stack discipline the production binaries use.
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(|| {
                let mut arena = Arena::new();
                let mut term = Term::NatLit(0);
                for _ in 0..50_000 {
                    term = Term::NatAdd(Rc::new(term), Rc::new(Term::NatLit(1)));
                }
                let id = arena.import(&term);
                let exported = arena.export(id);
                let id2 = arena.import(&exported);
                assert_eq!(id, id2);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// Oracle-free substitution validation after the legacy walker
    /// retired: the migration-time differential runs validated agreement
    /// while both implementations existed, so the scenarios now pin their
    /// expected results directly - alpha-equivalence against a
    /// hand-constructed expectation, which keeps the capture-avoiding
    /// renaming cases testable (fresh names are an implementation detail).
    fn substitution_case(input: TermId, var: &str, sort: Sort, value: TermId, expected: TermId) {
        crate::arena::with_global(|arena| {
            let var_sym = arena.intern_symbol(var);
            let result = arena.substitute(input, var_sym, sort, value);
            assert!(
                arena.alpha_equiv(result, expected),
                "substitution result disagrees with the pinned expectation
result: {}
expected: {}",
                crate::arena_logic::debug_render(arena, result),
                crate::arena_logic::debug_render(arena, expected),
            );
        });
    }

    fn gvar_nat(name: &str) -> TermId {
        crate::arena::gvar(name, Sort::Nat)
    }

    #[test]
    fn substitution_pins_plain_positions() {
        let nat = Sort::Nat;
        // Plain arithmetic positions, no binders at all: x := y+2 in x + 3*(x-1)
        // yields (y+2) + 3*((y+2)-1) exactly.
        let input = crate::arena::gnat_add(
            gvar_nat("x"),
            crate::arena::gnat_scale(
                3,
                crate::arena::gnat_sub(gvar_nat("x"), crate::arena::gnat_lit(1)),
            ),
        );
        let value = crate::arena::gnat_add(gvar_nat("y"), crate::arena::gnat_lit(2));
        let expected = crate::arena::gnat_add(
            value,
            crate::arena::gnat_scale(3, crate::arena::gnat_sub(value, crate::arena::gnat_lit(1))),
        );
        substitution_case(input, "x", nat, value, expected);
    }

    #[test]
    fn substitution_pins_through_unrelated_folds() {
        let nat = Sort::Nat;
        // Binders disjoint from the value: no renaming, substitution
        // reaches everywhere - x := 7 in the fold whose positions all
        // mention x.
        let step =
            crate::arena::gnat_add(gvar_nat("acc"), crate::arena::gload8("mem", gvar_nat("x")));
        let input = crate::arena::gfold(
            "sum",
            "mem",
            gvar_nat("x"),
            gvar_nat("x"),
            gvar_nat("x"),
            "j",
            "acc",
            step,
        );
        let seven = crate::arena::gnat_lit(7);
        let expected_step =
            crate::arena::gnat_add(gvar_nat("acc"), crate::arena::gload8("mem", seven));
        let expected =
            crate::arena::gfold("sum", "mem", seven, seven, seven, "j", "acc", expected_step);
        substitution_case(input, "x", nat, seven, expected);
    }

    #[test]
    fn substitution_pins_shadowed_binders() {
        let nat = Sort::Nat;
        // The substitution target IS a binder: the step body is shadowed,
        // only the range and init substitute - low/high/init become 3
        // while the step keeps its bound j occurrences exactly.
        let step = crate::arena::gnat_add(gvar_nat("acc"), gvar_nat("j"));
        let input = crate::arena::gfold(
            "sum",
            "mem",
            gvar_nat("j"),
            gvar_nat("j"),
            gvar_nat("j"),
            "j",
            "acc",
            step,
        );
        let three = crate::arena::gnat_lit(3);
        let expected = crate::arena::gfold("sum", "mem", three, three, three, "j", "acc", step);
        substitution_case(input, "j", nat, three, expected);
    }

    #[test]
    fn substitution_pins_capture_avoidance() {
        let nat = Sort::Nat;
        // The capture case: the value mentions the step binder freely, so
        // the binder must be renamed before the substitution descends.
        // The pin: the substituted j occurrences in the step are FREE
        // (they denote the outer j), which alpha-equivalence distinguishes
        // from the capture-bug shape where they would be binder-owned.
        let step =
            crate::arena::gnat_add(gvar_nat("acc"), crate::arena::gload8("mem", gvar_nat("x")));
        let input = crate::arena::gfold(
            "sum",
            "mem",
            crate::arena::gnat_lit(0),
            gvar_nat("n"),
            crate::arena::gnat_lit(0),
            "j",
            "acc",
            step,
        );
        let value = crate::arena::gnat_add(gvar_nat("j"), crate::arena::gnat_lit(1));
        // Expected, up to alpha: some fresh binder name, step acc + mem[j+1]
        // with j free.
        let expected_step =
            crate::arena::gnat_add(gvar_nat("acc"), crate::arena::gload8("mem", value));
        let expected = crate::arena::gfold(
            "sum",
            "mem",
            crate::arena::gnat_lit(0),
            gvar_nat("n"),
            crate::arena::gnat_lit(0),
            "j_subst_pin",
            "acc",
            expected_step,
        );
        substitution_case(input, "x", nat, value, expected);
    }

    #[test]
    fn substitution_pins_nested_capture() {
        let nat = Sort::Nat;
        // Nested folds, both binders occurring in the value: two renamings
        // cascade through one substitution.  x := j + (acc + 1) where the
        // inner fold binds j and the outer binds acc.
        let inner_step = crate::arena::gnat_add(gvar_nat("acc"), gvar_nat("j"));
        let inner = crate::arena::gfold(
            "sum",
            "mem",
            crate::arena::gnat_lit(0),
            gvar_nat("n"),
            gvar_nat("x"),
            "j",
            "acc",
            inner_step,
        );
        let outer_step = crate::arena::gnat_add(gvar_nat("total"), gvar_nat("x"));
        let input = crate::arena::gfold(
            "sum",
            "mem",
            crate::arena::gnat_lit(0),
            gvar_nat("n"),
            inner,
            "acc",
            "total",
            outer_step,
        );
        let value = crate::arena::gnat_add(
            gvar_nat("j"),
            crate::arena::gnat_add(gvar_nat("acc"), crate::arena::gnat_lit(1)),
        );
        // Expected, up to alpha: both binders renamed away; the inner init
        // and the outer step carry the value with j and acc FREE.
        let inner_step_e =
            crate::arena::gnat_add(gvar_nat("acc_pin_inner"), gvar_nat("j_pin_inner"));
        let inner_e = crate::arena::gfold(
            "sum",
            "mem",
            crate::arena::gnat_lit(0),
            gvar_nat("n"),
            value,
            "j_pin_inner",
            "acc_pin_inner",
            inner_step_e,
        );
        let outer_step_e = crate::arena::gnat_add(gvar_nat("total"), value);
        let expected = crate::arena::gfold(
            "sum",
            "mem",
            crate::arena::gnat_lit(0),
            gvar_nat("n"),
            inner_e,
            "acc_pin_outer",
            "total",
            outer_step_e,
        );
        substitution_case(input, "x", nat, value, expected);
    }

    #[test]
    fn substitution_keeps_shared_occurrences_one_dag_node() {
        // The regression shape of the legacy memoization bug, arena-native:
        // a shared input node substituted once must remain one dag node at
        // both occurrences - with hash-consing this is the construction
        // itself rather than a memoization discipline, which is exactly
        // why the migration retires the bug class.
        let mut arena = Arena::new();
        let nat = Sort::Nat;
        let x = arena.var("x", nat);
        let zero = arena.nat_lit(0);
        let j = arena.var("j", nat);
        let acc = arena.var("acc", nat);
        let step = arena.nat_add(acc, j);
        let fold = arena.fold("sum", "mem", zero, x, zero, "j", "acc", step);
        let input = arena.nat_add(fold, fold);
        let x_sym = arena.intern_symbol("x");
        let value = arena.var("j", nat);
        let result = arena.substitute(input, x_sym, nat, value);
        let Node::NatAdd(left, right) = arena.node(result) else {
            panic!("substitution must preserve the outer shape");
        };
        assert_eq!(
            left, right,
            "hash-consing keeps both occurrences of the shared node one id"
        );
    }

    #[test]
    fn alpha_equivalence_harness_selfcheck() {
        let mut arena = Arena::new();
        let nat = Sort::Nat;
        // Same shape, different binder names: alpha-equivalent.
        let zero = arena.nat_lit(0);
        let n = arena.var("n", nat);
        let j1 = arena.var("j", nat);
        let a1 = arena.var("acc", nat);
        let step1 = arena.nat_add(a1, j1);
        let f1 = arena.fold("sum", "mem", zero, n, zero, "j", "acc", step1);
        let k2 = arena.var("k", nat);
        let t2 = arena.var("total", nat);
        let step2 = arena.nat_add(t2, k2);
        let f2 = arena.fold("sum", "mem", zero, n, zero, "k", "total", step2);
        assert!(arena.alpha_equiv(f1, f2));
        // Different recurrence names: not equivalent.
        let f3 = arena.fold("prod", "mem", zero, n, zero, "j", "acc", step1);
        assert!(!arena.alpha_equiv(f1, f3));
        // Free variable difference: not equivalent.
        let step4 = arena.nat_add(a1, n);
        let f4 = arena.fold("sum", "mem", zero, n, zero, "j", "acc", step4);
        assert!(!arena.alpha_equiv(f1, f4));
    }

    #[test]
    fn symbols_intern_stably() {
        let mut arena = Arena::new();
        let a = arena.intern_symbol("mem0");
        let b = arena.intern_symbol("i");
        let c = arena.intern_symbol("mem0");
        assert_eq!(a, c);
        assert_ne!(a, b);
        assert_eq!(arena.symbol(a), "mem0");
    }

    #[test]
    fn sort_classification_matches_term() {
        let mut arena = Arena::new();
        let byte = arena.bv_lit(Sort::Bv8, 3);
        assert_eq!(arena.sort(byte), Sort::Bv8);
        let wide = arena.zext(Sort::Bv64, byte);
        assert_eq!(arena.sort(wide), Sort::Bv64);
        let one = arena.nat_lit(1);
        let two = arena.nat_lit(2);
        let n = arena.nat_add(one, two);
        assert_eq!(arena.sort(n), Sort::Nat);
    }
}
