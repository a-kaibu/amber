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

use crate::logic::Sort;
use std::collections::HashMap;

/// Stable identity of a term node inside one arena.  `Copy`, `Eq` by
/// integer equality - which IS structural equality, because construction
/// is hash-consed: structurally identical nodes are the same id.
///
/// A newtype rather than an alias: term ids and symbol ids are distinct
/// universes, and the compiler rejects mixing them.  The representation
/// stays a single u32 - the wrapper is zero-cost.
///
/// ARENA AFFINITY (R12): an id is meaningless outside the arena that
/// minted it.  The same integer in a different arena is a different
/// term or no term at all, and nothing in the bit pattern says which
/// arena is home - by design, because pairing every id with an arena
/// identity would double the representation the whole system is built
/// to keep small.  Affinity is therefore enforced by ownership and API
/// shape rather than by the type:
///
///   - verification sessions own their arena; nothing carrying ids
///     leaves the session boundary (`audit_certificate` returns plain
///     verdicts, never terms), so session ids cannot dangle or mix;
///   - wire translations (`certcbor::Reconstruction`) are owned locals
///     of one decode call, built into that decode's arena exactly once;
///   - the thread-global arena exists for tests and one-shot
///     generation binaries, where ids are sound because their arena is
///     immortal and singular within the process;
///   - within this crate, passing ids across arenas is a logic error
///     the type system cannot rule out - the discipline above is the
///     contract, and the construction-time panics (out-of-range table
///     indexing) catch only the lucky half of violations.
///
/// Should a consumer ever need the compiler itself to enforce affinity,
/// the reserved design is lifetime branding (`Arena<'brand>`,
/// `TermId<'brand>`) - deliberately not taken today because the brand
/// parameter infects every structure that carries ids.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TermId(u32);

impl TermId {
    /// Allocate-time constructor - only the arena's interning path and
    /// the wire decoder turn integers into ids.
    pub(crate) fn new(raw: u32) -> Self {
        Self(raw)
    }

    /// The dense node-table index behind this id - only the arena's
    /// node storage and the wire tables index by it.
    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }

    /// The raw integer - for wire encoding and diagnostics only.
    pub fn raw(self) -> u32 {
        self.0
    }
}

impl std::fmt::Debug for TermId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "#{}", self.0)
    }
}

impl std::fmt::Display for TermId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "#{}", self.0)
    }
}

/// Stable identity of an interned symbol (variable, recurrence, memory
/// object names).  Replaces the leaked `&'static str` discipline: the
/// arena owns the string storage and long-running processes stop
/// leaking.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SymbolId(u32);

impl SymbolId {
    pub(crate) fn new(raw: u32) -> Self {
        Self(raw)
    }

    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }
}

impl std::fmt::Debug for SymbolId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "sym{}", self.0)
    }
}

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
    /// Exact mathematical natural subtraction.  This is a partial term:
    /// it is meaningful only where the subtrahend is at most the minuend.
    /// It is not saturating (monus) subtraction.  Arithmetic decision
    /// procedures discharge that definedness at the point of use, and an
    /// established hypothesis containing the subtraction carries it.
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

/// An arena comparison: the image of `NatCmp` with interned operands.
/// Defined here rather than in arena_logic so the hypothesis-basis
/// interning table inside the arena can name the type without a
/// layering inversion; the decision machinery stays in arena_logic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ANatCmp {
    Le(TermId, TermId),
    Lt(TermId, TermId),
    Eq(TermId, TermId),
}

/// The arena: an append-only node table plus its hash-consing index, and
/// the symbol table with its own interning index.  Nodes are immutable
/// once pushed; nothing is ever removed, so an id's referent cannot
/// change or be reused - the property the whole migration rests on.
#[derive(Debug, Default)]
pub struct Arena {
    /// Interior-mutability discipline: every table lives behind its own
    /// RefCell, and no method ever holds a borrow across a nested call.
    /// Construction is a leaf operation - interning borrows, inserts and
    /// releases - so reentrancy is structurally absent, and nested
    /// construction expressions (a constructor whose arguments are
    /// themselves constructions) are ordinary safe code rather than a
    /// borrow violation.  This is exactly the runtime discipline the
    /// thread-global arena already enforced per operation; moving it
    /// inside the object is what lets verification sessions OWN arenas
    /// without giving up natural construction style.
    nodes: std::cell::RefCell<Vec<Node>>,
    /// The sort of every node, computed once at interning time from the
    /// children's cached sorts.  Registration IS sort validation: a node
    /// whose operands do not fit its operator is rejected before it ever
    /// enters the table, so every id in the arena denotes a well-sorted
    /// term - the invariant the wire decoder has always enforced, now
    /// imposed on internal producers as well.
    sorts: std::cell::RefCell<Vec<Sort>>,
    cons: std::cell::RefCell<HashMap<Node, TermId>>,
    symbols: std::cell::RefCell<Vec<Box<str>>>,
    symcons: std::cell::RefCell<HashMap<Box<str>, SymbolId>>,
    /// Hypothesis-basis interning table.  Congruence and rewrite
    /// results depend on the hypothesis basis they were derived under;
    /// keying the verdict caches by the interned basis id makes every
    /// entry sound for the arena's whole lifetime regardless of caller
    /// reset discipline - the R4 ownership contract.
    pub(crate) basis_table: std::cell::RefCell<HashMap<Vec<ANatCmp>, u32>>,
    pub(crate) bases: std::cell::RefCell<Vec<Vec<ANatCmp>>>,
    /// Congruence verdict cache, keyed by (basis, lhs, rhs).  Owned by
    /// the arena because bare ids are only meaningful within one arena:
    /// a thread-local cache keyed by ids would collide across arena
    /// instances - unsound positive hits on unrelated terms.
    pub(crate) cong_cache: std::cell::RefCell<HashMap<(u32, TermId, TermId), bool>>,
    /// The rewrite_empty_folds memo, same ownership argument, keyed by
    /// (basis, term).
    pub(crate) rewrite_cache: std::cell::RefCell<HashMap<(u32, TermId), TermId>>,
    /// Fresh-name counter for capture-avoiding binder renaming.  Owned
    /// by the arena because freshness only needs to be unique among the
    /// names interned in THIS arena - a process-global counter would
    /// make generated names depend on unrelated construction history,
    /// needlessly breaking cross-run reproducibility.  Callers must
    /// still collision-check candidates against the free variables of
    /// the terms they rewrite: input-controlled names may already carry
    /// the renaming suffix, so counter novelty alone is not capture
    /// freedom.
    fresh_counter: std::cell::Cell<u64>,
}

impl Arena {
    pub fn new() -> Self {
        Self::default()
    }

    /// Allocate the next arena-local fresh-name serial.  See the
    /// `fresh_counter` field for the ownership contract: the serial is
    /// unique within this arena only, and callers remain responsible for
    /// collision-checking the candidate name against the free variables
    /// of the terms under rewriting.
    pub(crate) fn fresh_id(&self) -> u64 {
        let id = self.fresh_counter.get();
        self.fresh_counter.set(id + 1);
        id
    }

    /// Whether this exact symbol text has already been interned in the
    /// arena.  Every term carrying a user-controlled name necessarily
    /// interned that name before construction, so absence here is the
    /// arena-local freshness oracle for internal existentials.
    pub(crate) fn symbol_is_interned(&self, name: &str) -> bool {
        self.symcons.borrow().contains_key(name)
    }

    /// Intern a collision-free internal symbol with the requested
    /// textual prefix.  The serial alone is never sufficient evidence of
    /// freshness on adversarial input: input-controlled documents may
    /// already contain `xiter0` or any other generated-looking name.
    /// Because every valid input term interns its symbols before proof
    /// execution, the symbol table is exactly the set of names the fresh
    /// symbol must avoid.  The first collision-free candidate keeps the
    /// historical spelling (`xiter0`, and so on) whenever input does not
    /// occupy it, preserving deterministic readable output.
    pub(crate) fn fresh_symbol(&self, base: &str) -> SymbolId {
        loop {
            let candidate = format!("{base}{}", self.fresh_id());
            if !self.symbol_is_interned(&candidate) {
                return self.intern_symbol(&candidate);
            }
        }
    }

    /// Construct a variable from an already-interned symbol.  Internal
    /// freshness-sensitive sites use this after choosing the symbol with
    /// `fresh_symbol`; ordinary user-controlled variables use `var`.
    pub(crate) fn var_by_symbol(&self, sym: SymbolId, sort: Sort) -> TermId {
        self.intern(Node::Var(sym, sort))
    }

    /// Intern a hypothesis basis: the same hypothesis sequence always
    /// yields the same basis id within this arena.  Congruence and
    /// rewrite caches key on this id, which makes cache validity a
    /// structural property rather than a caller-enforced reset
    /// discipline.
    pub(crate) fn intern_basis(&self, hypotheses: &[ANatCmp]) -> u32 {
        if let Some(id) = self.basis_table.borrow().get(hypotheses) {
            return *id;
        }
        let mut bases = self.bases.borrow_mut();
        let id = bases.len() as u32;
        let owned: Vec<ANatCmp> = hypotheses.to_vec();
        bases.push(owned.clone());
        drop(bases);
        self.basis_table.borrow_mut().insert(owned, id);
        id
    }

    /// Intern a symbol name: the same text is always the same id within
    /// this arena.
    pub fn intern_symbol(&self, name: &str) -> SymbolId {
        if let Some(id) = self.symcons.borrow().get(name) {
            return *id;
        }
        let id = SymbolId::new(self.symbols.borrow().len() as u32);
        let owned: Box<str> = name.into();
        self.symbols.borrow_mut().push(owned.clone());
        self.symcons.borrow_mut().insert(owned, id);
        id
    }

    /// The text behind a symbol id as an owned copy: interior
    /// mutability means no reference can escape the table borrow.
    /// Comparisons in hot paths should use `symbol_eq` instead, which
    /// never allocates.
    pub fn symbol_text(&self, id: SymbolId) -> String {
        self.symbols.borrow()[id.index()].to_string()
    }

    /// Allocation-free symbol comparison - the hot-path shape inside
    /// substitution and decision loops.
    pub fn symbol_eq(&self, id: SymbolId, name: &str) -> bool {
        &*self.symbols.borrow()[id.index()] == name
    }

    /// Hash-consing constructor: structurally identical nodes are the
    /// same id, so the table is maximal-sharing by construction and
    /// structural equality is integer equality on ids.
    pub fn intern(&self, node: Node) -> TermId {
        if let Some(id) = self.cons.borrow().get(&node) {
            return *id;
        }
        let sort = self.validate_node_sort(&node);
        let id = TermId::new(self.nodes.borrow().len() as u32);
        self.nodes.borrow_mut().push(node.clone());
        self.sorts.borrow_mut().push(sort);
        self.cons.borrow_mut().insert(node, id);
        id
    }

    /// Sort validation and computation in one pass, exactly the rules
    /// the canonical wire decoder enforces - construction anywhere in
    /// the system is held to the wire's discipline, so a document that
    /// validates on the wire can never fail to reconstruct, and an
    /// ill-sorted internal construction panics at the interning site
    /// rather than corroding reasoning downstream.  Children are always
    /// interned before their parents, so their cached sorts are already
    /// present; hash-consing amortizes the check to once per distinct
    /// node ever interned.
    fn validate_node_sort(&self, node: &Node) -> Sort {
        let sorts = self.sorts.borrow();
        let sort_of = |child: TermId| -> Sort { sorts[child.index()] };
        let mismatch = |what: &str, node: &Node| -> ! {
            panic!("ill-sorted term construction: {what}: {node:?}")
        };
        match *node {
            Node::NatLit(_) => Sort::Nat,
            Node::BvLit(sort, value) => {
                // The literal's value is its bitvector meaning: nothing
                // downstream may re-interpret excess bits, so excess bits
                // are a construction error, not an implicit truncation.
                let width = sort
                    .bv_width()
                    .unwrap_or_else(|| mismatch("bitvector literal of non-bitvector sort", node));
                if width < 64 && (value >> width) != 0 {
                    mismatch("bitvector literal value exceeds its width", node);
                }
                sort
            }
            Node::Var(_, sort) => sort,
            Node::NatAdd(a, b) | Node::NatSub(a, b) => {
                if sort_of(a) != Sort::Nat || sort_of(b) != Sort::Nat {
                    mismatch("natural arithmetic on non-natural operand", node);
                }
                Sort::Nat
            }
            Node::NatScale(_, x) => {
                if sort_of(x) != Sort::Nat {
                    mismatch("scaling a non-natural term", node);
                }
                Sort::Nat
            }
            Node::NatDiv(k, x) => {
                if k == 0 {
                    mismatch("division by a zero constant", node);
                }
                if sort_of(x) != Sort::Nat {
                    mismatch("dividing a non-natural term", node);
                }
                Sort::Nat
            }
            Node::Zext(to, x) => {
                // Type-correctness only: a bitvector input and a
                // bitvector target.  The widening progression is the
                // wire's canonicality constraint, enforced by the
                // decoder - internal rewriting legitimately constructs
                // non-widening extensions as collapse intermediates.
                if sort_of(x).bv_width().is_none() {
                    mismatch("zext of a non-bitvector", node);
                }
                if to.bv_width().is_none() {
                    mismatch("zext to a non-bitvector", node);
                }
                to
            }
            Node::Trunc(to, x) => {
                if sort_of(x).bv_width().is_none() {
                    mismatch("trunc of a non-bitvector", node);
                }
                if to.bv_width().is_none() {
                    mismatch("trunc to a non-bitvector", node);
                }
                to
            }
            Node::NatToBv(to, x) => {
                if sort_of(x) != Sort::Nat {
                    mismatch("nat-to-bv of a non-natural", node);
                }
                if to.bv_width().is_none() {
                    mismatch("nat-to-bv into a non-bitvector", node);
                }
                to
            }
            Node::BvAdd(a, b) | Node::BvSub(a, b) | Node::BvXor(a, b) | Node::BvAnd(a, b) => {
                if sort_of(a) != sort_of(b) {
                    mismatch("bitvector arithmetic operand sort mismatch", node);
                }
                if sort_of(a).bv_width().is_none() {
                    mismatch("bitvector arithmetic on naturals", node);
                }
                sort_of(a)
            }
            Node::BvUlt(a, b) | Node::BvUle(a, b) => {
                if sort_of(a) != sort_of(b) {
                    mismatch("unsigned comparison operand sort mismatch", node);
                }
                if sort_of(a).bv_width().is_none() {
                    mismatch("unsigned comparison on naturals", node);
                }
                sort_of(a)
            }
            Node::BvSelect(c, a, b) => {
                if sort_of(c).bv_width().is_none() {
                    mismatch("select condition is not a bitvector", node);
                }
                if sort_of(a) != sort_of(b) || sort_of(a).bv_width().is_none() {
                    mismatch("select branches must share one bitvector sort", node);
                }
                sort_of(a)
            }
            Node::BvToNat(x) => {
                if sort_of(x).bv_width().is_none() {
                    mismatch("bv-to-nat of a non-bitvector", node);
                }
                Sort::Nat
            }
            Node::BvShr(x, amount) => {
                let width = sort_of(x)
                    .bv_width()
                    .unwrap_or_else(|| mismatch("shift of a non-bitvector", node));
                if u64::from(amount) >= u64::from(width) {
                    mismatch("shift amount meets or exceeds the width", node);
                }
                sort_of(x)
            }
            Node::Load8(_, x) => {
                if sort_of(x) != Sort::Nat {
                    mismatch("memory index is not a natural", node);
                }
                Sort::Bv8
            }
            Node::Fold {
                low,
                high,
                init,
                step,
                step_var,
                acc_var,
                ..
            } => {
                if sort_of(low) != Sort::Nat || sort_of(high) != Sort::Nat {
                    mismatch("fold bounds must be naturals", node);
                }
                // The accumulator discipline of the recurrence: the
                // initial value, every occurrence of the accumulator
                // variable inside the step, and the step's own result
                // share one type - otherwise iteration would change the
                // type of the running value with the trip count, which
                // the logic does not mean.  The index variable, when it
                // occurs, is a natural.
                let acc_sort = sort_of(step);
                if sort_of(init) != acc_sort {
                    mismatch("fold initial value and step result types differ", node);
                }
                self.validate_fold_binders(node, step, step_var, acc_var, acc_sort);
                acc_sort
            }
        }
    }

    /// Scan a fold step for occurrences of its binder variables and
    /// enforce the type discipline of the recurrence: accumulator
    /// occurrences carry the accumulator type, index occurrences are
    /// naturals.  Occurrences shadowed by a nested fold rebinding the
    /// same symbol are the nested fold's own obligation, not this
    /// one's.  Memoized because terms are dags, not trees.
    pub(crate) fn validate_fold_binders_answer(
        &self,
        step: TermId,
        step_var: SymbolId,
        acc_var: SymbolId,
        acc_sort: Sort,
    ) -> Result<(), String> {
        if step_var == acc_var {
            return Err("fold index and accumulator binders must be distinct".into());
        }
        let mut visited = std::collections::HashSet::new();
        let mut stack = vec![step];
        while let Some(id) = stack.pop() {
            if !visited.insert(id) {
                continue;
            }
            match self.node(id) {
                Node::Var(sym, sort) => {
                    if sym == acc_var && sort != acc_sort {
                        return Err("fold accumulator variable at wrong type".into());
                    }
                    if sym == step_var && sort != Sort::Nat {
                        return Err("fold index variable is not a natural".into());
                    }
                }
                Node::Fold {
                    low,
                    high,
                    init,
                    step: inner_step,
                    ..
                } => {
                    // Nested folds: scan the whole body.  Rebinding of
                    // the same accumulator symbol by an inner fold is
                    // pathological - generated recurrences use distinct
                    // binder names - so the scan does not model
                    // shadowing; should it ever fire, the construction
                    // error is loud rather than wrong.
                    stack.push(low);
                    stack.push(high);
                    stack.push(init);
                    stack.push(inner_step);
                }
                Node::Zext(_, x)
                | Node::Trunc(_, x)
                | Node::NatToBv(_, x)
                | Node::BvToNat(x)
                | Node::BvShr(x, _)
                | Node::NatScale(_, x)
                | Node::NatDiv(_, x)
                | Node::Load8(_, x) => stack.push(x),
                Node::NatAdd(a, b)
                | Node::NatSub(a, b)
                | Node::BvAdd(a, b)
                | Node::BvSub(a, b)
                | Node::BvXor(a, b)
                | Node::BvAnd(a, b)
                | Node::BvUlt(a, b)
                | Node::BvUle(a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                Node::BvSelect(c, a, b) => {
                    stack.push(c);
                    stack.push(a);
                    stack.push(b);
                }
                Node::NatLit(_) | Node::BvLit(_, _) => {}
            }
        }
        Ok(())
    }

    fn validate_fold_binders(
        &self,
        node: &Node,
        step: TermId,
        step_var: SymbolId,
        acc_var: SymbolId,
        acc_sort: Sort,
    ) {
        if let Err(reason) = self.validate_fold_binders_answer(step, step_var, acc_var, acc_sort) {
            panic!("ill-sorted term construction: {reason}: {node:?}");
        }
    }

    /// The node behind an id.
    /// Owned copy of the node behind an id - the accessor shape under
    /// interior mutability, since no reference can escape the table
    /// borrow.  Nodes are small fixed-size enums; the copy is trivial
    /// beside the hashing work construction already performs.
    pub fn node(&self, id: TermId) -> Node {
        self.nodes.borrow()[id.index()].clone()
    }

    /// Owned copy of the node behind an id - the shape threaded
    /// construction code matches on, since holding the shared reference
    /// would conflict with the next mutable construction.
    pub fn node_cloned(&self, id: TermId) -> Node {
        self.nodes.borrow()[id.index()].clone()
    }

    /// Number of interned nodes - maximal sharing means this counts
    /// distinct structures, not occurrences.
    pub fn node_count(&self) -> usize {
        self.nodes.borrow().len()
    }

    // Per-variant constructors: the call sites of the migration read
    // like the old `Term::` constructors, and the hash-consing is in
    // exactly one place.

    pub fn nat_lit(&self, value: u64) -> TermId {
        self.intern(Node::NatLit(value))
    }

    pub fn bv_lit(&self, sort: Sort, value: u64) -> TermId {
        self.intern(Node::BvLit(sort, value))
    }

    pub fn var(&self, name: &str, sort: Sort) -> TermId {
        let sym = self.intern_symbol(name);
        self.intern(Node::Var(sym, sort))
    }

    pub fn nat_add(&self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::NatAdd(a, b))
    }

    pub fn nat_sub(&self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::NatSub(a, b))
    }

    pub fn nat_scale(&self, k: u64, x: TermId) -> TermId {
        self.intern(Node::NatScale(k, x))
    }

    pub fn nat_div(&self, k: u64, x: TermId) -> TermId {
        self.intern(Node::NatDiv(k, x))
    }

    pub fn zext(&self, sort: Sort, x: TermId) -> TermId {
        self.intern(Node::Zext(sort, x))
    }

    pub fn trunc(&self, sort: Sort, x: TermId) -> TermId {
        self.intern(Node::Trunc(sort, x))
    }

    pub fn nat_to_bv(&self, sort: Sort, x: TermId) -> TermId {
        self.intern(Node::NatToBv(sort, x))
    }

    pub fn bv_add(&self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::BvAdd(a, b))
    }

    pub fn bv_sub(&self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::BvSub(a, b))
    }

    pub fn bv_xor(&self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::BvXor(a, b))
    }

    pub fn bv_and(&self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::BvAnd(a, b))
    }

    pub fn bv_ult(&self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::BvUlt(a, b))
    }

    pub fn bv_ule(&self, a: TermId, b: TermId) -> TermId {
        self.intern(Node::BvUle(a, b))
    }

    pub fn bv_select(&self, c: TermId, a: TermId, b: TermId) -> TermId {
        self.intern(Node::BvSelect(c, a, b))
    }

    pub fn bv_to_nat(&self, x: TermId) -> TermId {
        self.intern(Node::BvToNat(x))
    }

    pub fn bv_shr(&self, x: TermId, k: u32) -> TermId {
        self.intern(Node::BvShr(x, k))
    }

    pub fn load8(&self, memory: &str, index: TermId) -> TermId {
        let sym = self.intern_symbol(memory);
        self.intern(Node::Load8(sym, index))
    }

    #[allow(clippy::too_many_arguments)]
    pub fn fold(
        &self,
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
        &self,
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

    /// The sort of an interned node - same classification as
    /// `Term::sort`.
    pub fn sort(&self, id: TermId) -> Sort {
        self.sorts.borrow()[id.index()]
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
            Node::Var(name, sort) => out.push((name, sort)),
            Node::Fold {
                low,
                high,
                init,
                step_var,
                acc_var,
                step,
                ..
            } => {
                self.collect_free(low, out);
                self.collect_free(high, out);
                self.collect_free(init, out);
                let mut inner = Vec::new();
                self.collect_free(step, &mut inner);
                for (var, sort) in inner {
                    if var != step_var && var != acc_var {
                        out.push((var, sort));
                    }
                }
            }
            Node::NatLit(_) | Node::BvLit(_, _) => {}
            other => {
                for child in node_children(&other) {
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
    pub fn substitute(&self, root: TermId, name: SymbolId, sort: Sort, value: TermId) -> TermId {
        let mut memo: HashMap<TermId, TermId> = HashMap::new();
        self.subst_rc(root, name, sort, value, &mut memo)
    }

    /// Simultaneous capture-avoiding substitution of several sorted
    /// variables.  Naively chaining one-variable substitutions is not
    /// simultaneous: an actual for the first variable may itself mention
    /// the second variable and would then be substituted again.  The
    /// targets are first alpha-renamed to collision-free internal
    /// temporaries, and only those temporaries are replaced by the
    /// actuals.  Duplicate `(symbol, sort)` targets are ambiguous input
    /// rather than a meaningful simultaneous map and are rejected.
    pub fn substitute_many(
        &self,
        root: TermId,
        substs: &[(SymbolId, Sort, TermId)],
    ) -> Result<TermId, String> {
        let mut seen = std::collections::HashSet::new();
        for (name, sort, _) in substs {
            if !seen.insert((*name, *sort)) {
                return Err("duplicate target in simultaneous substitution".into());
            }
        }
        let mut renamed = root;
        let mut temporaries = Vec::with_capacity(substs.len());
        for (name, sort, _) in substs {
            let temporary = self.fresh_symbol("$simsub");
            let temporary_var = self.var_by_symbol(temporary, *sort);
            renamed = self.substitute(renamed, *name, *sort, temporary_var);
            temporaries.push((temporary, *sort));
        }
        let mut out = renamed;
        for ((temporary, sort), (_, _, value)) in temporaries.into_iter().zip(substs.iter()) {
            out = self.substitute(out, temporary, sort, *value);
        }
        Ok(out)
    }

    fn subst_rc(
        &self,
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
                    let step_var_name = self.symbol_text(step_var).to_string();
                    let acc_var_name = self.symbol_text(acc_var).to_string();
                    let recurrence_name = self.symbol_text(recurrence).to_string();
                    let memory_name = self.symbol_text(memory).to_string();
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
                    // occurrences the substitution brings in.  The fresh
                    // serial is arena-local (see `fresh_id`), and the
                    // candidate is collision-checked against the free
                    // variables of BOTH the value and the step body -
                    // input-controlled symbol names may already carry the
                    // `$f` suffix, so counter novelty alone would not be
                    // capture freedom on adversarial input.
                    let free = self.free_vars(value);
                    let mut step_var = step_var;
                    let mut acc_var = acc_var;
                    let acc_sort = self.sort(step);
                    let step_binder_sorts = [(step_var, Sort::Nat), (acc_var, acc_sort)];
                    let mut step_owned = step;
                    let mut renamed: Vec<(SymbolId, SymbolId, Sort)> = Vec::new();
                    for (binder, binder_sort) in step_binder_sorts {
                        if free.iter().any(|(v, s)| *v == binder && *s == binder_sort) {
                            let base = self.symbol_text(binder).to_string();
                            let fresh = loop {
                                let candidate = format!("{}$f{}", base, self.fresh_id());
                                // The candidate must be fresh against the
                                // arena-wide input symbol table, not merely
                                // against the two bodies being substituted:
                                // the renamed binder remains quantified while
                                // arithmetic hypotheses from the surrounding
                                // proof are in scope, and an input-controlled
                                // spelling there would otherwise constrain it.
                                // Interning is exactly the occurrence oracle:
                                // every symbol in either body is already in
                                // the table, as are decode-time metadata
                                // symbols and both original binder names.
                                if !self.symbol_is_interned(&candidate) {
                                    break self.intern_symbol(&candidate);
                                }
                            };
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
                    let step_var_name = self.symbol_text(step_var).to_string();
                    let acc_var_name = self.symbol_text(acc_var).to_string();
                    let recurrence_name = self.symbol_text(recurrence).to_string();
                    let memory_name = self.symbol_text(memory).to_string();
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
        &self,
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
                match (left.get(&va), right.get(&vb)) {
                    (Some(mapped), _) => *mapped == vb,
                    (_, Some(mapped)) => *mapped == va,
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
                if !self.alpha_under(la, lb, left, right)
                    || !self.alpha_under(ha, hb, left, right)
                    || !self.alpha_under(ia, ib, left, right)
                {
                    return false;
                }
                // Compare the step bodies under the binder correspondence;
                // the binders themselves need not share names.  The acc
                // sorts must match - they are the step's sort - and the
                // step sort equality is implied if the bodies compare.
                let (sva, ava, svb, avb) = (sva, ava, svb, avb);
                let prior_l1 = left.insert(sva, svb);
                let prior_l2 = left.insert(ava, avb);
                let prior_r1 = right.insert(svb, sva);
                let prior_r2 = right.insert(avb, ava);
                let bodies = self.alpha_under(ta, tb, left, right);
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
                if std::mem::discriminant(&x) != std::mem::discriminant(&y) {
                    return false;
                }
                // Non-child payload must match exactly: literal values,
                // sorts, scale/division constants, shift amounts, memory
                // symbols.
                if !same_payload(&x, &y) {
                    return false;
                }
                let xc = node_children(&x);
                let yc = node_children(&y);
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
    static GLOBAL_ARENA: std::rc::Rc<Arena> = std::rc::Rc::new(Arena::new());
}

/// A shareable handle to the thread's global arena.  Migration shim:
/// the explicit-arena conversion threads ownership through producers
/// bottom-up, and consumers not yet converted receive their arena
/// through this handle at the call site - `state.step(&garena(), ..)`.
/// The Rc clone keeps the borrow valid for the whole expression without
/// any scoped closure, which is what makes the shim insertion purely
/// positional.  Every use is a conversion debt marker: grep for
/// `garena()` to find the remaining unconverted consumers.
/// Access the thread-global compatibility arena.
///
/// Ownership discipline (R14): this handle exists for one-shot
/// generation tooling and test fixtures - contexts where one arena
/// per thread IS the correct lifetime, since the process exits before
/// any second logical session begins.  Verification proper never uses
/// it: `cert::audit_certificate` constructs a fresh session arena per
/// audit, and evidence builders take their arena by parameter.  Any
/// NEW code that produces or consumes terms inside a longer-lived
/// process must thread an explicit arena rather than reaching for this
/// handle - the global arena's lifetime is the thread's, which is
/// never the right owner for session data.
pub fn garena() -> std::rc::Rc<Arena> {
    GLOBAL_ARENA.with(|arena| arena.clone())
}

/// Run `f` with access to the thread's construction arena.
pub fn with_global<R>(f: impl FnOnce(&Arena) -> R) -> R {
    // Shared borrow, deliberately: construction is `&self` under the
    // arena's interior mutability, so nothing ever needs exclusive
    // access to the thread-local cell itself - and nested `with_global`
    // closures (a shimmed consumer calling a global helper, say) are
    // ordinary coexisting shared borrows rather than a reentrancy
    // panic.  The migration interim keeps no mutable path at all.
    GLOBAL_ARENA.with(|arena| f(&**arena))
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
    with_global(|ar| ar.symbol_text(id).to_string())
}
/// Simplify in the global arena - the production simplifier for
/// arena-native producers.
pub fn gsimplify(id: TermId) -> TermId {
    with_global(|ar| crate::arena_simplify::simplify_arena(ar, id))
}

/// The immediate child ids in the same fixed order as the retired legacy
/// tree walker - the single enumeration every structural recursion over
/// arena nodes is built on.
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

#[cfg(test)]
mod tests {
    use super::*;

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
        let step = crate::arena::gnat_add(
            gvar_nat("acc"),
            crate::arena::gbv_to_nat(crate::arena::gload8("mem", gvar_nat("x"))),
        );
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
        let expected_step = crate::arena::gnat_add(
            gvar_nat("acc"),
            crate::arena::gbv_to_nat(crate::arena::gload8("mem", seven)),
        );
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
        let step = crate::arena::gnat_add(
            gvar_nat("acc"),
            crate::arena::gbv_to_nat(crate::arena::gload8("mem", gvar_nat("x"))),
        );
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
        let expected_step = crate::arena::gnat_add(
            gvar_nat("acc"),
            crate::arena::gbv_to_nat(crate::arena::gload8("mem", value)),
        );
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
        let arena = Arena::new();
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
        let arena = Arena::new();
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

    /// Capture-avoiding binder renames are internal quantified names too.
    /// Even when the historical `j$f0` spelling does not occur in either
    /// substituted body, an input-controlled document may already occupy
    /// it for use in ambient hypotheses; the rename must skip it.
    #[test]
    fn capture_avoiding_rename_skips_input_controlled_names() {
        let arena = Arena::new();
        let occupied = arena.intern_symbol("j$f0");
        let x = arena.var("x", Sort::Nat);
        let j = arena.var("j", Sort::Nat);
        let step = arena.bv_add(
            arena.var("acc", Sort::Bv32),
            arena.zext(Sort::Bv32, arena.load8("mem0", x)),
        );
        let root = arena.fold(
            "sum",
            "mem0",
            arena.nat_lit(0),
            arena.nat_lit(1),
            arena.bv_lit(Sort::Bv32, 0),
            "j",
            "acc",
            step,
        );
        let x_sym = arena.intern_symbol("x");
        let substituted = arena.substitute(root, x_sym, Sort::Nat, j);
        let Node::Fold { step_var, .. } = arena.node(substituted) else {
            panic!("substitution must preserve the fold node")
        };
        assert_ne!(
            step_var, occupied,
            "an input-controlled spelling must not become the internal capture-avoidance binder"
        );
    }

    #[test]
    fn fresh_symbol_skips_input_controlled_names() {
        let arena = Arena::new();
        let first = arena.intern_symbol("xiter0");
        let second = arena.intern_symbol("xiter1");
        let fresh = arena.fresh_symbol("xiter");
        assert_ne!(fresh, first);
        assert_ne!(fresh, second);
        assert_eq!(arena.symbol_text(fresh), "xiter2");
    }

    #[test]
    fn symbols_intern_stably() {
        let arena = Arena::new();
        let a = arena.intern_symbol("mem0");
        let b = arena.intern_symbol("i");
        let c = arena.intern_symbol("mem0");
        assert_eq!(a, c);
        assert_ne!(a, b);
        assert_eq!(arena.symbol_text(a), "mem0");
    }

    #[test]
    fn sort_classification_matches_term() {
        let arena = Arena::new();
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
