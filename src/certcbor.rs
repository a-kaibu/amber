//! Certificate-family CBOR documents: hash-consed term arenas, symbol
//! tables, and strict canonical validation, implementing `docs/cbor-format.md`.
//!
//! The module boundary is deliberate: everything here is mechanical
//! transcription between in-memory terms and the deterministic wire bytes.
//! No proof logic lives here — but canonicality validation does, because
//! a non-canonical document is not a certificate at all and must be
//! rejected before any logic sees it.

use crate::cbor::Value;
use crate::logic::{NatCmp, Sort, Term};
use std::collections::HashMap;
use std::rc::Rc;

// ---------------------------------------------------------------------------
// Operation identifiers — the fixed persistent assignment of
// docs/cbor-format.md.  Never the Rust enum order; never renumbered.
// ---------------------------------------------------------------------------

pub const OP_NATLIT: u64 = 0;
pub const OP_BVLIT: u64 = 1;
pub const OP_VAR: u64 = 2;
pub const OP_NATSCALE: u64 = 3;
pub const OP_NATDIV: u64 = 4;
pub const OP_ZEXT: u64 = 5;
pub const OP_TRUNC: u64 = 6;
pub const OP_NATTOBV: u64 = 7;
pub const OP_BVTONAT: u64 = 8;
pub const OP_BVSHR: u64 = 9;
pub const OP_LOAD8: u64 = 10;
pub const OP_NATADD: u64 = 11;
pub const OP_NATSUB: u64 = 12;
pub const OP_BVADD: u64 = 13;
pub const OP_BVSUB: u64 = 14;
pub const OP_BVXOR: u64 = 15;
pub const OP_BVAND: u64 = 16;
pub const OP_BVULT: u64 = 17;
pub const OP_BVULE: u64 = 18;
pub const OP_BVSELECT: u64 = 19;
pub const OP_FOLD: u64 = 20;

pub const CMP_LE: u64 = 0;
pub const CMP_LT: u64 = 1;
pub const CMP_EQ: u64 = 2;

pub const CERTIFICATE_FORMAT_VERSION: u64 = 1;
pub const CONTRACT_FORMAT_VERSION: u64 = 1;
pub const EVIDENCE_FORMAT_VERSION: u64 = 1;

/// The shape of every operand position of every operation: arity plus
/// what each position means.  Both the validator and the reconstructor
/// are driven by this table so they cannot disagree.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Operand {
    /// Child term — a node index, topologically constrained.
    Child,
    /// A plain unsigned immediate (literal value, scale factor, shift).
    Imm,
    /// A symbol-table index.
    Sym,
    /// A sort — the fixed 0/1/2/3 assignment.
    Sort,
}

struct OpSpec {
    arity: usize,
    operands: &'static [Operand],
}

fn op_spec(op: u64) -> Option<OpSpec> {
    use Operand::*;
    const LIT1: &[Operand] = &[Imm];
    const BVLIT: &[Operand] = &[Sort, Imm];
    const VAR: &[Operand] = &[Sym, Sort];
    const SCALE: &[Operand] = &[Imm, Child];
    const SORTED1: &[Operand] = &[Sort, Child];
    const ONE: &[Operand] = &[Child];
    const SHR: &[Operand] = &[Child, Imm];
    const LOAD: &[Operand] = &[Sym, Child];
    const TWO: &[Operand] = &[Child, Child];
    const THREE: &[Operand] = &[Child, Child, Child];
    const FOLD: &[Operand] = &[Sym, Sym, Child, Child, Child, Sym, Sym, Child];
    let (operands, extra): (&[Operand], usize) = match op {
        OP_NATLIT => (LIT1, 0),
        OP_BVLIT => (BVLIT, 0),
        OP_VAR => (VAR, 0),
        OP_NATSCALE | OP_NATDIV => (SCALE, 0),
        OP_ZEXT | OP_TRUNC | OP_NATTOBV => (SORTED1, 0),
        OP_BVTONAT => (ONE, 0),
        OP_BVSHR => (SHR, 0),
        OP_LOAD8 => (LOAD, 0),
        OP_NATADD | OP_NATSUB | OP_BVADD | OP_BVSUB | OP_BVXOR | OP_BVAND | OP_BVULT | OP_BVULE => {
            (TWO, 0)
        }
        OP_BVSELECT => (THREE, 0),
        OP_FOLD => (FOLD, 0),
        _ => return None,
    };
    let _ = extra;
    Some(OpSpec {
        arity: 1 + operands.len(),
        operands,
    })
}

pub fn sort_id(sort: Sort) -> u64 {
    match sort {
        Sort::Nat => 0,
        Sort::Bv8 => 1,
        Sort::Bv32 => 2,
        Sort::Bv64 => 3,
    }
}

pub fn sort_from_id(id: u64) -> Result<Sort, String> {
    match id {
        0 => Ok(Sort::Nat),
        1 => Ok(Sort::Bv8),
        2 => Ok(Sort::Bv32),
        3 => Ok(Sort::Bv64),
        other => Err(format!("unknown sort id {other}")),
    }
}

// ---------------------------------------------------------------------------
// Assembly: structural hash-consing, first-use order, children first.
// ---------------------------------------------------------------------------

/// The arena under construction.  Nodes are flat operand arrays — the op
/// id first, then operands in the spec order — and the structural key of
/// a node is its exact canonical CBOR payload, so the deduplication key
/// and the encoding can never disagree.
pub struct Assembler {
    pub symbols: Vec<String>,
    symbol_index: HashMap<String, u64>,
    /// Node operand arrays, in emission order.
    pub nodes: Vec<Vec<u64>>,
    node_index: HashMap<Vec<u8>, u64>,
}

impl Assembler {
    pub fn new() -> Assembler {
        Assembler {
            symbols: Vec::new(),
            symbol_index: HashMap::new(),
            nodes: Vec::new(),
            node_index: HashMap::new(),
        }
    }

    pub fn intern_symbol(&mut self, name: &str) -> u64 {
        if let Some(index) = self.symbol_index.get(name) {
            return *index;
        }
        let index = self.symbols.len() as u64;
        self.symbols.push(name.to_string());
        self.symbol_index.insert(name.to_string(), index);
        index
    }

    fn intern_node(&mut self, operands: Vec<u64>) -> u64 {
        let mut key: Vec<u8> = Vec::new();
        for operand in &operands {
            key.extend_from_slice(&operand.to_be_bytes());
        }
        if let Some(index) = self.node_index.get(&key) {
            return *index;
        }
        let index = self.nodes.len() as u64;
        self.nodes.push(operands);
        self.node_index.insert(key, index);
        index
    }

    /// Intern an arena term directly - the producer-side encode path.
    /// Same iterative post-order and same node operands as the legacy
    /// walker, so the emitted table is byte-identical for the same
    /// structure; memoization keys on ids, which is structural equality
    /// exactly, so sharing is maximal by construction.
    pub fn intern_global(&mut self, root: crate::arena::TermId) -> u64 {
        use crate::arena::Node;
        enum Work {
            Visit(crate::arena::TermId),
            Build(crate::arena::TermId),
        }
        let mut memo: HashMap<crate::arena::TermId, u64> = HashMap::new();
        let mut stack: Vec<Work> = vec![Work::Visit(root)];
        while let Some(work) = stack.pop() {
            match work {
                Work::Visit(id) => {
                    if memo.contains_key(&id) {
                        continue;
                    }
                    stack.push(Work::Build(id));
                    let node = crate::arena::gnode(id);
                    match node {
                        Node::NatLit(_) | Node::BvLit(_, _) | Node::Var(_, _) => {}
                        Node::NatAdd(a, b)
                        | Node::NatSub(a, b)
                        | Node::BvAdd(a, b)
                        | Node::BvSub(a, b)
                        | Node::BvXor(a, b)
                        | Node::BvAnd(a, b)
                        | Node::BvUlt(a, b)
                        | Node::BvUle(a, b) => {
                            stack.push(Work::Visit(a));
                            stack.push(Work::Visit(b));
                        }
                        Node::NatScale(_, a)
                        | Node::NatDiv(_, a)
                        | Node::Zext(_, a)
                        | Node::Trunc(_, a)
                        | Node::NatToBv(_, a)
                        | Node::BvToNat(a)
                        | Node::BvShr(a, _)
                        | Node::Load8(_, a) => stack.push(Work::Visit(a)),
                        Node::BvSelect(c, t, e) => {
                            stack.push(Work::Visit(c));
                            stack.push(Work::Visit(t));
                            stack.push(Work::Visit(e));
                        }
                        Node::Fold {
                            low,
                            high,
                            init,
                            step,
                            ..
                        } => {
                            stack.push(Work::Visit(low));
                            stack.push(Work::Visit(high));
                            stack.push(Work::Visit(init));
                            stack.push(Work::Visit(step));
                        }
                    }
                }
                Work::Build(id) => {
                    if memo.contains_key(&id) {
                        continue;
                    }
                    let child = |t: crate::arena::TermId| -> u64 {
                        *memo.get(&t).expect("post-order: children interned first")
                    };
                    let node = crate::arena::gnode(id);
                    let operands: Vec<u64> = match node {
                        Node::NatLit(v) => vec![OP_NATLIT, v],
                        Node::BvLit(sort, v) => vec![OP_BVLIT, sort_id(sort), v],
                        Node::Var(sym, sort) => vec![
                            OP_VAR,
                            self.intern_symbol(&crate::arena::gsymbol_text(sym)),
                            sort_id(sort),
                        ],
                        Node::NatScale(k, a) => vec![OP_NATSCALE, k, child(a)],
                        Node::NatDiv(k, a) => vec![OP_NATDIV, k, child(a)],
                        Node::Zext(sort, a) => vec![OP_ZEXT, sort_id(sort), child(a)],
                        Node::Trunc(sort, a) => vec![OP_TRUNC, sort_id(sort), child(a)],
                        Node::NatToBv(sort, a) => vec![OP_NATTOBV, sort_id(sort), child(a)],
                        Node::BvToNat(a) => vec![OP_BVTONAT, child(a)],
                        Node::BvShr(a, k) => vec![OP_BVSHR, child(a), k as u64],
                        Node::Load8(memory, index) => vec![
                            OP_LOAD8,
                            self.intern_symbol(&crate::arena::gsymbol_text(memory)),
                            child(index),
                        ],
                        Node::NatAdd(a, b) => vec![OP_NATADD, child(a), child(b)],
                        Node::NatSub(a, b) => vec![OP_NATSUB, child(a), child(b)],
                        Node::BvAdd(a, b) => vec![OP_BVADD, child(a), child(b)],
                        Node::BvSub(a, b) => vec![OP_BVSUB, child(a), child(b)],
                        Node::BvXor(a, b) => vec![OP_BVXOR, child(a), child(b)],
                        Node::BvAnd(a, b) => vec![OP_BVAND, child(a), child(b)],
                        Node::BvUlt(a, b) => vec![OP_BVULT, child(a), child(b)],
                        Node::BvUle(a, b) => vec![OP_BVULE, child(a), child(b)],
                        Node::BvSelect(c, t, e) => {
                            vec![OP_BVSELECT, child(c), child(t), child(e)]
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
                        } => vec![
                            OP_FOLD,
                            self.intern_symbol(&crate::arena::gsymbol_text(recurrence)),
                            self.intern_symbol(&crate::arena::gsymbol_text(memory)),
                            child(low),
                            child(high),
                            child(init),
                            self.intern_symbol(&crate::arena::gsymbol_text(step_var)),
                            self.intern_symbol(&crate::arena::gsymbol_text(acc_var)),
                            child(step),
                        ],
                    };
                    let index = self.intern_node(operands);
                    memo.insert(id, index);
                }
            }
        }
        *memo.get(&root).expect("the root is always interned")
    }

    /// Arena-native comparison interning: same wire triple.
    pub fn intern_cmp_global(&mut self, cmp: &crate::arena_logic::ANatCmp) -> (u64, u64, u64) {
        use crate::arena_logic::ANatCmp;
        match cmp {
            ANatCmp::Le(a, b) => (CMP_LE, self.intern_global(*a), self.intern_global(*b)),
            ANatCmp::Lt(a, b) => (CMP_LT, self.intern_global(*a), self.intern_global(*b)),
            ANatCmp::Eq(a, b) => (CMP_EQ, self.intern_global(*a), self.intern_global(*b)),
        }
    }

    /// Intern a term and everything below it, returning the root node
    /// index.  Iterative post-order: certificate terms can be thousands
    /// deep and this codec must not add a recursion hazard of its own.
    pub fn intern_term(&mut self, root: &Term) -> u64 {
        enum Work<'a> {
            Visit(&'a Term),
            Build(&'a Term),
        }
        let mut memo: HashMap<*const Term, u64> = HashMap::new();
        let mut stack: Vec<Work> = vec![Work::Visit(root)];
        while let Some(work) = stack.pop() {
            match work {
                Work::Visit(term) => {
                    if memo.contains_key(&(term as *const Term)) {
                        continue;
                    }
                    stack.push(Work::Build(term));
                    match term {
                        Term::NatLit(_) | Term::BvLit(_, _) | Term::Var(_, _) => {}
                        Term::NatAdd(a, b)
                        | Term::NatSub(a, b)
                        | Term::BvAdd(a, b)
                        | Term::BvSub(a, b)
                        | Term::BvXor(a, b)
                        | Term::BvAnd(a, b)
                        | Term::BvUlt(a, b)
                        | Term::BvUle(a, b) => {
                            stack.push(Work::Visit(a));
                            stack.push(Work::Visit(b));
                        }
                        Term::NatScale(_, a)
                        | Term::NatDiv(_, a)
                        | Term::Zext(_, a)
                        | Term::Trunc(_, a)
                        | Term::NatToBv(_, a)
                        | Term::BvToNat(a)
                        | Term::BvShr(a, _)
                        | Term::Load8(_, a) => stack.push(Work::Visit(a)),
                        Term::BvSelect(c, t, e) => {
                            stack.push(Work::Visit(c));
                            stack.push(Work::Visit(t));
                            stack.push(Work::Visit(e));
                        }
                        Term::Fold {
                            low,
                            high,
                            init,
                            step,
                            ..
                        } => {
                            stack.push(Work::Visit(low));
                            stack.push(Work::Visit(high));
                            stack.push(Work::Visit(init));
                            stack.push(Work::Visit(step));
                        }
                    }
                }
                Work::Build(term) => {
                    if memo.contains_key(&(term as *const Term)) {
                        continue;
                    }
                    let child = |t: &Term| -> u64 {
                        *memo
                            .get(&(t as *const Term))
                            .expect("post-order: children interned first")
                    };
                    let operands: Vec<u64> = match term {
                        Term::NatLit(v) => vec![OP_NATLIT, *v],
                        Term::BvLit(sort, v) => vec![OP_BVLIT, sort_id(*sort), *v],
                        Term::Var(name, sort) => {
                            vec![OP_VAR, self.intern_symbol(name), sort_id(*sort)]
                        }
                        Term::NatScale(k, a) => vec![OP_NATSCALE, *k, child(a)],
                        Term::NatDiv(k, a) => vec![OP_NATDIV, *k, child(a)],
                        Term::Zext(sort, a) => vec![OP_ZEXT, sort_id(*sort), child(a)],
                        Term::Trunc(sort, a) => vec![OP_TRUNC, sort_id(*sort), child(a)],
                        Term::NatToBv(sort, a) => vec![OP_NATTOBV, sort_id(*sort), child(a)],
                        Term::BvToNat(a) => vec![OP_BVTONAT, child(a)],
                        Term::BvShr(a, k) => vec![OP_BVSHR, child(a), *k as u64],
                        Term::Load8(memory, index) => {
                            vec![OP_LOAD8, self.intern_symbol(memory), child(index)]
                        }
                        Term::NatAdd(a, b) => vec![OP_NATADD, child(a), child(b)],
                        Term::NatSub(a, b) => vec![OP_NATSUB, child(a), child(b)],
                        Term::BvAdd(a, b) => vec![OP_BVADD, child(a), child(b)],
                        Term::BvSub(a, b) => vec![OP_BVSUB, child(a), child(b)],
                        Term::BvXor(a, b) => vec![OP_BVXOR, child(a), child(b)],
                        Term::BvAnd(a, b) => vec![OP_BVAND, child(a), child(b)],
                        Term::BvUlt(a, b) => vec![OP_BVULT, child(a), child(b)],
                        Term::BvUle(a, b) => vec![OP_BVULE, child(a), child(b)],
                        Term::BvSelect(c, t, e) => {
                            vec![OP_BVSELECT, child(c), child(t), child(e)]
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
                        } => vec![
                            OP_FOLD,
                            self.intern_symbol(recurrence),
                            self.intern_symbol(memory),
                            child(low),
                            child(high),
                            child(init),
                            self.intern_symbol(step_var),
                            self.intern_symbol(acc_var),
                            child(step),
                        ],
                    };
                    let index = self.intern_node(operands);
                    memo.insert(term as *const Term, index);
                }
            }
        }
        *memo
            .get(&(root as *const Term))
            .expect("the root is always interned")
    }

    /// Encode the tables as CBOR values — the shared shape of every
    /// document in the family.
    pub fn symbols_value(&self) -> Value {
        Value::Array(
            self.symbols
                .iter()
                .map(|s| Value::text(s.clone()))
                .collect(),
        )
    }
    pub fn terms_value(&self) -> Value {
        Value::Array(
            self.nodes
                .iter()
                .map(|node| Value::Array(node.iter().map(|o| Value::Uint(*o)).collect()))
                .collect(),
        )
    }
}

// ---------------------------------------------------------------------------
// Validation and reconstruction.
// ---------------------------------------------------------------------------

/// Validated document tables.  Construction is only through `validate`,
/// which enforces every canonicality rule of the format.
pub struct Tables {
    pub symbols: Vec<String>,
    /// Typed operand arrays, op first.
    pub nodes: Vec<Vec<u64>>,
}

impl Tables {
    /// Validate raw tables and the set of node indices the document's
    /// payload actually references.  `roots` must include every node any
    /// payload field references; symbols referenced by the payload
    /// directly must appear in `payload_symbols`.
    pub fn validate(
        symbols: Vec<String>,
        nodes: Vec<Vec<u64>>,
        roots: &[u64],
        payload_symbols: &[u64],
    ) -> Result<Tables, String> {
        // Symbol table: text, no duplicates.  Duplicates are impossible
        // in a first-use-order canonical table.
        {
            let mut seen = std::collections::HashSet::new();
            for symbol in &symbols {
                if !seen.insert(symbol.as_str()) {
                    return Err(format!("duplicate symbol '{symbol}' is not canonical"));
                }
            }
        }
        // Nodes: known op, exact arity, operand discipline.
        let mut structural: HashMap<Vec<u8>, usize> = HashMap::new();
        for (index, node) in nodes.iter().enumerate() {
            let (op, operands) = node.split_first().ok_or("empty term node")?;
            let spec = op_spec(*op).ok_or(format!("unknown term op {op}"))?;
            if node.len() != spec.arity {
                return Err(format!(
                    "term node {index} op {op} has {} operands, expected {}",
                    node.len() - 1,
                    spec.arity - 1
                ));
            }
            for (position, (kind, operand)) in spec.operands.iter().zip(operands.iter()).enumerate()
            {
                match kind {
                    Operand::Child => {
                        if *operand >= index as u64 {
                            return Err(format!(
                                "term node {index} operand {position} references {operand}: \
                                 children must be strictly earlier (topological order)"
                            ));
                        }
                    }
                    Operand::Sym => {
                        if *operand as usize >= symbols.len() {
                            return Err(format!(
                                "term node {index} operand {position} references missing symbol {operand}"
                            ));
                        }
                    }
                    Operand::Sort => {
                        sort_from_id(*operand)
                            .map_err(|e| format!("term node {index} operand {position}: {e}"))?;
                    }
                    Operand::Imm => {}
                }
            }
            let mut key: Vec<u8> = Vec::new();
            for operand in node {
                key.extend_from_slice(&operand.to_be_bytes());
            }
            if structural.insert(key, index).is_some() {
                return Err(format!(
                    "term node {index} duplicates an earlier node: not hash-consed"
                ));
            }
        }
        // Reachability: mark everything below the payload roots; any
        // unmarked node is garbage a canonical document cannot carry.
        {
            let mut reachable = vec![false; nodes.len()];
            let mut stack: Vec<u64> = Vec::new();
            for root in roots {
                if *root as usize >= nodes.len() {
                    return Err(format!("payload references missing term node {root}"));
                }
                stack.push(*root);
            }
            while let Some(index) = stack.pop() {
                if reachable[index as usize] {
                    continue;
                }
                reachable[index as usize] = true;
                let node = &nodes[index as usize];
                let spec = op_spec(node[0]).expect("validated op");
                for (kind, operand) in spec.operands.iter().zip(node[1..].iter()) {
                    if *kind == Operand::Child {
                        stack.push(*operand);
                    }
                }
            }
            if let Some(garbage) = reachable.iter().position(|r| !*r) {
                return Err(format!("term node {garbage} is unreachable: not canonical"));
            }
        }
        // Sort discipline, bottom-up — exactly the rules ill-sorted
        // evidence has always been rejected by: this is validation of the
        // certificate, never checker logic.
        validate_sorts(&nodes)?;
        // Symbols: payload references in bounds, and every symbol must be
        // used — by the payload or by a (reachable, hence any) node.
        {
            let mut used = vec![false; symbols.len()];
            for symbol in payload_symbols {
                if *symbol as usize >= symbols.len() {
                    return Err(format!("payload references missing symbol {symbol}"));
                }
                used[*symbol as usize] = true;
            }
            for node in &nodes {
                let spec = op_spec(node[0]).expect("validated op");
                for (kind, operand) in spec.operands.iter().zip(node[1..].iter()) {
                    if *kind == Operand::Sym {
                        used[*operand as usize] = true;
                    }
                }
            }
            if let Some(garbage) = used.iter().position(|u| !*u) {
                return Err(format!("symbol {garbage} is never used: not canonical"));
            }
        }
        Ok(Tables { symbols, nodes })
    }

    /// Reconstruct an in-memory term, sharing structure exactly as the
    /// table does — the decode side of hash-consing, so size blows up
    /// in neither direction.
    pub fn reconstruct(&self, root: u64) -> Result<Rc<Term>, String> {
        if root as usize >= self.nodes.len() {
            return Err(format!("term node {root} missing"));
        }
        let mut built: Vec<Option<Rc<Term>>> = vec![None; self.nodes.len()];
        // Topological order means a plain forward sweep has every child
        // ready when its parent is built.
        for index in 0..self.nodes.len() {
            let node = &self.nodes[index];
            let spec = op_spec(node[0]).expect("validated op");
            let mut children: Vec<Rc<Term>> = Vec::new();
            let mut immediates: Vec<u64> = Vec::new();
            let mut syms: Vec<&str> = Vec::new();
            let mut sorts: Vec<Sort> = Vec::new();
            for (kind, operand) in spec.operands.iter().zip(node[1..].iter()) {
                match kind {
                    Operand::Child => children.push(
                        built[*operand as usize]
                            .clone()
                            .expect("topological: child built first"),
                    ),
                    Operand::Imm => immediates.push(*operand),
                    Operand::Sym => syms.push(&self.symbols[*operand as usize]),
                    Operand::Sort => sorts.push(sort_from_id(*operand)?),
                }
            }
            let mut child_iter = children.into_iter();
            let mut next_child = &mut || child_iter.next().expect("operand count validated");
            let term = match node[0] {
                OP_NATLIT => Term::NatLit(immediates[0]),
                OP_BVLIT => Term::BvLit(sorts[0], immediates[0]),
                OP_VAR => Term::Var(crate::cert::intern(syms[0]), sorts[0]),
                OP_NATSCALE => Term::NatScale(immediates[0], next_child()),
                OP_NATDIV => Term::NatDiv(immediates[0], next_child()),
                OP_ZEXT => Term::Zext(sorts[0], next_child()),
                OP_TRUNC => Term::Trunc(sorts[0], next_child()),
                OP_NATTOBV => Term::NatToBv(sorts[0], next_child()),
                OP_BVTONAT => Term::BvToNat(next_child()),
                OP_BVSHR => Term::BvShr(next_child(), immediates[0] as u32),
                OP_LOAD8 => Term::Load8(crate::cert::intern(syms[0]), next_child()),
                OP_NATADD => Term::NatAdd(next_child(), next_child()),
                OP_NATSUB => Term::NatSub(next_child(), next_child()),
                OP_BVADD => Term::BvAdd(next_child(), next_child()),
                OP_BVSUB => Term::BvSub(next_child(), next_child()),
                OP_BVXOR => Term::BvXor(next_child(), next_child()),
                OP_BVAND => Term::BvAnd(next_child(), next_child()),
                OP_BVULT => Term::BvUlt(next_child(), next_child()),
                OP_BVULE => Term::BvUle(next_child(), next_child()),
                OP_BVSELECT => Term::BvSelect(next_child(), next_child(), next_child()),
                OP_FOLD => Term::Fold {
                    recurrence: crate::cert::intern(syms[0]),
                    memory: crate::cert::intern(syms[1]),
                    low: next_child(),
                    high: next_child(),
                    init: next_child(),
                    step_var: crate::cert::intern(syms[2]),
                    acc_var: crate::cert::intern(syms[3]),
                    step: next_child(),
                },
                other => unreachable!("validated op {other}"),
            };
            built[index] = Some(Rc::new(term));
        }
        Ok(built[root as usize].clone().expect("root built"))
    }

    /// Reconstruct directly into the global construction arena - the
    /// audit-side decode path.  The constructors are pure hash-consing
    /// (never simplification), so the reconstruction is exact, and
    /// maximal sharing in the table lands as shared ids.
    pub fn reconstruct_global(&self, root: u64) -> Result<crate::arena::TermId, String> {
        if root as usize >= self.nodes.len() {
            return Err(format!("term node {root} missing"));
        }
        let mut built: Vec<Option<crate::arena::TermId>> = vec![None; self.nodes.len()];
        for index in 0..self.nodes.len() {
            let node = &self.nodes[index];
            let spec = op_spec(node[0]).expect("validated op");
            let mut children: Vec<crate::arena::TermId> = Vec::new();
            let mut immediates: Vec<u64> = Vec::new();
            let mut syms: Vec<&str> = Vec::new();
            let mut sorts: Vec<Sort> = Vec::new();
            for (kind, operand) in spec.operands.iter().zip(node[1..].iter()) {
                match kind {
                    Operand::Child => children
                        .push(built[*operand as usize].expect("topological: child built first")),
                    Operand::Imm => immediates.push(*operand),
                    Operand::Sym => syms.push(&self.symbols[*operand as usize]),
                    Operand::Sort => sorts.push(sort_from_id(*operand)?),
                }
            }
            let mut child_iter = children.into_iter();
            let mut next_child = &mut || child_iter.next().expect("operand count validated");
            let id = match node[0] {
                OP_NATLIT => crate::arena::gnat_lit(immediates[0]),
                OP_BVLIT => crate::arena::gbv_lit(sorts[0], immediates[0]),
                OP_VAR => crate::arena::gvar(syms[0], sorts[0]),
                OP_NATSCALE => crate::arena::gnat_scale(immediates[0], next_child()),
                OP_NATDIV => crate::arena::gnat_div(immediates[0], next_child()),
                OP_ZEXT => crate::arena::gzext(sorts[0], next_child()),
                OP_TRUNC => crate::arena::gtrunc(sorts[0], next_child()),
                OP_NATTOBV => crate::arena::gnat_to_bv(sorts[0], next_child()),
                OP_BVTONAT => crate::arena::gbv_to_nat(next_child()),
                OP_BVSHR => crate::arena::gbv_shr(next_child(), immediates[0] as u32),
                OP_LOAD8 => crate::arena::gload8(syms[0], next_child()),
                OP_NATADD => crate::arena::gnat_add(next_child(), next_child()),
                OP_NATSUB => crate::arena::gnat_sub(next_child(), next_child()),
                OP_BVADD => crate::arena::gbv_add(next_child(), next_child()),
                OP_BVSUB => crate::arena::gbv_sub(next_child(), next_child()),
                OP_BVXOR => crate::arena::gbv_xor(next_child(), next_child()),
                OP_BVAND => crate::arena::gbv_and(next_child(), next_child()),
                OP_BVULT => crate::arena::gbv_ult(next_child(), next_child()),
                OP_BVULE => crate::arena::gbv_ule(next_child(), next_child()),
                OP_BVSELECT => crate::arena::gbv_select(next_child(), next_child(), next_child()),
                OP_FOLD => crate::arena::gfold(
                    syms[0],
                    syms[1],
                    next_child(),
                    next_child(),
                    next_child(),
                    syms[2],
                    syms[3],
                    next_child(),
                ),
                other => unreachable!("validated op {other}"),
            };
            built[index] = Some(id);
        }
        built[root as usize].ok_or_else(|| format!("term node {root} missing"))
    }

    /// Decode a comparison triple directly into the arena form.
    pub fn reconstruct_cmp_global(
        &self,
        cmpop: u64,
        a: u64,
        b: u64,
    ) -> Result<crate::arena_logic::ANatCmp, String> {
        use crate::arena_logic::ANatCmp;
        let x = self.reconstruct_global(a)?;
        let y = self.reconstruct_global(b)?;
        match cmpop {
            CMP_LE => Ok(ANatCmp::Le(x, y)),
            CMP_LT => Ok(ANatCmp::Lt(x, y)),
            CMP_EQ => Ok(ANatCmp::Eq(x, y)),
            other => Err(format!("unknown comparison op {other}")),
        }
    }
}

/// The sort of every node, computed bottom-up over the topological
/// table, enforcing the sortedness discipline ill-sorted evidence is
/// invalid under.  Kept in exact correspondence with the rules the
/// JSON-era checker enforced per DAG node.
fn validate_sorts(nodes: &[Vec<u64>]) -> Result<(), String> {
    let mut sorts: Vec<Sort> = Vec::with_capacity(nodes.len());
    for node in nodes {
        let sort_of = |child: u64| -> Sort {
            // Topological order was validated before this pass.
            sorts[child as usize]
        };
        let binary = |a: u64, b: u64, what: &str| -> Result<(), String> {
            if sort_of(a) != sort_of(b) {
                return Err(format!("{what}: operand sort mismatch"));
            }
            Ok(())
        };
        let op = node[0];
        let operands = &node[1..];
        let sort = match op {
            OP_NATLIT => Sort::Nat,
            // Operand positions differ per op: bvlit is [sort, value]
            // while var is [name, sort].
            OP_BVLIT => sort_from_id(operands[0])?,
            OP_VAR => sort_from_id(operands[1])?,
            OP_NATADD | OP_NATSUB => {
                binary(operands[0], operands[1], "natural arithmetic")?;
                if sort_of(operands[0]) != Sort::Nat {
                    return Err("natural arithmetic on non-natural operand".into());
                }
                Sort::Nat
            }
            OP_NATSCALE => {
                if sort_of(operands[1]) != Sort::Nat {
                    return Err("scaling a non-natural term".into());
                }
                Sort::Nat
            }
            OP_NATDIV => {
                if sort_of(operands[1]) != Sort::Nat {
                    return Err("dividing a non-natural term".into());
                }
                if operands[0] == 0 {
                    return Err("division by a zero constant".into());
                }
                Sort::Nat
            }
            OP_ZEXT => {
                let from = sort_of(operands[1])
                    .bv_width()
                    .ok_or("zext of a non-bitvector")?;
                let to = sort_from_id(operands[0])?;
                let to_width = to.bv_width().ok_or("zext to a non-bitvector")?;
                if to_width <= from {
                    return Err(format!("zext must widen ({from} to {to_width})"));
                }
                to
            }
            OP_TRUNC => {
                let from = sort_of(operands[1])
                    .bv_width()
                    .ok_or("trunc of a non-bitvector")?;
                let to = sort_from_id(operands[0])?;
                let to_width = to.bv_width().ok_or("trunc to a non-bitvector")?;
                if to_width >= from {
                    return Err(format!("trunc must narrow ({from} to {to_width})"));
                }
                to
            }
            OP_NATTOBV => {
                if sort_of(operands[1]) != Sort::Nat {
                    return Err("nat-to-bv of a non-natural".into());
                }
                let to = sort_from_id(operands[0])?;
                if to.bv_width().is_none() {
                    return Err("nat-to-bv into a non-bitvector".into());
                }
                to
            }
            OP_BVADD | OP_BVSUB | OP_BVXOR | OP_BVAND => {
                binary(operands[0], operands[1], "bitvector arithmetic")?;
                if sort_of(operands[0]).bv_width().is_none() {
                    return Err("bitvector arithmetic on naturals".into());
                }
                sort_of(operands[0])
            }
            OP_BVULT | OP_BVULE => {
                binary(operands[0], operands[1], "unsigned bitvector comparison")?;
                if sort_of(operands[0]).bv_width().is_none() {
                    return Err("unsigned comparison on naturals".into());
                }
                sort_of(operands[0])
            }
            OP_BVSELECT => {
                if sort_of(operands[0]).bv_width().is_none() {
                    return Err("select condition is not a bitvector".into());
                }
                if sort_of(operands[1]) != sort_of(operands[2])
                    || sort_of(operands[1]).bv_width().is_none()
                {
                    return Err("select branches must share one bitvector sort".into());
                }
                sort_of(operands[1])
            }
            OP_BVTONAT => {
                if sort_of(operands[0]).bv_width().is_none() {
                    return Err("bv-to-nat of a non-bitvector".into());
                }
                Sort::Nat
            }
            OP_BVSHR => {
                let width = sort_of(operands[0])
                    .bv_width()
                    .ok_or("shift of a non-bitvector")?;
                if operands[1] >= width as u64 {
                    return Err("shift amount meets or exceeds the width".into());
                }
                sort_of(operands[0])
            }
            OP_LOAD8 => {
                if sort_of(operands[1]) != Sort::Nat {
                    return Err("memory index is not a natural".into());
                }
                Sort::Bv8
            }
            OP_FOLD => {
                if sort_of(operands[2]) != Sort::Nat || sort_of(operands[3]) != Sort::Nat {
                    return Err("fold bounds must be naturals".into());
                }
                sort_of(operands[7])
            }
            other => return Err(format!("unknown term op {other}")),
        };
        sorts.push(sort);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Table extraction from CBOR values — shared shape parsing.
// ---------------------------------------------------------------------------

pub fn parse_symbols(value: &Value) -> Result<Vec<String>, String> {
    let items = value.as_array().ok_or("symbols is not an array")?;
    let mut symbols = Vec::with_capacity(items.len());
    for item in items {
        symbols.push(
            item.as_text()
                .ok_or("symbol entry is not text")?
                .to_string(),
        );
    }
    Ok(symbols)
}

pub fn parse_nodes(value: &Value) -> Result<Vec<Vec<u64>>, String> {
    let items = value.as_array().ok_or("terms table is not an array")?;
    let mut nodes = Vec::with_capacity(items.len());
    for item in items {
        let operands = item.as_array().ok_or("term node is not an array")?;
        let mut node = Vec::with_capacity(operands.len());
        for operand in operands {
            node.push(
                operand
                    .as_uint()
                    .ok_or("term operand is not an unsigned integer")?,
            );
        }
        nodes.push(node);
    }
    Ok(nodes)
}

/// Encode a `(cmpop, a, b)` triple as a CBOR value.
pub fn cmp_value(cmpop: u64, a: u64, b: u64) -> Value {
    Value::Array(vec![Value::Uint(cmpop), Value::Uint(a), Value::Uint(b)])
}

/// Parse a comparison triple.
pub fn parse_cmp(value: &Value) -> Result<(u64, u64, u64), String> {
    let items = value.as_array().ok_or("comparison is not an array")?;
    if items.len() != 3 {
        return Err("comparison must have exactly three operands".into());
    }
    let cmpop = items[0]
        .as_uint()
        .ok_or("comparison op is not an integer")?;
    let a = items[1]
        .as_uint()
        .ok_or("comparison operand is not an integer")?;
    let b = items[2]
        .as_uint()
        .ok_or("comparison operand is not an integer")?;
    Ok((cmpop, a, b))
}

// ---------------------------------------------------------------------------
// Document layer: evidence, certificate, contract, evidence input.
// Everything here is mechanical transcription; semantic validation
// (region well-formedness, domain ordering, digest comparison) stays in
// cert.rs exactly where the JSON epoch had it.
// ---------------------------------------------------------------------------

use crate::proof::{BvFact, LoopEvidence, MapFact, MemoryFact, NatFact};

fn uint_at(value: &Value, what: &str) -> Result<u64, String> {
    value
        .as_uint()
        .ok_or_else(|| format!("{what} is not an unsigned integer"))
}

fn require_key<'a>(map: &'a Value, key: u64, what: &str) -> Result<&'a Value, String> {
    map.get(key).ok_or_else(|| format!("{what} missing"))
}

fn digest_bytes(value: &Value, what: &str) -> Result<[u8; 32], String> {
    let bytes = value
        .as_bytes()
        .ok_or_else(|| format!("{what} is not a byte string"))?;
    if bytes.len() != 32 {
        return Err(format!(
            "{what} is {} bytes, not a sha256 digest",
            bytes.len()
        ));
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(bytes);
    Ok(out)
}

// ---- loop evidence ----

fn intern_memory_fact(assembly: &mut Assembler, fact: &MemoryFact) -> Value {
    let dst = assembly.intern_global(fact.dst);
    let src = assembly.intern_global(fact.src);
    let len = assembly.intern_global(fact.len);
    Value::Array(vec![Value::Uint(dst), Value::Uint(src), Value::Uint(len)])
}

fn intern_map_fact(assembly: &mut Assembler, fact: &MapFact) -> Value {
    let dst = assembly.intern_global(fact.dst);
    let len = assembly.intern_global(fact.len);
    let var = assembly.intern_symbol(fact.var);
    let expr = assembly.intern_global(fact.expr);
    Value::Array(vec![
        Value::Uint(dst),
        Value::Uint(len),
        Value::Uint(var),
        Value::Uint(expr),
    ])
}

fn intern_evidence(assembly: &mut Assembler, evidence: &LoopEvidence) -> Value {
    let iter = assembly.intern_symbol(evidence.iter);
    let bounds: Vec<Value> = evidence
        .bounds
        .iter()
        .map(|cmp| {
            let (op, a, b) = assembly.intern_cmp_global(cmp);
            cmp_value(op, a, b)
        })
        .collect();
    let nats: Vec<Value> = evidence
        .nats
        .iter()
        .map(|fact| {
            let node = assembly.intern_global(fact.value);
            Value::Array(vec![Value::Uint(fact.reg as u64), Value::Uint(node)])
        })
        .collect();
    let bvs: Vec<Value> = evidence
        .bvs
        .iter()
        .map(|fact| {
            let node = assembly.intern_global(fact.value);
            Value::Array(vec![Value::Uint(fact.reg as u64), Value::Uint(node)])
        })
        .collect();
    let memory: Vec<Value> = evidence
        .memory
        .iter()
        .map(|fact| intern_memory_fact(assembly, fact))
        .collect();
    let maps: Vec<Value> = evidence
        .maps
        .iter()
        .map(|fact| intern_map_fact(assembly, fact))
        .collect();
    let measure = assembly.intern_global(evidence.measure);
    let (lop, la, lb) = assembly.intern_cmp_global(&evidence.measure_lower);
    Value::Map(vec![
        (Value::Uint(1), Value::Uint(evidence.head as u64)),
        (Value::Uint(2), Value::Uint(iter)),
        (Value::Uint(3), Value::Array(bounds)),
        (Value::Uint(4), Value::Array(nats)),
        (Value::Uint(5), Value::Array(bvs)),
        (Value::Uint(6), Value::Array(memory)),
        (Value::Uint(7), Value::Array(maps)),
        (Value::Uint(8), Value::Uint(measure)),
        (Value::Uint(9), cmp_value(lop, la, lb)),
    ])
}

/// Index-level evidence: the payload parsed structurally, before table
/// validation and reconstruction.  Collecting the roots here is what
/// lets validation reject unreachable garbage.
struct EvidenceIdx {
    head: u64,
    iter: u64,
    bounds: Vec<(u64, u64, u64)>,
    nats: Vec<(u64, u64)>,
    bvs: Vec<(u64, u64)>,
    memory: Vec<(u64, u64, u64)>,
    maps: Vec<(u64, u64, u64, u64)>,
    measure: u64,
    measure_lower: (u64, u64, u64),
}

impl EvidenceIdx {
    fn roots(&self) -> Vec<u64> {
        let mut roots = Vec::new();
        for (_, a, b) in self
            .bounds
            .iter()
            .chain(std::iter::once(&self.measure_lower))
        {
            roots.push(*a);
            roots.push(*b);
        }
        for (_, node) in self.nats.iter().chain(self.bvs.iter()) {
            roots.push(*node);
        }
        for (dst, src, len) in &self.memory {
            roots.extend_from_slice(&[*dst, *src, *len]);
        }
        for (dst, len, _, expr) in &self.maps {
            roots.extend_from_slice(&[*dst, *len, *expr]);
        }
        roots.push(self.measure);
        roots
    }
    fn symbols(&self) -> Vec<u64> {
        let mut symbols = vec![self.iter];
        for (_, _, var, _) in &self.maps {
            symbols.push(*var);
        }
        symbols
    }
}

fn parse_reg_facts(value: Option<&Value>, what: &str) -> Result<Vec<(u64, u64)>, String> {
    let mut facts = Vec::new();
    if let Some(value) = value {
        for item in value
            .as_array()
            .ok_or_else(|| format!("{what} is not an array"))?
        {
            let pair = item
                .as_array()
                .ok_or_else(|| format!("{what} fact is not a pair"))?;
            if pair.len() != 2 {
                return Err(format!("{what} fact must be a pair"));
            }
            facts.push((uint_at(&pair[0], what)?, uint_at(&pair[1], what)?));
        }
    }
    Ok(facts)
}

fn parse_memory_facts_idx(
    value: Option<&Value>,
    what: &str,
) -> Result<Vec<(u64, u64, u64)>, String> {
    let mut facts = Vec::new();
    if let Some(value) = value {
        for item in value
            .as_array()
            .ok_or_else(|| format!("{what} is not an array"))?
        {
            let triple = item
                .as_array()
                .ok_or_else(|| format!("{what} fact is not a triple"))?;
            if triple.len() != 3 {
                return Err(format!("{what} fact must be a triple"));
            }
            facts.push((
                uint_at(&triple[0], what)?,
                uint_at(&triple[1], what)?,
                uint_at(&triple[2], what)?,
            ));
        }
    }
    Ok(facts)
}

fn parse_evidence_idx(value: &Value) -> Result<EvidenceIdx, String> {
    let head = uint_at(require_key(value, 1, "evidence head")?, "evidence head")?;
    let iter = uint_at(require_key(value, 2, "evidence iter")?, "evidence iter")?;
    let mut bounds = Vec::new();
    for item in require_key(value, 3, "evidence bounds")?
        .as_array()
        .ok_or("evidence bounds is not an array")?
    {
        bounds.push(parse_cmp(item)?);
    }
    let nats = parse_reg_facts(value.get(4), "evidence nat")?;
    let bvs = parse_reg_facts(value.get(5), "evidence bv")?;
    let memory = parse_memory_facts_idx(value.get(6), "evidence memory")?;
    let mut maps = Vec::new();
    if let Some(value) = value.get(7) {
        for item in value.as_array().ok_or("evidence maps is not an array")? {
            let quad = item
                .as_array()
                .ok_or("evidence map fact is not a quadruple")?;
            if quad.len() != 4 {
                return Err("evidence map fact must be a quadruple".into());
            }
            maps.push((
                uint_at(&quad[0], "evidence map")?,
                uint_at(&quad[1], "evidence map")?,
                uint_at(&quad[2], "evidence map")?,
                uint_at(&quad[3], "evidence map")?,
            ));
        }
    }
    let measure = uint_at(
        require_key(value, 8, "evidence measure")?,
        "evidence measure",
    )?;
    let measure_lower = parse_cmp(require_key(value, 9, "evidence measure lower bound")?)?;
    Ok(EvidenceIdx {
        head,
        iter,
        bounds,
        nats,
        bvs,
        memory,
        maps,
        measure,
        measure_lower,
    })
}

fn reconstruct_evidence(idx: &EvidenceIdx, tables: &Tables) -> Result<LoopEvidence, String> {
    let iter_sym = tables
        .symbols
        .get(idx.iter as usize)
        .ok_or("evidence iter symbol missing")?;
    let iter: &'static str = crate::cert::intern(iter_sym);
    let mut bounds = Vec::new();
    for (op, a, b) in &idx.bounds {
        bounds.push(tables.reconstruct_cmp_global(*op, *a, *b)?);
    }
    let mut nats = Vec::new();
    for (reg, node) in &idx.nats {
        nats.push(NatFact {
            reg: *reg as u8,
            value: tables.reconstruct_global(*node)?,
        });
    }
    let mut bvs = Vec::new();
    for (reg, node) in &idx.bvs {
        bvs.push(BvFact {
            reg: *reg as u8,
            value: tables.reconstruct_global(*node)?,
        });
    }
    let mut memory = Vec::new();
    for (dst, src, len) in &idx.memory {
        memory.push(MemoryFact {
            dst: tables.reconstruct_global(*dst)?,
            src: tables.reconstruct_global(*src)?,
            len: tables.reconstruct_global(*len)?,
        });
    }
    let mut maps = Vec::new();
    for (dst, len, var, expr) in &idx.maps {
        let var_sym = tables
            .symbols
            .get(*var as usize)
            .ok_or("evidence map variable symbol missing")?;
        maps.push(MapFact {
            dst: tables.reconstruct_global(*dst)?,
            len: tables.reconstruct_global(*len)?,
            var: crate::cert::intern(var_sym),
            expr: tables.reconstruct_global(*expr)?,
        });
    }
    Ok(LoopEvidence {
        head: idx.head as usize,
        iter,
        bounds,
        nats,
        bvs,
        memory,
        maps,
        measure: tables.reconstruct_global(idx.measure)?,
        measure_lower: tables.reconstruct_cmp_global(
            idx.measure_lower.0,
            idx.measure_lower.1,
            idx.measure_lower.2,
        )?,
    })
}

// ---- shared structural helpers for regions and fact lists ----

fn encode_region(assembly: &mut Assembler, region: &RegionDoc) -> Value {
    let memory = assembly.intern_symbol(&region.memory);
    let base = assembly.intern_term(&region.base);
    let length = assembly.intern_term(&region.length);
    Value::Map(vec![
        (Value::Uint(1), Value::Uint(memory)),
        (Value::Uint(2), Value::Uint(base)),
        (Value::Uint(3), Value::Uint(length)),
        (Value::Uint(4), Value::Bool(region.readable)),
        (Value::Uint(5), Value::Bool(region.writable)),
        (Value::Uint(6), Value::Bool(region.initialized)),
    ])
}

/// Mechanical region shape — the semantic Region::new validation happens
/// in cert.rs exactly as in the JSON epoch.
#[derive(Clone)]
pub struct RegionDoc {
    pub memory: String,
    pub base: Rc<Term>,
    pub length: Rc<Term>,
    pub readable: bool,
    pub writable: bool,
    pub initialized: bool,
}

struct RegionIdx {
    memory: u64,
    base: u64,
    length: u64,
    readable: bool,
    writable: bool,
    initialized: bool,
}

fn parse_region_idx(value: &Value) -> Result<RegionIdx, String> {
    Ok(RegionIdx {
        memory: uint_at(require_key(value, 1, "region memory")?, "region memory")?,
        base: uint_at(require_key(value, 2, "region base")?, "region base")?,
        length: uint_at(require_key(value, 3, "region length")?, "region length")?,
        readable: require_key(value, 4, "region readable")?
            .as_bool()
            .ok_or("region readable is not a boolean")?,
        writable: require_key(value, 5, "region writable")?
            .as_bool()
            .ok_or("region writable is not a boolean")?,
        initialized: require_key(value, 6, "region initialized")?
            .as_bool()
            .ok_or("region initialized is not a boolean")?,
    })
}

fn reconstruct_region(idx: &RegionIdx, tables: &Tables) -> Result<RegionDoc, String> {
    let memory = tables
        .symbols
        .get(idx.memory as usize)
        .ok_or("region memory symbol missing")?
        .clone();
    Ok(RegionDoc {
        memory,
        base: tables.reconstruct(idx.base)?,
        length: tables.reconstruct(idx.length)?,
        readable: idx.readable,
        writable: idx.writable,
        initialized: idx.initialized,
    })
}

/// A memory fact with shared-rc terms — the document layer's uniform shape.
#[derive(Clone)]
pub struct MemoryFactDoc {
    pub dst: Rc<Term>,
    pub src: Rc<Term>,
    pub len: Rc<Term>,
}

/// A map fact with shared-rc terms.
#[derive(Clone)]
pub struct MapFactDoc {
    pub dst: Rc<Term>,
    pub len: Rc<Term>,
    pub var: String,
    pub expr: Rc<Term>,
}

// ---- the certificate document ----

#[derive(Clone)]
pub struct CertificateDoc {
    pub artifact_sha256: [u8; 32],
    pub contract_sha256: [u8; 32],
    pub model_sha256: [u8; 32],
    pub entry: String,
    pub evidence: LoopEvidence,
    pub additional_evidence: Vec<LoopEvidence>,
    pub composition: Option<CompositionDoc>,
}

#[derive(Clone)]
pub struct CompositionDoc {
    pub entry_span: (usize, usize),
    pub callees: Vec<CalleeDoc>,
}

#[derive(Clone)]
pub struct CalleeDoc {
    pub entry: String,
    pub span: (usize, usize),
    pub certificate: Vec<u8>,
    pub contract: Vec<u8>,
}

fn encode_span(span: (usize, usize)) -> Value {
    Value::Array(vec![Value::Uint(span.0 as u64), Value::Uint(span.1 as u64)])
}

fn parse_span(value: &Value, what: &str) -> Result<(usize, usize), String> {
    let pair = value
        .as_array()
        .ok_or_else(|| format!("{what} is not a pair"))?;
    if pair.len() != 2 {
        return Err(format!("{what} must be a pair"));
    }
    Ok((
        uint_at(&pair[0], what)? as usize,
        uint_at(&pair[1], what)? as usize,
    ))
}

pub fn encode_certificate(doc: &CertificateDoc) -> Result<Vec<u8>, String> {
    let mut assembly = Assembler::new();
    let entry = assembly.intern_symbol(&doc.entry);
    let evidence = intern_evidence(&mut assembly, &doc.evidence);
    let additional: Vec<Value> = doc
        .additional_evidence
        .iter()
        .map(|evidence| intern_evidence(&mut assembly, evidence))
        .collect();
    let mut entries = vec![
        (Value::Uint(1), Value::Uint(CERTIFICATE_FORMAT_VERSION)),
        (Value::Uint(2), Value::Bytes(doc.artifact_sha256.to_vec())),
        (Value::Uint(3), Value::Bytes(doc.contract_sha256.to_vec())),
        (Value::Uint(4), Value::Bytes(doc.model_sha256.to_vec())),
        (Value::Uint(5), Value::Uint(entry)),
        (Value::Uint(6), assembly.symbols_value()),
        (Value::Uint(7), assembly.terms_value()),
        (Value::Uint(8), evidence),
        (Value::Uint(9), Value::Array(additional)),
    ];
    if let Some(composition) = &doc.composition {
        let callees: Vec<Value> = composition
            .callees
            .iter()
            .map(|callee| {
                Value::Map(vec![
                    (Value::Uint(1), Value::text(callee.entry.clone())),
                    (Value::Uint(2), encode_span(callee.span)),
                    (Value::Uint(3), Value::Bytes(callee.certificate.clone())),
                    (Value::Uint(4), Value::Bytes(callee.contract.clone())),
                ])
            })
            .collect();
        entries.push((
            Value::Uint(10),
            Value::Map(vec![
                (Value::Uint(1), encode_span(composition.entry_span)),
                (Value::Uint(2), Value::Array(callees)),
            ]),
        ));
    }
    crate::cbor::encode(&Value::Map(entries))
}

pub fn decode_certificate(bytes: &[u8]) -> Result<CertificateDoc, String> {
    let value = crate::cbor::decode(bytes)
        .map_err(|e| format!("certificate is not canonical CBOR: {e}"))?;
    let version = uint_at(
        require_key(&value, 1, "certificate format version")?,
        "format version",
    )?;
    if version != CERTIFICATE_FORMAT_VERSION {
        return Err(format!(
            "certificate format version {version} is not {CERTIFICATE_FORMAT_VERSION}"
        ));
    }
    let artifact_sha256 = digest_bytes(
        require_key(&value, 2, "artifact digest")?,
        "artifact digest",
    )?;
    let contract_sha256 = digest_bytes(
        require_key(&value, 3, "contract digest")?,
        "contract digest",
    )?;
    let model_sha256 = digest_bytes(require_key(&value, 4, "model digest")?, "model digest")?;
    let entry_sym = uint_at(require_key(&value, 5, "entry")?, "entry")?;
    let symbols = parse_symbols(require_key(&value, 6, "symbols")?)?;
    let nodes = parse_nodes(require_key(&value, 7, "terms")?)?;
    let evidence_idx = parse_evidence_idx(require_key(&value, 8, "evidence")?)?;
    let mut additional_idx = Vec::new();
    for item in require_key(&value, 9, "additional evidence")?
        .as_array()
        .ok_or("additional evidence is not an array")?
    {
        additional_idx.push(parse_evidence_idx(item)?);
    }
    // Collect validation roots across every evidence bundle.
    let mut roots = evidence_idx.roots();
    let mut payload_symbols = evidence_idx.symbols();
    payload_symbols.push(entry_sym);
    for idx in &additional_idx {
        roots.extend(idx.roots());
        payload_symbols.extend(idx.symbols());
    }
    let tables = Tables::validate(symbols, nodes, &roots, &payload_symbols)?;
    let entry = tables
        .symbols
        .get(entry_sym as usize)
        .ok_or("entry symbol missing")?
        .clone();
    let evidence = reconstruct_evidence(&evidence_idx, &tables)?;
    let mut additional_evidence = Vec::new();
    for idx in &additional_idx {
        additional_evidence.push(reconstruct_evidence(idx, &tables)?);
    }
    let composition = match value.get(10) {
        Some(composition) => {
            let entry_span = parse_span(
                require_key(composition, 1, "composition entry span")?,
                "composition entry span",
            )?;
            let mut callees = Vec::new();
            for item in require_key(composition, 2, "composition callees")?
                .as_array()
                .ok_or("composition callees is not an array")?
            {
                let entry = require_key(item, 1, "callee entry")?
                    .as_text()
                    .ok_or("callee entry is not text")?
                    .to_string();
                let span = parse_span(require_key(item, 2, "callee span")?, "callee span")?;
                let certificate = require_key(item, 3, "callee certificate")?
                    .as_bytes()
                    .ok_or("callee certificate is not a byte string")?
                    .to_vec();
                let contract = require_key(item, 4, "callee contract")?
                    .as_bytes()
                    .ok_or("callee contract is not a byte string")?
                    .to_vec();
                callees.push(CalleeDoc {
                    entry,
                    span,
                    certificate,
                    contract,
                });
            }
            Some(CompositionDoc {
                entry_span,
                callees,
            })
        }
        None => None,
    };
    Ok(CertificateDoc {
        artifact_sha256,
        contract_sha256,
        model_sha256,
        entry,
        evidence,
        additional_evidence,
        composition,
    })
}

// ---- the audit contract document ----

#[derive(Clone)]
pub struct ContractDoc {
    pub entry: String,
    pub abi: Vec<(u8, Rc<Term>)>,
    pub length_domain: Option<LengthDomainDoc>,
    pub regions: Vec<RegionDoc>,
    pub output_base: Rc<Term>,
    pub output_bytes: Option<Vec<(u64, Rc<Term>)>>,
    pub output_prefixes: Vec<MemoryFactDoc>,
    pub output_maps: Vec<MapFactDoc>,
    pub register_results: Vec<(u8, Rc<Term>)>,
}

#[derive(Clone)]
pub struct LengthDomainDoc {
    pub min_len: u64,
    pub max_len: u64,
    pub len_step: u64,
    pub length: Rc<Term>,
}

fn encode_reg_term_list(assembly: &mut Assembler, items: &[(u8, Rc<Term>)]) -> Value {
    Value::Array(
        items
            .iter()
            .map(|(reg, term)| {
                let node = assembly.intern_term(term);
                Value::Array(vec![Value::Uint(*reg as u64), Value::Uint(node)])
            })
            .collect(),
    )
}

fn encode_offset_term_list(assembly: &mut Assembler, items: &[(u64, Rc<Term>)]) -> Value {
    Value::Array(
        items
            .iter()
            .map(|(offset, term)| {
                let node = assembly.intern_term(term);
                Value::Array(vec![Value::Uint(*offset), Value::Uint(node)])
            })
            .collect(),
    )
}

fn intern_memory_fact_doc(assembly: &mut Assembler, fact: &MemoryFactDoc) -> Value {
    let dst = assembly.intern_term(&fact.dst);
    let src = assembly.intern_term(&fact.src);
    let len = assembly.intern_term(&fact.len);
    Value::Array(vec![Value::Uint(dst), Value::Uint(src), Value::Uint(len)])
}

fn intern_map_fact_doc(assembly: &mut Assembler, fact: &MapFactDoc) -> Value {
    let dst = assembly.intern_term(&fact.dst);
    let len = assembly.intern_term(&fact.len);
    let var = assembly.intern_symbol(&fact.var);
    let expr = assembly.intern_term(&fact.expr);
    Value::Array(vec![
        Value::Uint(dst),
        Value::Uint(len),
        Value::Uint(var),
        Value::Uint(expr),
    ])
}

pub fn encode_contract(doc: &ContractDoc) -> Result<Vec<u8>, String> {
    let mut assembly = Assembler::new();
    let entry = assembly.intern_symbol(&doc.entry);
    let abi = encode_reg_term_list(&mut assembly, &doc.abi);
    let length_domain = doc.length_domain.as_ref().map(|domain| {
        let length = assembly.intern_term(&domain.length);
        Value::Map(vec![
            (Value::Uint(1), Value::Uint(domain.min_len)),
            (Value::Uint(2), Value::Uint(domain.max_len)),
            (Value::Uint(3), Value::Uint(domain.len_step)),
            (Value::Uint(4), Value::Uint(length)),
        ])
    });
    let regions = Value::Array(
        doc.regions
            .iter()
            .map(|region| encode_region(&mut assembly, region))
            .collect(),
    );
    let output_base = assembly.intern_term(&doc.output_base);
    let output_bytes = doc
        .output_bytes
        .as_ref()
        .map(|bytes| encode_offset_term_list(&mut assembly, bytes));
    let prefixes = Value::Array(
        doc.output_prefixes
            .iter()
            .map(|fact| intern_memory_fact_doc(&mut assembly, fact))
            .collect(),
    );
    let maps = if doc.output_maps.is_empty() {
        None
    } else {
        Some(Value::Array(
            doc.output_maps
                .iter()
                .map(|fact| intern_map_fact_doc(&mut assembly, fact))
                .collect(),
        ))
    };
    let register_results = if doc.register_results.is_empty() {
        None
    } else {
        Some(encode_reg_term_list(&mut assembly, &doc.register_results))
    };
    let mut entries = vec![
        (Value::Uint(1), Value::Uint(CONTRACT_FORMAT_VERSION)),
        (Value::Uint(2), Value::Uint(entry)),
        (Value::Uint(3), assembly.symbols_value()),
        (Value::Uint(4), assembly.terms_value()),
        (Value::Uint(5), abi),
    ];
    if let Some(domain) = length_domain {
        entries.push((Value::Uint(6), domain));
    }
    entries.push((Value::Uint(7), regions));
    entries.push((Value::Uint(8), Value::Uint(output_base)));
    if let Some(bytes) = output_bytes {
        entries.push((Value::Uint(9), bytes));
    }
    entries.push((Value::Uint(10), prefixes));
    if let Some(maps) = maps {
        entries.push((Value::Uint(11), maps));
    }
    if let Some(results) = register_results {
        entries.push((Value::Uint(12), results));
    }
    crate::cbor::encode(&Value::Map(entries))
}

fn parse_reg_term_list_idx(value: &Value, what: &str) -> Result<Vec<(u64, u64)>, String> {
    let mut out = Vec::new();
    for item in value
        .as_array()
        .ok_or_else(|| format!("{what} is not an array"))?
    {
        let pair = item
            .as_array()
            .ok_or_else(|| format!("{what} entry is not a pair"))?;
        if pair.len() != 2 {
            return Err(format!("{what} entry must be a pair"));
        }
        out.push((uint_at(&pair[0], what)?, uint_at(&pair[1], what)?));
    }
    Ok(out)
}

pub fn decode_contract(bytes: &[u8]) -> Result<ContractDoc, String> {
    let value =
        crate::cbor::decode(bytes).map_err(|e| format!("contract is not canonical CBOR: {e}"))?;
    let version = uint_at(
        require_key(&value, 1, "contract format version")?,
        "format version",
    )?;
    if version != CONTRACT_FORMAT_VERSION {
        return Err(format!(
            "contract format version {version} is not {CONTRACT_FORMAT_VERSION}"
        ));
    }
    let entry_sym = uint_at(require_key(&value, 2, "entry")?, "entry")?;
    let symbols = parse_symbols(require_key(&value, 3, "symbols")?)?;
    let nodes = parse_nodes(require_key(&value, 4, "terms")?)?;
    let abi_idx = parse_reg_term_list_idx(require_key(&value, 5, "abi")?, "abi")?;
    let length_domain_idx = match value.get(6) {
        Some(domain) => {
            let min_len = uint_at(require_key(domain, 1, "domain min len")?, "domain min len")?;
            let max_len = uint_at(require_key(domain, 2, "domain max len")?, "domain max len")?;
            let len_step = uint_at(
                require_key(domain, 3, "domain len step")?,
                "domain len step",
            )?;
            let length = uint_at(require_key(domain, 4, "domain length")?, "domain length")?;
            Some((min_len, max_len, len_step, length))
        }
        None => None,
    };
    let mut regions_idx = Vec::new();
    for item in require_key(&value, 7, "regions")?
        .as_array()
        .ok_or("regions is not an array")?
    {
        regions_idx.push(parse_region_idx(item)?);
    }
    let output_base = uint_at(require_key(&value, 8, "output base")?, "output base")?;
    let output_bytes_idx = match value.get(9) {
        Some(bytes) => {
            let mut out = Vec::new();
            for item in bytes.as_array().ok_or("output bytes is not an array")? {
                let pair = item.as_array().ok_or("output byte is not a pair")?;
                if pair.len() != 2 {
                    return Err("output byte entry must be a pair".into());
                }
                out.push((
                    uint_at(&pair[0], "output byte")?,
                    uint_at(&pair[1], "output byte")?,
                ));
            }
            Some(out)
        }
        None => None,
    };
    let prefixes_idx = parse_memory_facts_idx(value.get(10), "output prefix")?;
    let mut maps_idx = Vec::new();
    if let Some(maps) = value.get(11) {
        for item in maps.as_array().ok_or("output maps is not an array")? {
            let quad = item
                .as_array()
                .ok_or("output map fact is not a quadruple")?;
            if quad.len() != 4 {
                return Err("output map fact must be a quadruple".into());
            }
            maps_idx.push((
                uint_at(&quad[0], "output map")?,
                uint_at(&quad[1], "output map")?,
                uint_at(&quad[2], "output map")?,
                uint_at(&quad[3], "output map")?,
            ));
        }
    }
    let register_results_idx = match value.get(12) {
        Some(results) => parse_reg_term_list_idx(results, "register result")?,
        None => Vec::new(),
    };
    // Roots and payload symbols across the whole contract.
    let mut roots: Vec<u64> = vec![output_base];
    let mut payload_symbols: Vec<u64> = vec![entry_sym];
    for (_, node) in abi_idx.iter().chain(register_results_idx.iter()) {
        roots.push(*node);
    }
    if let Some((_, _, _, length)) = length_domain_idx {
        roots.push(length);
    }
    for region in &regions_idx {
        roots.push(region.base);
        roots.push(region.length);
        payload_symbols.push(region.memory);
    }
    if let Some(bytes) = &output_bytes_idx {
        for (_, node) in bytes {
            roots.push(*node);
        }
    }
    for (dst, src, len) in &prefixes_idx {
        roots.extend_from_slice(&[*dst, *src, *len]);
    }
    for (dst, len, var, expr) in &maps_idx {
        roots.extend_from_slice(&[*dst, *len, *expr]);
        payload_symbols.push(*var);
    }
    let tables = Tables::validate(symbols, nodes, &roots, &payload_symbols)?;
    let entry = tables
        .symbols
        .get(entry_sym as usize)
        .ok_or("entry symbol missing")?
        .clone();
    let mut abi = Vec::new();
    for (reg, node) in &abi_idx {
        abi.push((*reg as u8, tables.reconstruct(*node)?));
    }
    let length_domain = match length_domain_idx {
        Some((min_len, max_len, len_step, length)) => Some(LengthDomainDoc {
            min_len,
            max_len,
            len_step,
            length: tables.reconstruct(length)?,
        }),
        None => None,
    };
    let mut regions = Vec::new();
    for idx in &regions_idx {
        regions.push(reconstruct_region(idx, &tables)?);
    }
    let output_bytes = match output_bytes_idx {
        Some(bytes) => {
            let mut out = Vec::new();
            for (offset, node) in bytes {
                out.push((offset, tables.reconstruct(node)?));
            }
            Some(out)
        }
        None => None,
    };
    let mut output_prefixes = Vec::new();
    for (dst, src, len) in &prefixes_idx {
        output_prefixes.push(MemoryFactDoc {
            dst: tables.reconstruct(*dst)?,
            src: tables.reconstruct(*src)?,
            len: tables.reconstruct(*len)?,
        });
    }
    let mut output_maps = Vec::new();
    for (dst, len, var, expr) in &maps_idx {
        output_maps.push(MapFactDoc {
            dst: tables.reconstruct(*dst)?,
            len: tables.reconstruct(*len)?,
            var: tables
                .symbols
                .get(*var as usize)
                .ok_or("output map variable symbol missing")?
                .clone(),
            expr: tables.reconstruct(*expr)?,
        });
    }
    let mut register_results = Vec::new();
    for (reg, node) in &register_results_idx {
        register_results.push((*reg as u8, tables.reconstruct(*node)?));
    }
    Ok(ContractDoc {
        entry,
        abi,
        length_domain,
        regions,
        output_base: tables.reconstruct(output_base)?,
        output_bytes,
        output_prefixes,
        output_maps,
        register_results,
    })
}

// ---- the evidence input document ----
//
// The generation-side input a third party writes: loop evidence plus the
// goal shape the contract is derived from.  Same tables, same validation.

#[derive(Clone)]
pub struct EvidenceInputDoc {
    pub evidence: LoopEvidence,
    pub additional_evidence: Vec<LoopEvidence>,
    pub bindings: Option<Vec<(u8, Rc<Term>)>>,
    pub regions: Option<Vec<RegionDoc>>,
    pub postcondition: Option<Vec<(u64, Rc<Term>)>>,
    pub output_base: Option<Rc<Term>>,
    pub memory_postcondition: Option<Vec<MemoryFactDoc>>,
    /// Compositional callees, sorted by entry name.
    pub callees: Vec<(String, LoopEvidence)>,
}

pub fn encode_evidence_input(doc: &EvidenceInputDoc) -> Result<Vec<u8>, String> {
    let mut assembly = Assembler::new();
    let evidence = intern_evidence(&mut assembly, &doc.evidence);
    let additional: Vec<Value> = doc
        .additional_evidence
        .iter()
        .map(|evidence| intern_evidence(&mut assembly, evidence))
        .collect();
    let mut entries = vec![
        (Value::Uint(1), Value::Uint(EVIDENCE_FORMAT_VERSION)),
        (Value::Uint(2), assembly.symbols_value()),
        (Value::Uint(3), assembly.terms_value()),
        (Value::Uint(4), evidence),
        (Value::Uint(5), Value::Array(additional)),
    ];
    if let Some(bindings) = &doc.bindings {
        entries.push((
            Value::Uint(6),
            encode_reg_term_list(&mut assembly, bindings),
        ));
    }
    if let Some(regions) = &doc.regions {
        entries.push((
            Value::Uint(7),
            Value::Array(
                regions
                    .iter()
                    .map(|r| encode_region(&mut assembly, r))
                    .collect(),
            ),
        ));
    }
    if let Some(bytes) = &doc.postcondition {
        entries.push((
            Value::Uint(8),
            encode_offset_term_list(&mut assembly, bytes),
        ));
    }
    if let Some(base) = &doc.output_base {
        let node = assembly.intern_term(base);
        entries.push((Value::Uint(9), Value::Uint(node)));
    }
    if let Some(facts) = &doc.memory_postcondition {
        entries.push((
            Value::Uint(10),
            Value::Array(
                facts
                    .iter()
                    .map(|f| intern_memory_fact_doc(&mut assembly, f))
                    .collect(),
            ),
        ));
    }
    if !doc.callees.is_empty() {
        entries.push((
            Value::Uint(11),
            Value::Array(
                doc.callees
                    .iter()
                    .map(|(name, evidence)| {
                        Value::Array(vec![
                            Value::text(name.clone()),
                            intern_evidence(&mut assembly, evidence),
                        ])
                    })
                    .collect(),
            ),
        ));
    }
    // The tables must be re-emitted AFTER every internment — the entries
    // above captured table values before late interns.  Rebuild them.
    for entry in entries.iter_mut() {
        if entry.0 == Value::Uint(2) {
            entry.1 = assembly.symbols_value();
        }
        if entry.0 == Value::Uint(3) {
            entry.1 = assembly.terms_value();
        }
    }
    crate::cbor::encode(&Value::Map(entries))
}

pub fn decode_evidence_input(bytes: &[u8]) -> Result<EvidenceInputDoc, String> {
    let value = crate::cbor::decode(bytes)
        .map_err(|e| format!("evidence input is not canonical CBOR: {e}"))?;
    let version = uint_at(
        require_key(&value, 1, "evidence format version")?,
        "format version",
    )?;
    if version != EVIDENCE_FORMAT_VERSION {
        return Err(format!(
            "evidence input format version {version} is not {EVIDENCE_FORMAT_VERSION}"
        ));
    }
    let symbols = parse_symbols(require_key(&value, 2, "symbols")?)?;
    let nodes = parse_nodes(require_key(&value, 3, "terms")?)?;
    let evidence_idx = parse_evidence_idx(require_key(&value, 4, "evidence")?)?;
    let mut additional_idx = Vec::new();
    for item in require_key(&value, 5, "additional evidence")?
        .as_array()
        .ok_or("additional evidence is not an array")?
    {
        additional_idx.push(parse_evidence_idx(item)?);
    }
    let bindings_idx = match value.get(6) {
        Some(bindings) => Some(parse_reg_term_list_idx(bindings, "binding")?),
        None => None,
    };
    let mut regions_idx = Vec::new();
    let mut regions_present = false;
    if let Some(regions) = value.get(7) {
        regions_present = true;
        for item in regions.as_array().ok_or("regions is not an array")? {
            regions_idx.push(parse_region_idx(item)?);
        }
    }
    let postcondition_idx = match value.get(8) {
        Some(bytes) => {
            let mut out = Vec::new();
            for item in bytes.as_array().ok_or("postcondition is not an array")? {
                let pair = item.as_array().ok_or("postcondition byte is not a pair")?;
                if pair.len() != 2 {
                    return Err("postcondition byte entry must be a pair".into());
                }
                out.push((
                    uint_at(&pair[0], "postcondition")?,
                    uint_at(&pair[1], "postcondition")?,
                ));
            }
            Some(out)
        }
        None => None,
    };
    let output_base = match value.get(9) {
        Some(base) => Some(uint_at(base, "output base")?),
        None => None,
    };
    let memory_idx = match value.get(10) {
        Some(facts) => Some(parse_memory_facts_idx(Some(facts), "memory postcondition")?),
        None => None,
    };
    let mut callees_idx: Vec<(String, EvidenceIdx)> = Vec::new();
    if let Some(callees) = value.get(11) {
        let mut previous: Option<String> = None;
        for item in callees.as_array().ok_or("callees is not an array")? {
            let pair = item.as_array().ok_or("callee entry is not a pair")?;
            if pair.len() != 2 {
                return Err("callee entry must be a pair".into());
            }
            let name = pair[0]
                .as_text()
                .ok_or("callee name is not text")?
                .to_string();
            // First-use canonical order is by name; enforce strictness so
            // permutations are different, rejected encodings.
            if let Some(previous) = &previous {
                if name.as_str() <= previous.as_str() {
                    return Err("callee entries are not in canonical name order".into());
                }
            }
            previous = Some(name.clone());
            callees_idx.push((name, parse_evidence_idx(&pair[1])?));
        }
    }
    // Roots and symbols across the whole input.
    let mut roots = evidence_idx.roots();
    let mut payload_symbols = evidence_idx.symbols();
    for idx in &additional_idx {
        roots.extend(idx.roots());
        payload_symbols.extend(idx.symbols());
    }
    if let Some(bindings) = &bindings_idx {
        for (_, node) in bindings {
            roots.push(*node);
        }
    }
    for region in &regions_idx {
        roots.push(region.base);
        roots.push(region.length);
        payload_symbols.push(region.memory);
    }
    if let Some(bytes) = &postcondition_idx {
        for (_, node) in bytes {
            roots.push(*node);
        }
    }
    if let Some(base) = output_base {
        roots.push(base);
    }
    if let Some(facts) = &memory_idx {
        for (dst, src, len) in facts {
            roots.extend_from_slice(&[*dst, *src, *len]);
        }
    }
    for (_, idx) in &callees_idx {
        roots.extend(idx.roots());
        payload_symbols.extend(idx.symbols());
    }
    let tables = Tables::validate(symbols, nodes, &roots, &payload_symbols)?;
    let evidence = reconstruct_evidence(&evidence_idx, &tables)?;
    let mut additional_evidence = Vec::new();
    for idx in &additional_idx {
        additional_evidence.push(reconstruct_evidence(idx, &tables)?);
    }
    let bindings = match bindings_idx {
        Some(idx) => {
            let mut out = Vec::new();
            for (reg, node) in idx {
                out.push((reg as u8, tables.reconstruct(node)?));
            }
            Some(out)
        }
        None => None,
    };
    let regions = if regions_present {
        let mut out = Vec::new();
        for idx in &regions_idx {
            out.push(reconstruct_region(idx, &tables)?);
        }
        Some(out)
    } else {
        None
    };
    let postcondition = match postcondition_idx {
        Some(idx) => {
            let mut out = Vec::new();
            for (offset, node) in idx {
                out.push((offset, tables.reconstruct(node)?));
            }
            Some(out)
        }
        None => None,
    };
    let output_base = match output_base {
        Some(node) => Some(tables.reconstruct(node)?),
        None => None,
    };
    let memory_postcondition = match memory_idx {
        Some(facts) => {
            let mut out = Vec::new();
            for (dst, src, len) in facts {
                out.push(MemoryFactDoc {
                    dst: tables.reconstruct(dst)?,
                    src: tables.reconstruct(src)?,
                    len: tables.reconstruct(len)?,
                });
            }
            Some(out)
        }
        None => None,
    };
    let mut callees = Vec::new();
    for (name, idx) in &callees_idx {
        callees.push((name.clone(), reconstruct_evidence(idx, &tables)?));
    }
    Ok(EvidenceInputDoc {
        evidence,
        additional_evidence,
        bindings,
        regions,
        postcondition,
        output_base,
        memory_postcondition,
        callees,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn nat(v: u64) -> Rc<Term> {
        Rc::new(Term::NatLit(v))
    }

    #[test]
    fn interning_shares_structurally_across_terms() {
        let mut assembly = Assembler::new();
        let shared = Rc::new(Term::NatAdd(Rc::new(Term::Var("n", Sort::Nat)), nat(1)));
        // Two structurally identical but separately allocated subterms.
        let twin = Rc::new(Term::NatAdd(Rc::new(Term::Var("n", Sort::Nat)), nat(1)));
        let first = Rc::new(Term::NatAdd(shared, nat(7)));
        let second = Rc::new(Term::NatAdd(twin, nat(7)));
        let a = assembly.intern_term(&first);
        let b = assembly.intern_term(&second);
        assert_eq!(a, b, "structurally identical terms must share one node");
        // Nodes: n, 1, n+1, 7, (n+1)+7 — five, not seven.
        assert_eq!(assembly.nodes.len(), 5);
    }

    #[test]
    fn children_precede_parents() {
        let mut assembly = Assembler::new();
        let term = Rc::new(Term::BvXor(
            Rc::new(Term::Var("x", Sort::Bv32)),
            Rc::new(Term::BvLit(Sort::Bv32, 0xffffffff)),
        ));
        let root = assembly.intern_term(&term);
        assert_eq!(root as usize, assembly.nodes.len() - 1);
    }

    #[test]
    fn roundtrip_through_tables() {
        let mut assembly = Assembler::new();
        let original = Rc::new(Term::Fold {
            recurrence: "rec",
            memory: "mem",
            low: nat(0),
            high: Rc::new(Term::Var("n", Sort::Nat)),
            init: Rc::new(Term::BvLit(Sort::Bv32, 42)),
            step_var: "i",
            acc_var: "acc",
            step: Rc::new(Term::BvAdd(
                Rc::new(Term::Var("acc", Sort::Bv32)),
                Rc::new(Term::Zext(
                    Sort::Bv32,
                    Rc::new(Term::Load8("mem", Rc::new(Term::Var("i", Sort::Nat)))),
                )),
            )),
        });
        let root = assembly.intern_term(&original);
        let tables = Tables::validate(
            assembly.symbols.clone(),
            assembly.nodes.clone(),
            &[root],
            &[],
        )
        .expect("self-produced tables must validate");
        let rebuilt = tables.reconstruct(root).expect("reconstruct");
        assert_eq!(format!("{:?}", rebuilt), format!("{:?}", original));
    }

    #[test]
    fn validation_rejects_noncanonical() {
        let mut assembly = Assembler::new();
        let term = Rc::new(Term::NatAdd(nat(1), nat(2)));
        let root = assembly.intern_term(&term);
        let symbols = assembly.symbols.clone();
        let nodes = assembly.nodes.clone();

        // Garbage node appended: unreachable.
        let mut padded = nodes.clone();
        padded.push(vec![OP_NATLIT, 99]);
        assert!(Tables::validate(symbols.clone(), padded, &[root], &[]).is_err());

        // Duplicated node: not hash-consed.
        let mut dup = nodes.clone();
        dup[1] = dup[0].clone();
        // Repair topological consistency isn't needed — the duplicate
        // check or the child check must fire, either way rejected.
        assert!(Tables::validate(symbols.clone(), dup, &[root], &[]).is_err());

        // Forward reference: violates topological order.
        let bad = vec![vec![OP_NATADD, 1, 1], vec![OP_NATLIT, 1]];
        assert!(Tables::validate(symbols.clone(), bad, &[0], &[]).is_err());

        // Unknown op.
        let unknown = vec![vec![77u64, 0]];
        assert!(Tables::validate(symbols.clone(), unknown, &[0], &[]).is_err());
    }

    fn sample_evidence() -> LoopEvidence {
        use crate::proof::{BvFact, MemoryFact, NatFact};
        let i = Rc::new(Term::Var("i", Sort::Nat));
        let n = Rc::new(Term::Var("n", Sort::Nat));
        let byte = Rc::new(Term::Load8(
            "mem0",
            Rc::new(Term::NatAdd(i.clone(), n.clone())),
        ));
        let acc = Rc::new(Term::Var("acc", Sort::Bv32));
        LoopEvidence {
            head: 3,
            iter: "i",
            bounds: vec![crate::proof::anatcmp_of(&NatCmp::Le(
                nat(0).as_ref().clone(),
                i.as_ref().clone(),
            ))],
            nats: vec![NatFact {
                reg: 2,
                value: crate::arena::import_global_cached(&Rc::new(i.as_ref().clone())),
            }],
            bvs: vec![BvFact {
                reg: 5,
                value: crate::arena::import_global_cached(&Rc::new(Term::BvXor(
                    acc,
                    Rc::new(Term::Zext(Sort::Bv32, byte)),
                ))),
            }],
            memory: vec![MemoryFact {
                dst: crate::arena::import_global_cached(&Rc::new(Term::Var("dst", Sort::Nat))),
                src: crate::arena::import_global_cached(&Rc::new(Term::Var("src", Sort::Nat))),
                len: crate::arena::import_global_cached(&Rc::new(i.as_ref().clone())),
            }],
            maps: Vec::new(),
            measure: crate::arena::import_global_cached(&Rc::new(Term::NatSub(
                n.clone(),
                i.clone(),
            ))),
            measure_lower: crate::proof::anatcmp_of(&NatCmp::Le(
                nat(0).as_ref().clone(),
                nat(1).as_ref().clone(),
            )),
        }
    }

    #[test]
    fn certificate_document_roundtrip() {
        let doc = CertificateDoc {
            artifact_sha256: [1u8; 32],
            contract_sha256: [2u8; 32],
            model_sha256: [3u8; 32],
            entry: "demo".into(),
            evidence: sample_evidence(),
            additional_evidence: vec![sample_evidence()],
            composition: None,
        };
        let bytes = encode_certificate(&doc).expect("encode");
        let decoded = decode_certificate(&bytes).expect("decode");
        assert_eq!(decoded.entry, "demo");
        assert_eq!(decoded.artifact_sha256, [1u8; 32]);
        assert_eq!(decoded.evidence.head, 3);
        assert_eq!(decoded.evidence.iter, "i");
        assert_eq!(decoded.additional_evidence.len(), 1);
        // Re-encoding the decode is byte-identical: the canonical form
        // is a fixed point of the roundtrip.
        let reencoded = encode_certificate(&decoded).expect("re-encode");
        assert_eq!(bytes, reencoded, "canonical encoding must be a fixed point");
    }

    #[test]
    fn certificate_decode_rejects_garbage() {
        let doc = CertificateDoc {
            artifact_sha256: [1u8; 32],
            contract_sha256: [2u8; 32],
            model_sha256: [3u8; 32],
            entry: "demo".into(),
            evidence: sample_evidence(),
            additional_evidence: Vec::new(),
            composition: None,
        };
        let bytes = encode_certificate(&doc).expect("encode");
        // Truncation, bit flips in the head, appended garbage: all rejected.
        assert!(decode_certificate(&bytes[..bytes.len() - 2]).is_err());
        let mut appended = bytes.clone();
        appended.push(0);
        assert!(decode_certificate(&appended).is_err());
        let mut flipped = bytes.clone();
        flipped[0] ^= 0xff;
        assert!(decode_certificate(&flipped).is_err());
    }

    #[test]
    fn contract_document_roundtrip() {
        let n = Rc::new(Term::Var("n", Sort::Nat));
        let doc = ContractDoc {
            entry: "demo".into(),
            abi: vec![(0, n.clone())],
            length_domain: Some(LengthDomainDoc {
                min_len: 60,
                max_len: 64,
                len_step: 1,
                length: n.clone(),
            }),
            regions: vec![RegionDoc {
                memory: "mem0".into(),
                base: Rc::new(Term::NatLit(0)),
                length: n.clone(),
                readable: true,
                writable: false,
                initialized: true,
            }],
            output_base: Rc::new(Term::Var("out", Sort::Nat)),
            output_bytes: Some(vec![(
                0,
                Rc::new(Term::Trunc(
                    Sort::Bv8,
                    Rc::new(Term::NatToBv(Sort::Bv32, n.clone())),
                )),
            )]),
            output_prefixes: vec![MemoryFactDoc {
                dst: Rc::new(Term::Var("dst", Sort::Nat)),
                src: Rc::new(Term::Var("src", Sort::Nat)),
                len: n.clone(),
            }],
            output_maps: Vec::new(),
            register_results: Vec::new(),
        };
        let bytes = encode_contract(&doc).expect("encode");
        let decoded = decode_contract(&bytes).expect("decode");
        assert_eq!(decoded.entry, "demo");
        assert_eq!(decoded.abi.len(), 1);
        assert_eq!(decoded.regions.len(), 1);
        assert!(decoded.length_domain.is_some());
        assert_eq!(decoded.output_bytes.as_ref().expect("bytes").len(), 1);
        let reencoded = encode_contract(&decoded).expect("re-encode");
        assert_eq!(bytes, reencoded, "canonical encoding must be a fixed point");
    }

    #[test]
    fn deep_terms_intern_iteratively() {
        // A ten-thousand-deep addition chain — recursion in the codec
        // would be a genuine hazard; the iterative assembly and the
        // forward-sweep reconstruction must handle it.  The in-memory
        // chain itself is recursively dropped, so — exactly like the
        // proof workers — the test runs on a large-stack thread.
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(|| {
                let mut term = nat(0);
                for _ in 0..10_000 {
                    term = Rc::new(Term::NatAdd(term, nat(1)));
                }
                let mut assembly = Assembler::new();
                let root = assembly.intern_term(&term);
                assert_eq!(assembly.nodes.len(), 10_002);
                assert_eq!(root as usize, 10_001);
                let tables = Tables::validate(
                    assembly.symbols.clone(),
                    assembly.nodes.clone(),
                    &[root],
                    &[],
                )
                .expect("validate");
                let _ = tables.reconstruct(root).expect("reconstruct");
            })
            .expect("spawn")
            .join()
            .expect("join");
    }
}

// ---------------------------------------------------------------------------
// Debug inspection rendering (`amber inspect`).
//
// The rendering is deliberately table-preserving: terms are emitted as
// numbered one-line nodes with child references (%n), never tree-expanded —
// tree expansion is exactly the blowup the arena exists to avoid.  This is
// a human/LLM-facing diagnostic notation, not a parseable format.
// ---------------------------------------------------------------------------

fn render_node(node: &[u64], symbols: &[String]) -> String {
    let op = node[0];
    let name = match op {
        OP_NATLIT => return format!("natlit {}", node[1]),
        OP_BVLIT => {
            let sort = sort_from_id(node[1])
                .map(|s| format!("{s:?}"))
                .unwrap_or_else(|_| "?".into());
            return format!("bvlit {sort} {}", node[2]);
        }
        OP_VAR => {
            return format!("var {}:{}", symbols[node[1] as usize], sort_name(node[2]));
        }
        OP_NATSCALE => return format!("natscale {} %{}", node[1], node[2]),
        OP_NATDIV => return format!("natdiv {} %{}", node[1], node[2]),
        OP_ZEXT => return format!("zext{} %{}", sort_bits(node[1]), node[2]),
        OP_TRUNC => return format!("trunc{} %{}", sort_bits(node[1]), node[2]),
        OP_NATTOBV => return format!("nat2bv{} %{}", sort_bits(node[1]), node[2]),
        OP_BVTONAT => return format!("bv2nat %{}", node[1]),
        OP_BVSHR => return format!("bvshr %{} {}", node[1], node[2]),
        OP_LOAD8 => return format!("load8 {} %{}", symbols[node[1] as usize], node[2]),
        OP_NATADD => "natadd",
        OP_NATSUB => "natsub",
        OP_BVADD => "bvadd",
        OP_BVSUB => "bvsub",
        OP_BVXOR => "bvxor",
        OP_BVAND => "bvand",
        OP_BVULT => "bvult",
        OP_BVULE => "bvule",
        OP_BVSELECT => "bvselect",
        OP_FOLD => {
            return format!(
                "fold {}/{} %{} %{} %{} {}/{} %{}",
                symbols[node[1] as usize],
                symbols[node[2] as usize],
                node[3],
                node[4],
                node[5],
                symbols[node[6] as usize],
                symbols[node[7] as usize],
                node[8]
            );
        }
        other => return format!("<unknown op {other}>"),
    };
    let children: Vec<String> = node[1..].iter().map(|c| format!("%{c}")).collect();
    format!("{name} {}", children.join(" "))
}

fn sort_name(id: u64) -> String {
    sort_from_id(id)
        .map(|s| format!("{s:?}"))
        .unwrap_or_else(|_| "?".into())
}

fn sort_bits(id: u64) -> &'static str {
    match id {
        1 => "8",
        2 => "32",
        3 => "64",
        _ => "?",
    }
}

fn render_tables(symbols: &[String], nodes: &[Vec<u64>]) -> serde_json::Value {
    serde_json::json!({
        "symbols": symbols,
        "terms": nodes.iter().enumerate().map(|(i, node)| {
            format!("%{i} = {}", render_node(node, symbols))
        }).collect::<Vec<_>>(),
    })
}

fn json_of(value: &Value) -> serde_json::Value {
    match value {
        Value::Uint(n) => serde_json::json!(n),
        Value::Nint(n) => serde_json::json!(n),
        Value::Bytes(bytes) => {
            serde_json::json!(bytes.iter().map(|b| format!("{b:02x}")).collect::<String>())
        }
        Value::Text(text) => serde_json::json!(text),
        Value::Bool(b) => serde_json::json!(b),
        Value::Array(items) => serde_json::Value::Array(items.iter().map(json_of).collect()),
        Value::Map(entries) => {
            let mut map = serde_json::Map::new();
            for (key, item) in entries {
                let key_text = match key {
                    Value::Uint(n) => n.to_string(),
                    other => json_of(other).to_string(),
                };
                map.insert(key_text, json_of(item));
            }
            serde_json::Value::Object(map)
        }
        Value::Null => serde_json::Value::Null,
    }
}

/// Render one raw evidence map syntactically: node references stay %n,
/// symbol references resolve to names where the table carries them.
fn render_evidence_value(value: &Value, symbols: &[String]) -> serde_json::Value {
    let entries = match value {
        Value::Map(entries) => entries,
        _ => return serde_json::json!("<malformed evidence>"),
    };
    let get = |k: u64| {
        entries
            .iter()
            .find_map(|(key, v)| (*key == Value::Uint(k)).then_some(v.clone()))
    };
    let node_ref = |v: Option<Value>| -> serde_json::Value {
        match v {
            Some(Value::Uint(n)) => serde_json::json!(format!("%{n}")),
            other => other
                .as_ref()
                .map(json_of)
                .unwrap_or(serde_json::Value::Null),
        }
    };
    let cmp_of = |v: Option<Value>| -> serde_json::Value {
        if let Some(Value::Array(items)) = v {
            if items.len() == 3 {
                let op = match items[0].as_uint() {
                    Some(0) => "le",
                    Some(1) => "lt",
                    Some(2) => "eq",
                    _ => "?",
                };
                return serde_json::json!([
                    op,
                    format!("%{}", items[1].as_uint().unwrap_or(0)),
                    format!("%{}", items[2].as_uint().unwrap_or(0))
                ]);
            }
        }
        serde_json::Value::Null
    };
    let reg_facts = |v: Option<Value>| -> Vec<serde_json::Value> {
        let mut out = Vec::new();
        if let Some(Value::Array(items)) = v {
            for item in items {
                if let Value::Array(pair) = item {
                    if pair.len() == 2 {
                        out.push(serde_json::json!({
                            "reg": pair[0].as_uint(),
                            "value": format!("%{}", pair[1].as_uint().unwrap_or(0)),
                        }));
                    }
                }
            }
        }
        out
    };
    let triples = |v: Option<Value>| -> Vec<serde_json::Value> {
        let mut out = Vec::new();
        if let Some(Value::Array(items)) = v {
            for item in items {
                if let Value::Array(triple) = item {
                    if triple.len() == 3 {
                        out.push(serde_json::json!([
                            format!("%{}", triple[0].as_uint().unwrap_or(0)),
                            format!("%{}", triple[1].as_uint().unwrap_or(0)),
                            format!("%{}", triple[2].as_uint().unwrap_or(0)),
                        ]));
                    }
                }
            }
        }
        out
    };
    let mut maps = Vec::new();
    if let Some(Value::Array(items)) = get(7) {
        for item in items {
            if let Value::Array(quad) = item {
                if quad.len() == 4 {
                    let var = quad[2]
                        .as_uint()
                        .and_then(|i| symbols.get(i as usize))
                        .cloned();
                    maps.push(serde_json::json!({
                        "dst": format!("%{}", quad[0].as_uint().unwrap_or(0)),
                        "len": format!("%{}", quad[1].as_uint().unwrap_or(0)),
                        "var": var,
                        "expr": format!("%{}", quad[3].as_uint().unwrap_or(0)),
                    }));
                }
            }
        }
    }
    let iter = get(2)
        .and_then(|v| v.as_uint())
        .and_then(|i| symbols.get(i as usize))
        .cloned();
    serde_json::json!({
        "head": get(1).and_then(|v| v.as_uint()),
        "iter": iter,
        "bounds": get(3).and_then(|v| v.as_array().map(|items| items.iter().cloned().map(|i| cmp_of(Some(i))).collect::<Vec<_>>())),
        "nats": reg_facts(get(4)),
        "bvs": reg_facts(get(5)),
        "memory": triples(get(6)),
        "maps": maps,
        "measure": node_ref(get(8)),
        "measure_lower": cmp_of(get(9)),
    })
}

/// Render any certificate-family document as table-preserving JSON for
/// `amber inspect`.  The renderer is purely syntactic: it walks the raw
/// document, so inspection never depends on semantic validation — a
/// malformed document renders as far as it parses, which is exactly what
/// debugging needs.  Discriminates certificate / contract / evidence
/// input by shape.
pub fn inspect_json(bytes: &[u8]) -> Result<serde_json::Value, String> {
    let value = crate::cbor::decode(bytes).map_err(|e| format!("not canonical CBOR: {e}"))?;
    let symbols = find_symbols(&value).ok_or("document has no symbol table at the expected key")?;
    let nodes = find_nodes(&value).ok_or("document has no term table at the expected key")?;
    let tables = render_tables(&symbols, &nodes);
    let kind = if matches!(value.get(2), Some(Value::Bytes(_))) {
        "certificate"
    } else if matches!(value.get(2), Some(Value::Uint(_))) {
        "contract"
    } else {
        "evidence-input"
    };
    let mut out = serde_json::json!({
        "kind": kind,
        "node_count": nodes.len(),
        "document_bytes": bytes.len(),
        "tables": tables,
        "encoding_note": "terms are table nodes referenced as %n; symbols resolved inline where the schema carries them",
    });
    let pair_refs = |v: Option<&Value>| -> Vec<serde_json::Value> {
        let mut out = Vec::new();
        if let Some(Value::Array(items)) = v {
            for item in items {
                if let Value::Array(pair) = item {
                    if pair.len() == 2 {
                        out.push(serde_json::json!([
                            pair[0].as_uint(),
                            format!("%{}", pair[1].as_uint().unwrap_or(0)),
                        ]));
                    }
                }
            }
        }
        out
    };
    let pct = |v: Option<Value>| -> serde_json::Value {
        serde_json::json!(format!("%{}", v.and_then(|v| v.as_uint()).unwrap_or(0)))
    };
    if kind == "certificate" {
        if let Some(Value::Uint(entry)) = value.get(5) {
            out["entry"] = serde_json::json!(symbols.get(*entry as usize));
        }
        for (key, name) in [
            (2u64, "artifact_sha256"),
            (3, "contract_sha256"),
            (4, "model_sha256"),
        ] {
            if let Some(Value::Bytes(digest)) = value.get(key) {
                out[name] = serde_json::json!(
                    digest
                        .iter()
                        .map(|b| format!("{b:02x}"))
                        .collect::<String>()
                );
            }
        }
        if let Some(Value::Map(comp)) = value.get(10) {
            let get = |k: u64| {
                comp.iter()
                    .find_map(|(key, v)| (*key == Value::Uint(k)).then_some(v.clone()))
            };
            let mut callees = Vec::new();
            if let Some(Value::Array(list)) = get(2) {
                for callee in list {
                    if let Value::Map(entries) = callee {
                        let cget = |k: u64| {
                            entries
                                .iter()
                                .find_map(|(key, v)| (*key == Value::Uint(k)).then_some(v.clone()))
                        };
                        callees.push(serde_json::json!({
                            "entry": cget(1).as_ref().map(json_of),
                            "span": cget(2).as_ref().map(json_of),
                            "certificate_bytes": cget(3).and_then(|v| v.as_bytes().map(|b| b.len())),
                            "contract_bytes": cget(4).and_then(|v| v.as_bytes().map(|b| b.len())),
                        }));
                    }
                }
            }
            out["composition"] = serde_json::json!({
                "entry_span": get(1).as_ref().map(json_of),
                "callees": callees,
            });
        }
    }
    if kind == "contract" {
        if let Some(Value::Uint(entry)) = value.get(2) {
            out["entry"] = serde_json::json!(symbols.get(*entry as usize));
        }
        out["abi"] = serde_json::json!(pair_refs(value.get(5)));
        if let Some(Value::Map(domain)) = value.get(6) {
            let get = |k: u64| {
                domain
                    .iter()
                    .find_map(|(key, v)| (*key == Value::Uint(k)).then_some(v.clone()))
            };
            out["length_domain"] = serde_json::json!({
                "min_len": get(1).and_then(|v| v.as_uint()),
                "max_len": get(2).and_then(|v| v.as_uint()),
                "len_step": get(3).and_then(|v| v.as_uint()),
                "length": pct(get(4)),
            });
        }
        let mut regions = Vec::new();
        if let Some(Value::Array(items)) = value.get(7) {
            for item in items {
                if let Value::Map(entries) = item {
                    let get = |k: u64| {
                        entries
                            .iter()
                            .find_map(|(key, v)| (*key == Value::Uint(k)).then_some(v.clone()))
                    };
                    let memory = get(1)
                        .and_then(|v| v.as_uint())
                        .and_then(|i| symbols.get(i as usize))
                        .cloned();
                    regions.push(serde_json::json!({
                        "memory": memory,
                        "base": pct(get(2)),
                        "length": pct(get(3)),
                        "readable": get(4).as_ref().map(json_of),
                        "writable": get(5).as_ref().map(json_of),
                        "initialized": get(6).as_ref().map(json_of),
                    }));
                }
            }
        }
        out["regions"] = serde_json::json!(regions);
        out["output_base"] = pct(value.get(8).cloned());
        if value.get(9).is_some() {
            out["output_bytes"] = serde_json::json!(pair_refs(value.get(9)));
        }
        let triple_refs = |v: Option<&Value>| -> Vec<serde_json::Value> {
            let mut out = Vec::new();
            if let Some(Value::Array(items)) = v {
                for item in items {
                    if let Value::Array(triple) = item {
                        if triple.len() == 3 {
                            out.push(serde_json::json!([
                                format!("%{}", triple[0].as_uint().unwrap_or(0)),
                                format!("%{}", triple[1].as_uint().unwrap_or(0)),
                                format!("%{}", triple[2].as_uint().unwrap_or(0)),
                            ]));
                        }
                    }
                }
            }
            out
        };
        out["output_prefixes"] = serde_json::json!(triple_refs(value.get(10)));
        if let Some(Value::Array(items)) = value.get(11) {
            let mut maps = Vec::new();
            for item in items {
                if let Value::Array(quad) = item {
                    if quad.len() == 4 {
                        let var = quad[2]
                            .as_uint()
                            .and_then(|i| symbols.get(i as usize))
                            .cloned();
                        maps.push(serde_json::json!({
                            "dst": format!("%{}", quad[0].as_uint().unwrap_or(0)),
                            "len": format!("%{}", quad[1].as_uint().unwrap_or(0)),
                            "var": var,
                            "expr": format!("%{}", quad[3].as_uint().unwrap_or(0)),
                        }));
                    }
                }
            }
            out["output_maps"] = serde_json::json!(maps);
        }
        if value.get(12).is_some() {
            out["register_results"] = serde_json::json!(pair_refs(value.get(12)));
        }
    }
    if kind != "contract" {
        let evidence_key = if kind == "certificate" { 8 } else { 4 };
        if let Some(evidence) = value.get(evidence_key) {
            out["evidence"] = render_evidence_value(evidence, &symbols);
        }
        let additional_key = if kind == "certificate" { 9 } else { 5 };
        if let Some(Value::Array(items)) = value.get(additional_key) {
            out["additional_evidence"] = serde_json::json!(
                items
                    .iter()
                    .map(|item| render_evidence_value(item, &symbols))
                    .collect::<Vec<_>>()
            );
        }
        // Evidence-input callees: [name, evidence] pairs at key 11.
        if kind == "evidence-input" {
            if let Some(Value::Array(items)) = value.get(11) {
                let mut callees = Vec::new();
                for item in items {
                    if let Value::Array(pair) = item {
                        if pair.len() == 2 {
                            callees.push(serde_json::json!({
                                "entry": json_of(&pair[0]),
                                "evidence": render_evidence_value(&pair[1], &symbols),
                            }));
                        }
                    }
                }
                out["callees"] = serde_json::json!(callees);
            }
        }
    }
    Ok(out)
}

fn find_symbols(value: &Value) -> Option<Vec<String>> {
    // Certificate: key 6; contract: key 3; evidence input: key 2.
    for key in [6u64, 3, 2] {
        if let Some(Value::Array(items)) = value.get(key) {
            let symbols: Option<Vec<String>> = items
                .iter()
                .map(|item| item.as_text().map(str::to_string))
                .collect();
            if let Some(symbols) = symbols {
                if !symbols.is_empty() || !items.is_empty() {
                    return Some(symbols);
                }
                return Some(symbols);
            }
        }
    }
    None
}

fn find_nodes(value: &Value) -> Option<Vec<Vec<u64>>> {
    // Certificate: key 7; contract: key 4; evidence input: key 3.
    for key in [7u64, 4, 3] {
        if let Some(Value::Array(items)) = value.get(key) {
            let nodes: Option<Vec<Vec<u64>>> = items
                .iter()
                .map(|item| {
                    item.as_array().and_then(|operands| {
                        operands
                            .iter()
                            .map(|operand| operand.as_uint())
                            .collect::<Option<Vec<u64>>>()
                    })
                })
                .collect();
            if let Some(nodes) = nodes {
                if nodes.iter().all(|node| !node.is_empty()) {
                    return Some(nodes);
                }
            }
        }
    }
    None
}
