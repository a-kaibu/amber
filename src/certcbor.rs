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

    /// Intern a comparison's operands and return the wire triple
    /// `(cmpop, a, b)` in node indices.
    pub fn intern_cmp(&mut self, cmp: &NatCmp) -> (u64, u64, u64) {
        match cmp {
            NatCmp::Le(a, b) => (CMP_LE, self.intern_term(a), self.intern_term(b)),
            NatCmp::Lt(a, b) => (CMP_LT, self.intern_term(a), self.intern_term(b)),
            NatCmp::Eq(a, b) => (CMP_EQ, self.intern_term(a), self.intern_term(b)),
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
        Value::Array(self.symbols.iter().map(|s| Value::text(s.clone())).collect())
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
            for (position, (kind, operand)) in spec.operands.iter().zip(operands.iter()).enumerate() {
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
                return Err(format!("term node {index} duplicates an earlier node: not hash-consed"));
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

    /// Decode a comparison triple.
    pub fn reconstruct_cmp(&self, cmpop: u64, a: u64, b: u64) -> Result<NatCmp, String> {
        let a = self.reconstruct(a)?.as_ref().clone();
        let b = self.reconstruct(b)?.as_ref().clone();
        match cmpop {
            CMP_LE => Ok(NatCmp::Le(a, b)),
            CMP_LT => Ok(NatCmp::Lt(a, b)),
            CMP_EQ => Ok(NatCmp::Eq(a, b)),
            other => Err(format!("unknown comparison op {other}")),
        }
    }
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
            node.push(operand.as_uint().ok_or("term operand is not an unsigned integer")?);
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
    let cmpop = items[0].as_uint().ok_or("comparison op is not an integer")?;
    let a = items[1].as_uint().ok_or("comparison operand is not an integer")?;
    let b = items[2].as_uint().ok_or("comparison operand is not an integer")?;
    Ok((cmpop, a, b))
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
        let shared = Rc::new(Term::NatAdd(
            Rc::new(Term::Var("n", Sort::Nat)),
            nat(1),
        ));
        // Two structurally identical but separately allocated subterms.
        let twin = Rc::new(Term::NatAdd(
            Rc::new(Term::Var("n", Sort::Nat)),
            nat(1),
        ));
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
                Rc::new(Term::Load8("mem", Rc::new(Term::Var("i", Sort::Nat)))),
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
                let tables =
                    Tables::validate(assembly.symbols.clone(), assembly.nodes.clone(), &[root], &[])
                        .expect("validate");
                let _ = tables.reconstruct(root).expect("reconstruct");
            })
            .expect("spawn")
            .join()
            .expect("join");
    }
}
