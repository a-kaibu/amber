//! Shared bitvector expressions: the `isa` component's canonical form.
//!
//! One representation serves every consumer in the verification
//! foundation: sail-x86 ingestion emits it, machine-semantics equivalence
//! proofs compare it, concrete evaluation executes it, and the bit-blaster
//! compiles it to CNF for the certificate pipeline.  The format is
//! deliberately close to the SMT-LIB fixed-size bitvector theory so the
//! semantics of every node is internationally standardized rather than
//! Amber-specific.
//!
//! Width discipline: every node carries an exact bit width; ill-formed
//! widths are unrepresentable because constructors panic on mismatch
//! (construction-time bugs, never runtime input).  Constants are limb
//! vectors so future wide-vector instructions need no representation
//! change, though the current extraction uses at most 64 bits.

use std::collections::HashMap;

/// A reference into the expression arena.
pub type Ref = u32;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Node {
    /// Constant: little-endian 64-bit limbs, exactly `width` meaningful
    /// bits in total (unused high bits of the top limb are zero).
    Const {
        width: u32,
        limbs: Vec<u64>,
    },
    /// A named input variable of the given width.
    Var {
        name: String,
        width: u32,
    },
    Not(Ref),
    And(Ref, Ref),
    Or(Ref, Ref),
    Xor(Ref, Ref),
    /// Wrapping addition; operands share a width.
    Add(Ref, Ref),
    /// Wrapping subtraction; operands share a width.
    Sub(Ref, Ref),
    /// Concatenation: high operand then low operand, widths add.
    Concat(Ref, Ref),
    /// Bits hi..=lo of the operand, hi >= lo, result width hi - lo + 1.
    Extract(Ref, u32, u32),
    /// Zero extension by the given number of bits.
    Zext(Ref, u32),
    /// Sign extension by the given number of bits.
    Sext(Ref, u32),
    /// Logical shift left/right and arithmetic shift right by a bitvector
    /// amount; the result width is the value width and the shift is modulo
    /// nothing — amounts at or above the width yield zero (lshr) or the
    /// sign (ashr), matching the SMT-LIB semantics exactly.
    Shl(Ref, Ref),
    Lshr(Ref, Ref),
    Ashr(Ref, Ref),
    /// If-then-else on a 1-bit condition; arms share a width.
    Ite(Ref, Ref, Ref),
    /// Equality comparison, 1-bit result.
    Eq(Ref, Ref),
    /// Unsigned less-than, 1-bit result.
    Ult(Ref, Ref),
}

/// The expression arena: hash-consed so structurally identical
/// subexpressions share storage and bit-blasting does not duplicate work.
#[derive(Default)]
pub struct Bvx {
    nodes: Vec<Node>,
    widths: Vec<u32>,
    cons: HashMap<Node, Ref>,
}

impl Bvx {
    pub fn new() -> Self {
        Self::default()
    }

    fn intern(&mut self, node: Node, width: u32) -> Ref {
        if let Some(&existing) = self.cons.get(&node) {
            return existing;
        }
        let index = self.nodes.len() as Ref;
        self.nodes.push(node.clone());
        self.widths.push(width);
        self.cons.insert(node, index);
        index
    }

    pub fn width(&self, r: Ref) -> u32 {
        self.widths[r as usize]
    }

    pub fn node(&self, r: Ref) -> &Node {
        &self.nodes[r as usize]
    }

    pub fn constant(&mut self, width: u32, value: u64) -> Ref {
        assert!(width > 0 && width <= 64, "constant width within a limb");
        let masked = if width == 64 {
            value
        } else {
            value & ((1u64 << width) - 1)
        };
        self.intern(
            Node::Const {
                width,
                limbs: vec![masked],
            },
            width,
        )
    }

    pub fn var(&mut self, name: &str, width: u32) -> Ref {
        assert!(width > 0, "variable width positive");
        self.intern(
            Node::Var {
                name: name.to_string(),
                width,
            },
            width,
        )
    }

    fn same_width(&self, a: Ref, b: Ref) -> u32 {
        let w = self.width(a);
        assert_eq!(w, self.width(b), "operand widths must agree");
        w
    }

    pub fn not(&mut self, a: Ref) -> Ref {
        let w = self.width(a);
        self.intern(Node::Not(a), w)
    }

    pub fn and(&mut self, a: Ref, b: Ref) -> Ref {
        let w = self.same_width(a, b);
        self.intern(Node::And(a, b), w)
    }

    pub fn or(&mut self, a: Ref, b: Ref) -> Ref {
        let w = self.same_width(a, b);
        self.intern(Node::Or(a, b), w)
    }

    pub fn xor(&mut self, a: Ref, b: Ref) -> Ref {
        let w = self.same_width(a, b);
        self.intern(Node::Xor(a, b), w)
    }

    pub fn add(&mut self, a: Ref, b: Ref) -> Ref {
        let w = self.same_width(a, b);
        self.intern(Node::Add(a, b), w)
    }

    pub fn sub(&mut self, a: Ref, b: Ref) -> Ref {
        let w = self.same_width(a, b);
        self.intern(Node::Sub(a, b), w)
    }

    pub fn concat(&mut self, high: Ref, low: Ref) -> Ref {
        let w = self.width(high) + self.width(low);
        self.intern(Node::Concat(high, low), w)
    }

    pub fn extract(&mut self, a: Ref, hi: u32, lo: u32) -> Ref {
        assert!(
            hi >= lo && hi < self.width(a),
            "extract range within the operand"
        );
        self.intern(Node::Extract(a, hi, lo), hi - lo + 1)
    }

    pub fn zext(&mut self, a: Ref, extra: u32) -> Ref {
        assert!(extra > 0, "extension must widen");
        self.intern(Node::Zext(a, extra), self.width(a) + extra)
    }

    pub fn sext(&mut self, a: Ref, extra: u32) -> Ref {
        assert!(extra > 0, "extension must widen");
        self.intern(Node::Sext(a, extra), self.width(a) + extra)
    }

    pub fn shl(&mut self, a: Ref, amount: Ref) -> Ref {
        let w = self.width(a);
        self.intern(Node::Shl(a, amount), w)
    }

    pub fn lshr(&mut self, a: Ref, amount: Ref) -> Ref {
        let w = self.width(a);
        self.intern(Node::Lshr(a, amount), w)
    }

    pub fn ashr(&mut self, a: Ref, amount: Ref) -> Ref {
        let w = self.width(a);
        self.intern(Node::Ashr(a, amount), w)
    }

    pub fn ite(&mut self, cond: Ref, then: Ref, else_: Ref) -> Ref {
        assert_eq!(self.width(cond), 1, "ite condition is one bit");
        let w = self.same_width(then, else_);
        self.intern(Node::Ite(cond, then, else_), w)
    }

    pub fn eq(&mut self, a: Ref, b: Ref) -> Ref {
        self.same_width(a, b);
        self.intern(Node::Eq(a, b), 1)
    }

    pub fn ult(&mut self, a: Ref, b: Ref) -> Ref {
        self.same_width(a, b);
        self.intern(Node::Ult(a, b), 1)
    }
}

// ---------------------------------------------------------------------------
// Concrete evaluation: scalar widths (<= 64 bits), matching the current
// extraction scope.  The semantics is exactly SMT-LIB fixed-size bitvectors.
// ---------------------------------------------------------------------------

impl Bvx {
    /// Evaluate the expression with concrete input values, returning the
    /// low 64 bits; the expression width must not exceed 64.  Internally
    /// evaluation proceeds in 128 bits so intermediate nodes up to width
    /// 128 - notably the n+1-bit zero-extensions the x86 flag semantics
    /// use for carry extraction - evaluate exactly.  Missing inputs
    /// evaluate as zero: evaluation is a development/validation aid, never
    /// part of acceptance.  Shared subexpressions are memoized.
    pub fn eval(&self, r: Ref, inputs: &HashMap<String, u64>) -> u64 {
        assert!(self.widths[r as usize] <= 64, "scalar result width");
        let mut memo: HashMap<Ref, u128> = HashMap::new();
        self.eval_rec(r, inputs, &mut memo) as u64
    }

    fn mask128(width: u32) -> u128 {
        if width >= 128 {
            u128::MAX
        } else {
            (1u128 << width) - 1
        }
    }

    fn eval_rec(
        &self,
        r: Ref,
        inputs: &HashMap<String, u64>,
        memo: &mut HashMap<Ref, u128>,
    ) -> u128 {
        if let Some(&v) = memo.get(&r) {
            return v;
        }
        let w = self.widths[r as usize];
        assert!(w <= 128, "evaluation width scope");
        let v = match self.node(r) {
            Node::Const { limbs, .. } => limbs[0] as u128,
            Node::Var { name, width } => {
                inputs.get(name).copied().unwrap_or(0) as u128 & Self::mask128(*width)
            }
            Node::Not(a) => !self.eval_rec(*a, inputs, memo),
            Node::And(a, b) => self.eval_rec(*a, inputs, memo) & self.eval_rec(*b, inputs, memo),
            Node::Or(a, b) => self.eval_rec(*a, inputs, memo) | self.eval_rec(*b, inputs, memo),
            Node::Xor(a, b) => self.eval_rec(*a, inputs, memo) ^ self.eval_rec(*b, inputs, memo),
            Node::Add(a, b) => self
                .eval_rec(*a, inputs, memo)
                .wrapping_add(self.eval_rec(*b, inputs, memo)),
            Node::Sub(a, b) => self
                .eval_rec(*a, inputs, memo)
                .wrapping_sub(self.eval_rec(*b, inputs, memo)),
            Node::Concat(hi, lo) => {
                let lo_w = self.widths[*lo as usize];
                (self.eval_rec(*hi, inputs, memo) << lo_w) | self.eval_rec(*lo, inputs, memo)
            }
            Node::Extract(a, hi, lo) => {
                (self.eval_rec(*a, inputs, memo) >> lo) & Self::mask128(hi - lo + 1)
            }
            Node::Zext(a, _) => self.eval_rec(*a, inputs, memo),
            Node::Sext(a, extra) => {
                let inner_w = w - extra;
                let v = self.eval_rec(*a, inputs, memo);
                if (v >> (inner_w - 1)) & 1 == 1 {
                    v | (Self::mask128(w) & !Self::mask128(inner_w))
                } else {
                    v
                }
            }
            Node::Shl(a, amount) => {
                let shift = self.eval_rec(*amount, inputs, memo);
                if shift >= w as u128 {
                    0
                } else {
                    self.eval_rec(*a, inputs, memo) << shift
                }
            }
            Node::Lshr(a, amount) => {
                let shift = self.eval_rec(*amount, inputs, memo);
                if shift >= w as u128 {
                    0
                } else {
                    self.eval_rec(*a, inputs, memo) >> shift
                }
            }
            Node::Ashr(a, amount) => {
                let shift = self.eval_rec(*amount, inputs, memo);
                let v = self.eval_rec(*a, inputs, memo);
                let sign = (v >> (w - 1)) & 1 == 1;
                if shift >= w as u128 {
                    if sign { Self::mask128(w) } else { 0 }
                } else {
                    let shifted = v >> shift;
                    if sign && shift > 0 {
                        shifted | (Self::mask128(w) << (w - shift as u32))
                    } else {
                        shifted
                    }
                }
            }
            Node::Ite(cond, then, else_) => {
                if self.eval_rec(*cond, inputs, memo) == 1 {
                    self.eval_rec(*then, inputs, memo)
                } else {
                    self.eval_rec(*else_, inputs, memo)
                }
            }
            Node::Eq(a, b) => {
                (self.eval_rec(*a, inputs, memo) == self.eval_rec(*b, inputs, memo)) as u128
            }
            Node::Ult(a, b) => {
                (self.eval_rec(*a, inputs, memo) < self.eval_rec(*b, inputs, memo)) as u128
            }
        };
        let v = v & Self::mask128(w);
        memo.insert(r, v);
        v
    }
}

// ---------------------------------------------------------------------------
// Bit-blasting: compile expressions to CNF by Tseitin transformation.
// The encoding is the standard gate-level one; nothing here is clever, and
// that is the point - the independent certificate checker validates the
// solver's verdict, so the encoding needs only to be correct, not optimal.
// ---------------------------------------------------------------------------

/// One CNF literal: a variable or a truth constant.  Constant folding in
/// the gate constructors keeps the encoding free of degenerate clauses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Lit {
    False,
    True,
    Var(u32),
}

impl Lit {
    fn var(v: u32) -> Lit {
        Lit::Var(v)
    }

    /// The positive unnegated variable index encoded by this literal, if
    /// it is a variable in positive polarity.  Constants and negated
    /// variables return None.  This is the supported extraction surface
    /// for model consumers; the sign-bit representation stays private.
    pub fn positive_variable(self) -> Option<u32> {
        match self {
            Lit::Var(raw) if raw & SIGN == 0 => Some(raw),
            _ => None,
        }
    }
}

/// A conjunctive normal form problem: variables 1..=vars, clauses as
/// signed literals in DIMACS sign convention (positive = the variable,
/// negative = its negation).
#[derive(Debug, Clone)]
pub struct Cnf {
    pub vars: u32,
    pub clauses: Vec<Vec<i32>>,
}

impl Cnf {
    pub fn new() -> Self {
        Cnf {
            vars: 0,
            clauses: Vec::new(),
        }
    }

    pub fn clause(&mut self, lits: &[i32]) {
        self.clauses.push(lits.to_vec());
    }

    fn fresh(&mut self) -> u32 {
        self.vars += 1;
        self.vars
    }

    /// Serialize in DIMACS format for external solvers.
    pub fn dimacs(&self) -> String {
        let mut out = format!("p cnf {} {}\n", self.vars, self.clauses.len());
        for clause in &self.clauses {
            for lit in clause {
                out.push_str(&lit.to_string());
                out.push(' ');
            }
            out.push_str("0\n");
        }
        out
    }
}

fn neg(l: Lit) -> Lit {
    match l {
        Lit::False => Lit::True,
        Lit::True => Lit::False,
        // Sign flipping must be an involution: XOR, never OR, so that
        // negating a negative literal restores the positive one.
        Lit::Var(v) => Lit::Var(v ^ SIGN),
    }
}

const SIGN: u32 = 1 << 31;

fn raw(l: Lit) -> i32 {
    match l {
        Lit::False => 0,
        Lit::True => 0,
        Lit::Var(v) if v & SIGN == 0 => v as i32,
        Lit::Var(v) => -((v & !SIGN) as i32),
    }
}

/// The bit-blaster state: CNF under construction plus a memo of already
/// encoded nodes, so DAG sharing in the input becomes circuit sharing in
/// the output.
pub struct Blaster {
    pub cnf: Cnf,
    memo: HashMap<Ref, Vec<Lit>>,
}

impl Blaster {
    pub fn new() -> Self {
        Blaster {
            cnf: Cnf::new(),
            memo: HashMap::new(),
        }
    }

    fn clause(&mut self, lits: &[Lit]) {
        // Constant folding at clause level: a clause containing True is
        // satisfied; False literals drop out.  An empty result is a
        // conflict clause and must be preserved.
        let mut out: Vec<i32> = Vec::new();
        for &l in lits {
            match l {
                Lit::True => return,
                Lit::False => {}
                Lit::Var(_) => out.push(raw(l)),
            }
        }
        // Duplicate literals within a clause are harmless but pointless;
        // the solvers and checkers tolerate them, so keep encoding simple.
        self.cnf.clauses.push(out);
    }

    fn fresh_lit(&mut self) -> Lit {
        Lit::var(self.cnf.fresh())
    }

    /// Assert a single bit literal as a unit clause - the way callers
    /// constrain an encoded expression to true.
    pub fn force(&mut self, lit: Lit) {
        self.clause(&[lit]);
    }

    /// out <-> NOT a, as two clauses.
    fn not_gate(&mut self, a: Lit) -> Lit {
        match a {
            Lit::False => return Lit::True,
            Lit::True => return Lit::False,
            Lit::Var(_) => {}
        }
        // Negation is free in the CNF sign convention: flip the sign bit.
        neg(a)
    }

    /// out <-> a AND b (Tseitin), with constant folding.
    fn and_gate(&mut self, a: Lit, b: Lit) -> Lit {
        match (a, b) {
            (Lit::False, _) | (_, Lit::False) => return Lit::False,
            (Lit::True, x) | (x, Lit::True) => return x,
            _ => {}
        }
        let out = self.fresh_lit();
        // (¬out ∨ a) (¬out ∨ b) (out ∨ ¬a ∨ ¬b)
        self.clause(&[neg(out), a]);
        self.clause(&[neg(out), b]);
        self.clause(&[out, neg(a), neg(b)]);
        out
    }

    /// out <-> a OR b.
    fn or_gate(&mut self, a: Lit, b: Lit) -> Lit {
        match (a, b) {
            (Lit::True, _) | (_, Lit::True) => return Lit::True,
            (Lit::False, x) | (x, Lit::False) => return x,
            _ => {}
        }
        let out = self.fresh_lit();
        // (out ∨ ¬a) (out ∨ ¬b) (¬out ∨ a ∨ b)
        self.clause(&[out, neg(a)]);
        self.clause(&[out, neg(b)]);
        self.clause(&[neg(out), a, b]);
        out
    }

    /// out <-> a XOR b.
    fn xor_gate(&mut self, a: Lit, b: Lit) -> Lit {
        match (a, b) {
            (Lit::False, x) | (x, Lit::False) => return x,
            (Lit::True, x) | (x, Lit::True) => return self.not_gate(x),
            _ => {}
        }
        let out = self.fresh_lit();
        // (¬out ∨ ¬a ∨ ¬b) (¬out ∨ a ∨ b) (out ∨ ¬a ∨ b) (out ∨ a ∨ ¬b)
        self.clause(&[neg(out), neg(a), neg(b)]);
        self.clause(&[neg(out), a, b]);
        self.clause(&[out, neg(a), b]);
        self.clause(&[out, a, neg(b)]);
        out
    }

    /// out <-> cond ? then : else (single bit mux).
    fn mux_gate(&mut self, cond: Lit, then: Lit, else_: Lit) -> Lit {
        if then == else_ {
            return then;
        }
        match cond {
            Lit::True => return then,
            Lit::False => return else_,
            Lit::Var(_) => {}
        }
        // (cond ∧ then) ∨ (¬cond ∧ else)
        let t = self.and_gate(cond, then);
        let e = self.and_gate(neg(cond), else_);
        self.or_gate(t, e)
    }
}

impl Blaster {
    /// Child references in exactly the recursive encoder's traversal
    /// order.  Most nodes use operand order; concatenation encoded its low
    /// half first historically, and preserving that order preserves the
    /// exact CNF variable and clause ordering.
    fn encode_children(node: &Node) -> Vec<Ref> {
        match node {
            Node::Const { .. } | Node::Var { .. } => Vec::new(),
            Node::Not(a) | Node::Extract(a, ..) | Node::Zext(a, _) | Node::Sext(a, _) => vec![*a],
            Node::And(a, b)
            | Node::Or(a, b)
            | Node::Xor(a, b)
            | Node::Add(a, b)
            | Node::Sub(a, b)
            | Node::Eq(a, b)
            | Node::Ult(a, b) => vec![*a, *b],
            Node::Concat(hi, lo) => vec![*lo, *hi],
            Node::Shl(a, amount) | Node::Lshr(a, amount) | Node::Ashr(a, amount) => {
                vec![*a, *amount]
            }
            Node::Ite(cond, then, else_) => vec![*cond, *then, *else_],
        }
    }

    /// A child already encoded by the explicit post-order driver.
    fn encoded_child(&self, child: Ref) -> Vec<Lit> {
        self.memo
            .get(&child)
            .expect("explicit post-order: child encoded first")
            .clone()
    }

    /// Encode the expression, returning one literal per bit with bit 0 the
    /// least significant.  Shared nodes encode once through the memo.  The
    /// traversal is an explicit post-order rather than call recursion: a
    /// deeply shared or deeply chained input DAG cannot turn audit work
    /// into uncontrolled stack recursion.
    pub fn encode(&mut self, bv: &Bvx, r: Ref) -> Vec<Lit> {
        enum Work {
            Enter(Ref),
            Exit(Ref),
        }
        let mut work = vec![Work::Enter(r)];
        while let Some(item) = work.pop() {
            match item {
                Work::Enter(node) => {
                    if self.memo.contains_key(&node) {
                        continue;
                    }
                    work.push(Work::Exit(node));
                    for child in Self::encode_children(bv.node(node)).into_iter().rev() {
                        work.push(Work::Enter(child));
                    }
                }
                Work::Exit(node) => {
                    if self.memo.contains_key(&node) {
                        continue;
                    }
                    let bits = self.encode_node(bv, node);
                    self.memo.insert(node, bits);
                }
            }
        }
        self.memo
            .get(&r)
            .expect("post-order driver encodes the root")
            .clone()
    }

    /// Node-local Tseitin encoding.  Every child referenced here must
    /// already be present in `memo`; the public driver establishes that
    /// post-order invariant.
    fn encode_node(&mut self, bv: &Bvx, r: Ref) -> Vec<Lit> {
        let width = bv.width(r) as usize;
        let bits: Vec<Lit> = match bv.node(r) {
            Node::Const { limbs, width: w } => (0..*w as usize)
                .map(|i| {
                    let limb = i / 64;
                    let bit = i % 64;
                    if limbs.len() > limb && (limbs[limb] >> bit) & 1 == 1 {
                        Lit::True
                    } else {
                        Lit::False
                    }
                })
                .collect(),
            Node::Var { .. } => (0..width).map(|_| self.fresh_lit()).collect(),
            Node::Not(a) => {
                let av = self.encoded_child(*a);
                av.iter().map(|&l| neg(l)).collect()
            }
            Node::And(a, b) => {
                let av = self.encoded_child(*a);
                let bvs = self.encoded_child(*b);
                av.iter()
                    .zip(bvs.iter())
                    .map(|(&x, &y)| self.and_gate(x, y))
                    .collect()
            }
            Node::Or(a, b) => {
                let av = self.encoded_child(*a);
                let bvs = self.encoded_child(*b);
                av.iter()
                    .zip(bvs.iter())
                    .map(|(&x, &y)| self.or_gate(x, y))
                    .collect()
            }
            Node::Xor(a, b) => {
                let av = self.encoded_child(*a);
                let bvs = self.encoded_child(*b);
                av.iter()
                    .zip(bvs.iter())
                    .map(|(&x, &y)| self.xor_gate(x, y))
                    .collect()
            }
            Node::Add(a, b) => {
                let av = self.encoded_child(*a);
                let bvs = self.encoded_child(*b);
                let mut carry = Lit::False;
                let mut out = Vec::with_capacity(width);
                for i in 0..width {
                    // sum = a ^ b ^ carry; carry-out = majority(a, b, carry)
                    let axb = self.xor_gate(av[i], bvs[i]);
                    let sum = self.xor_gate(axb, carry);
                    let ab = self.and_gate(av[i], bvs[i]);
                    let ac = self.and_gate(av[i], carry);
                    let bc = self.and_gate(bvs[i], carry);
                    let abc = self.or_gate(ab, ac);
                    carry = self.or_gate(abc, bc);
                    out.push(sum);
                }
                out
            }
            Node::Sub(a, b) => {
                // a - b = a + ~b + 1 at the operand width.
                let av = self.encoded_child(*a);
                let bvs = self.encoded_child(*b);
                let mut carry = Lit::True;
                let mut out = Vec::with_capacity(width);
                for i in 0..width {
                    let nb = neg(bvs[i]);
                    let axb = self.xor_gate(av[i], nb);
                    let sum = self.xor_gate(axb, carry);
                    let ab = self.and_gate(av[i], nb);
                    let ac = self.and_gate(av[i], carry);
                    let bc = self.and_gate(nb, carry);
                    let abc = self.or_gate(ab, ac);
                    carry = self.or_gate(abc, bc);
                    out.push(sum);
                }
                out
            }
            Node::Concat(hi, lo) => {
                let mut lov = self.encoded_child(*lo);
                let hiv = self.encoded_child(*hi);
                lov.extend(hiv);
                lov
            }
            Node::Extract(a, hi, lo) => {
                let av = self.encoded_child(*a);
                av[*lo as usize..=*hi as usize].to_vec()
            }
            Node::Zext(a, extra) => {
                let mut av = self.encoded_child(*a);
                av.extend(std::iter::repeat(Lit::False).take(*extra as usize));
                av
            }
            Node::Sext(a, extra) => {
                let av = self.encoded_child(*a);
                let sign = *av.last().expect("nonempty operand");
                let mut out = av;
                out.extend(std::iter::repeat(sign).take(*extra as usize));
                out
            }
            Node::Shl(a, amount) => {
                let av = self.encoded_child(*a);
                let amountv = self.encoded_child(*amount);
                self.barrel_shift(av, &amountv, width, Shift::Left)
            }
            Node::Lshr(a, amount) => {
                let av = self.encoded_child(*a);
                let amountv = self.encoded_child(*amount);
                self.barrel_shift(av, &amountv, width, Shift::RightLogical)
            }
            Node::Ashr(a, amount) => {
                let av = self.encoded_child(*a);
                let amountv = self.encoded_child(*amount);
                self.barrel_shift(av, &amountv, width, Shift::RightArithmetic)
            }
            Node::Ite(cond, then, else_) => {
                let cv = self.encoded_child(*cond);
                let tv = self.encoded_child(*then);
                let ev = self.encoded_child(*else_);
                let c = cv[0];
                tv.iter()
                    .zip(ev.iter())
                    .map(|(&t, &e)| self.mux_gate(c, t, e))
                    .collect()
            }
            Node::Eq(a, b) => {
                let av = self.encoded_child(*a);
                let bvs = self.encoded_child(*b);
                // The operand width, not the width of this width-1 node:
                // iterating to `width` here compared only the low bit.
                let operand_width = av.len();
                let mut acc = Lit::True;
                for i in 0..operand_width {
                    let diff = self.xor_gate(av[i], bvs[i]);
                    let same = self.not_gate(diff);
                    acc = self.and_gate(acc, same);
                }
                vec![acc]
            }
            Node::Ult(a, b) => {
                let av = self.encoded_child(*a);
                let bvs = self.encoded_child(*b);
                // Unsigned less-than via borrow propagation: scan from the
                // most significant bit down, tracking the first difference.
                // Iterate the operand width, not the width of this width-1
                // node (the same bug class as Eq).
                let operand_width = av.len();
                let mut less = Lit::False;
                let mut decided = Lit::False;
                for i in (0..operand_width).rev() {
                    // a < b at bit i when ¬a_i ∧ b_i, unless already decided
                    let na = neg(av[i]);
                    let here = self.and_gate(na, bvs[i]);
                    let undecided = self.not_gate(decided);
                    let hit = self.and_gate(here, undecided);
                    less = self.or_gate(less, hit);
                    // decided once the bits differ
                    let diff = self.xor_gate(av[i], bvs[i]);
                    decided = self.or_gate(decided, diff);
                }
                vec![less]
            }
        };
        bits
    }

    /// Barrel-shifter encode for the three shift kinds.  Amounts are
    /// unsigned bitvectors; bits above those needed for the width imply a
    /// shift beyond the width, which the SMT-LIB semantics defines as zero
    /// (or sign replication for arithmetic right shift).
    fn barrel_shift(
        &mut self,
        value: Vec<Lit>,
        amount: &[Lit],
        width: usize,
        kind: Shift,
    ) -> Vec<Lit> {
        let stages = if width <= 1 {
            0
        } else {
            (usize::BITS - (width - 1).leading_zeros()) as usize
        };
        let mut current = value.clone();
        for stage in 0..stages {
            let distance = 1usize << stage;
            let control = if stage < amount.len() {
                amount[stage]
            } else {
                Lit::False
            };
            let mut next = Vec::with_capacity(width);
            for i in 0..width {
                let moved = match kind {
                    Shift::Left => {
                        if i >= distance {
                            current[i - distance]
                        } else {
                            Lit::False
                        }
                    }
                    Shift::RightLogical => {
                        if i + distance < width {
                            current[i + distance]
                        } else {
                            Lit::False
                        }
                    }
                    Shift::RightArithmetic => {
                        if i + distance < width {
                            current[i + distance]
                        } else {
                            current[width - 1]
                        }
                    }
                };
                next.push(self.mux_gate(control, moved, current[i]));
            }
            current = next;
        }
        // Amount bits at or above the width mean "shifted out entirely".
        let mut overflow = Lit::False;
        for bit in amount.iter().skip(stages) {
            overflow = self.or_gate(overflow, *bit);
        }
        let fill = match kind {
            Shift::RightArithmetic => current[width - 1],
            _ => Lit::False,
        };
        current
            .iter()
            .map(|&bit| self.mux_gate(overflow, fill, bit))
            .collect()
    }
}

#[derive(Clone, Copy)]
enum Shift {
    Left,
    RightLogical,
    RightArithmetic,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn inputs(pairs: &[(&str, u64)]) -> HashMap<String, u64> {
        pairs.iter().map(|(k, v)| (k.to_string(), *v)).collect()
    }

    #[test]
    fn eval_matches_host_arithmetic() {
        let mut bv = Bvx::new();
        let a = bv.var("a", 32);
        let b = bv.var("b", 32);
        let add = bv.add(a, b);
        let sub = bv.sub(a, b);
        let xor = bv.xor(a, b);
        let and = bv.and(a, b);
        let one = bv.constant(32, 1);
        let shl = bv.shl(a, one);
        let cases = [
            (0u64, 0u64),
            (1, 1),
            (0xFFFF_FFFF, 1),
            (0x8000_0000, 0x7FFF_FFFF),
            (123_456_789, 987_654_321),
            (0xDEAD_BEEF, 0xCAFE_BABE),
        ];
        for &(x, y) in &cases {
            let env = inputs(&[("a", x), ("b", y)]);
            assert_eq!(
                bv.eval(add, &env),
                x.wrapping_add(y) & 0xFFFF_FFFF,
                "add {x} {y}"
            );
            assert_eq!(
                bv.eval(sub, &env),
                x.wrapping_sub(y) & 0xFFFF_FFFF,
                "sub {x} {y}"
            );
            assert_eq!(bv.eval(xor, &env), (x ^ y) & 0xFFFF_FFFF, "xor {x} {y}");
            assert_eq!(bv.eval(and, &env), x & y & 0xFFFF_FFFF, "and {x} {y}");
            assert_eq!(bv.eval(shl, &env), (x << 1) & 0xFFFF_FFFF, "shl {x} {y}");
        }
    }

    /// Bit-blast `e1 != e2`, constrain the disequality to hold, and return
    /// the resulting CNF.
    fn encode_disequality(bv: &mut Bvx, e1: Ref, e2: Ref) -> (u32, Vec<Vec<i32>>) {
        assert_eq!(bv.width(e1), bv.width(e2));
        let diff = bv.xor(e1, e2);
        let w = bv.width(diff);
        let mut acc: Option<Ref> = None;
        for i in 0..w {
            let bit = bv.extract(diff, i, i);
            acc = Some(match acc {
                None => bit,
                Some(prev) => bv.or(prev, bit),
            });
        }
        let nonzero = acc.expect("nonempty width");
        let mut blaster = Blaster::new();
        let bits = blaster.encode(bv, nonzero);
        assert_eq!(bits.len(), 1);
        blaster.force(bits[0]);
        (blaster.cnf.vars, blaster.cnf.clauses.clone())
    }

    #[test]
    fn bitblasting_a_deep_chain_uses_the_explicit_work_stack() {
        let mut bv = Bvx::new();
        let x = bv.var("x", 1);
        let mut acc = x;
        for _ in 0..4096 {
            acc = bv.xor(acc, x);
        }
        let mut blaster = Blaster::new();
        let bits = blaster.encode(&bv, acc);
        assert_eq!(bits.len(), 1);
        assert_eq!(blaster.memo.len(), 4097);
    }

    #[test]
    fn addition_commutativity_is_proven_and_checked() {
        let mut bv = Bvx::new();
        let a = bv.var("a", 8);
        let b = bv.var("b", 8);
        let ab = bv.add(a, b);
        let ba = bv.add(b, a);
        let (vars, cnf) = encode_disequality(&mut bv, ab, ba);
        let mut solver = crate::csat::Solver::new(vars, &cnf).expect("cnf valid");
        assert_eq!(solver.solve(), crate::csat::Verdict::Unsat);
        let proof: Vec<Vec<i32>> = solver.proof().iter().map(|(c, _)| c.clone()).collect();
        let cert = crate::lrat::Certificate {
            vars,
            input: cnf,
            proof,
        };
        crate::lrat::check_unsat(&cert).expect("independent checker validates the proof");
    }

    #[test]
    fn non_theorem_yields_valid_model() {
        // a + b == a ^ b does NOT hold in general (carries differ); the
        // disequality must be SAT and the model must validate.
        let mut bv = Bvx::new();
        let a = bv.var("a", 8);
        let b = bv.var("b", 8);
        let add = bv.add(a, b);
        let xor = bv.xor(a, b);
        let (vars, cnf) = encode_disequality(&mut bv, add, xor);
        let mut solver = crate::csat::Solver::new(vars, &cnf).expect("cnf valid");
        assert_eq!(solver.solve(), crate::csat::Verdict::Sat);
        crate::lrat::check_model(vars, &cnf, &solver.model()).expect("model validates");
    }

    #[test]
    fn subtraction_as_addition_of_negation() {
        // a - b == a + (~b) + 1: a machine integer fact the x86 semantics
        // of subtraction rely on.
        let mut bv = Bvx::new();
        let a = bv.var("a", 16);
        let b = bv.var("b", 16);
        let sub = bv.sub(a, b);
        let notb = bv.not(b);
        let one = bv.constant(16, 1);
        let partial = bv.add(a, notb);
        let reconstructed = bv.add(partial, one);
        let (vars, cnf) = encode_disequality(&mut bv, sub, reconstructed);
        let mut solver = crate::csat::Solver::new(vars, &cnf).expect("cnf valid");
        assert_eq!(solver.solve(), crate::csat::Verdict::Unsat);
        let proof: Vec<Vec<i32>> = solver.proof().iter().map(|(c, _)| c.clone()).collect();
        let cert = crate::lrat::Certificate {
            vars,
            input: cnf,
            proof,
        };
        crate::lrat::check_unsat(&cert).expect("independent check");
    }
}
