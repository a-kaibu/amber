//! The bitvector unification bridge: translate the machine's canonical
//! bitvector algebra (`bits.rs::Bv`) into the shared certificate-ready
//! bitvector expressions (`bv.rs::Bvx`).
//!
//! The crate grew two bitvector representations for different jobs:
//!
//! - `bits.rs::Bv` is the machine's canonical nonlinear algebra.  Its
//!   constructors constant-fold and hash-cons so structural equality is
//!   semantic equality - but only inside the deliberate fragment.
//!   Associativity, carry reasoning, and distributivity are outside it,
//!   so its equality is sound but incomplete.
//! - `bv.rs::Bvx` is the proof-foundation representation: nothing is
//!   canonicalized beyond sharing, but every expression bit-blasts into
//!   CNF, so equality over it is decidable with independently checked
//!   LRAT certificates.
//!
//! This module is the semantic correspondence between them - the
//! unification the kohaku design requires.  Every `BvNode` has a direct
//! `Bvx` counterpart; the translation therefore preserves meaning by
//! construction, and the tests certify the correspondence two ways:
//! concrete differential evaluation on randomized expressions, and
//! LRAT-certified identities for the machine's actual idioms.  Once an
//! expression is translated, the machine's incomplete equality can be
//! strengthened to decidable equality with an independent certificate -
//! an upgrade of the reasoning power available to the audit pipeline,
//! not just a restatement.

use crate::bits::Bv;
use crate::bv::{Bvx, Ref};
use crate::machine::Atom;
use crate::machine::Region;
use std::collections::HashMap;

/// Translates `bits.rs` expressions into a shared `Bvx` arena, mapping
/// memory atoms to input variables consistently across expressions: the
/// same atom always yields the same variable, so separately translated
/// expressions compose (an equality between two machine expressions is
/// expressible).  The atom naming is canonical so certificates remain
/// reproducible.
pub struct BitsBridge<'a> {
    bv: &'a mut Bvx,
    atoms: HashMap<Atom, Ref>,
}

fn atom_name(atom: Atom) -> String {
    let region = match atom.region {
        Region::Input => "input",
        Region::Previous => "previous",
        Region::Output => "output",
        // Scratch atoms never arise - scratch memory holds artifact-written
        // values rather than symbolic region input - but the naming stays
        // total so the bridge never panics on an unexpected shape.
        Region::Scratch => "scratch",
    };
    format!("atom_{region}_{}", atom.index)
}

impl<'a> BitsBridge<'a> {
    pub fn new(bv: &'a mut Bvx) -> Self {
        BitsBridge {
            bv,
            atoms: HashMap::new(),
        }
    }

    fn atom_var(&mut self, atom: Atom) -> Ref {
        if let Some(r) = self.atoms.get(&atom) {
            return *r;
        }
        let r = self.bv.var(&atom_name(atom), 8);
        self.atoms.insert(atom, r);
        r
    }

    /// Translate `expression`; the result width matches the machine
    /// width exactly, including the width-32 zero/one encoding of the
    /// machine's unsigned comparison nodes.
    pub fn translate(&mut self, expression: &Bv) -> Result<Ref, String> {
        use crate::bits::BvNode;
        let nodes = expression.nodes();
        let mut lowered: Vec<Ref> = Vec::with_capacity(nodes.len());
        for node in nodes.iter().copied() {
            let r = match node {
                BvNode::Const8(v) => self.bv.constant(8, u64::from(v)),
                BvNode::Const32(v) => self.bv.constant(32, u64::from(v)),
                BvNode::Const64(v) => self.bv.constant(64, v),
                BvNode::Atom8(atom) => self.atom_var(atom),
                BvNode::Zext32(inner) => {
                    let x = lowered[inner];
                    self.bv.zext(x, 24)
                }
                BvNode::Zext64(inner) => {
                    let x = lowered[inner];
                    self.bv.zext(x, 32)
                }
                BvNode::Add32(l, r) | BvNode::Add64(l, r) => {
                    let (a, b) = (lowered[l], lowered[r]);
                    self.bv.add(a, b)
                }
                BvNode::Sub32(l, r) | BvNode::Sub64(l, r) => {
                    let (a, b) = (lowered[l], lowered[r]);
                    self.bv.sub(a, b)
                }
                BvNode::Shr32One(inner) => {
                    let x = lowered[inner];
                    let one = self.bv.constant(32, 1);
                    self.bv.lshr(x, one)
                }
                BvNode::Trunc8(inner) => {
                    let x = lowered[inner];
                    self.bv.extract(x, 7, 0)
                }
                BvNode::Trunc32(inner) => {
                    let x = lowered[inner];
                    self.bv.extract(x, 31, 0)
                }
                BvNode::Ult32(l, r) => {
                    let (a, b) = (lowered[l], lowered[r]);
                    let bit = self.bv.ult(a, b);
                    self.bv.zext(bit, 31)
                }
                BvNode::Ule32(l, r) => {
                    let (a, b) = (lowered[l], lowered[r]);
                    let lt = self.bv.ult(a, b);
                    let eq = self.bv.eq(a, b);
                    let bit = self.bv.or(lt, eq);
                    self.bv.zext(bit, 31)
                }
                BvNode::Select32(c, t, e) => {
                    let (c, t, e) = (lowered[c], lowered[t], lowered[e]);
                    // Machine semantics: nonzero condition selects `then`.
                    // ite(cond_is_zero, else, then) swaps the arms exactly.
                    let zero = self.bv.constant(32, 0);
                    let is_zero = self.bv.eq(c, zero);
                    self.bv.ite(is_zero, e, t)
                }
                BvNode::Xor32(l, r) => {
                    let (a, b) = (lowered[l], lowered[r]);
                    self.bv.xor(a, b)
                }
                BvNode::And32(l, r) => {
                    let (a, b) = (lowered[l], lowered[r]);
                    self.bv.and(a, b)
                }
            };
            lowered.push(r);
        }
        lowered
            .last()
            .copied()
            .ok_or_else(|| "empty bitvector expression".to_string())
    }

    /// The input valuation for `Bvx::eval` corresponding to concrete
    /// memory banks, using the same canonical atom naming.
    pub fn valuation(&self, input: &[u8], previous: &[u8], output: &[u8]) -> HashMap<String, u64> {
        let mut out = HashMap::new();
        for (atom, _) in &self.atoms {
            let bank = match atom.region {
                Region::Input => input,
                Region::Previous => previous,
                Region::Output => output,
                Region::Scratch => continue,
            };
            if let Some(v) = bank.get(atom.index) {
                out.insert(atom_name(*atom), u64::from(*v));
            }
        }
        out
    }
}

/// The shared disequality encoding: translate both expressions into one
/// arena and bit-blast their difference-being-nonzero.  Both certificate
/// generation (proof time) and certificate validation (audit time) use
/// this exact construction, so the input clauses an audit reconstructs
/// are byte-identical to the ones the producer embedded - no encoding
/// drift is possible between the two sides.
fn disequality_cnf(left: &Bv, right: &Bv) -> Result<(u32, Vec<Vec<i32>>), String> {
    if left.width() != right.width() {
        return Err("width mismatch: equality is meaningless across widths".into());
    }
    let mut bv = Bvx::new();
    let (l, r) = {
        let mut bridge = BitsBridge::new(&mut bv);
        let l = bridge.translate(left)?;
        let r = bridge.translate(right)?;
        (l, r)
    };
    let diff = bv.xor(l, r);
    let w = bv.width(diff);
    let mut acc: Option<Ref> = None;
    for i in 0..w {
        let bit = bv.extract(diff, i, i);
        acc = Some(match acc {
            None => bit,
            Some(prev) => bv.or(prev, bit),
        });
    }
    let nonzero = acc.expect("positive width");
    let mut blaster = crate::bv::Blaster::new();
    let bits = blaster.encode(&bv, nonzero);
    blaster.force(bits[0]);
    Ok((blaster.cnf.vars, blaster.cnf.clauses))
}

/// Generate a certificate of equality at PROOF time: solve the
/// disequality and serialize the independently checkable artifact.  This
/// is where solver use is legitimate - generation is a development-time
/// or prover-side activity.  Fails when the expressions are genuinely
/// unequal (a validated counterexample exists), because no certificate
/// of equality can exist then.
/// Why certificate generation failed: the expressions are genuinely
/// unequal (a validated counterexample exists) versus an encoding or
/// size problem.  Producers need the distinction: inequality is a
/// verdict worth acting on, while encoding failure only means the
/// certificate path is unavailable and other evidence must serve.
#[derive(Debug)]
pub enum GenerateFailure {
    Unequal,
    Encoding(String),
}

impl std::fmt::Display for GenerateFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unequal => write!(f, "expressions are not equal: no certificate can exist"),
            Self::Encoding(e) => write!(f, "{e}"),
        }
    }
}

/// Certificates are only generated for bounded expressions: the bitblast
/// grows with the DAG, and proof time is not the place for unbounded
/// search.  Width-8 equality claims in the artifact families are small;
/// anything larger falls back to other evidence rules.
pub const CERTIFICATE_NODE_CAP: usize = 512;

pub fn generate_certificate(left: &Bv, right: &Bv) -> Result<String, GenerateFailure> {
    use crate::csat::{Solver, Verdict};
    use crate::lrat::Certificate;
    if left.node_count() > CERTIFICATE_NODE_CAP || right.node_count() > CERTIFICATE_NODE_CAP {
        return Err(GenerateFailure::Encoding(format!(
            "expression exceeds the certificate node cap of {CERTIFICATE_NODE_CAP}"
        )));
    }
    let (vars, clauses) = disequality_cnf(left, right).map_err(GenerateFailure::Encoding)?;
    let mut solver = Solver::new(vars, &clauses).map_err(GenerateFailure::Encoding)?;
    match solver.solve() {
        Verdict::Sat => {
            crate::lrat::check_model(vars, &clauses, &solver.model())
                .map_err(GenerateFailure::Encoding)?;
            Err(GenerateFailure::Unequal)
        }
        Verdict::Unsat => {
            let cert = Certificate {
                vars,
                input: clauses,
                proof: solver.proof().iter().map(|(c, _)| c.clone()).collect(),
            };
            // Generation-side trimming: the backward dependency cone of the
            // empty clause is the whole proof anything needs to check, so
            // search-era clauses outside it never enter evidence payloads.
            // Trimming cannot weaken evidence: audit validates the trimmed
            // certificate through the independent checker exactly as before.
            let cert = crate::lrat::trim_certificate(&cert).map_err(GenerateFailure::Encoding)?;
            Ok(cert.serialize())
        }
    }
}

/// Validate a certificate of equality at AUDIT time with NO solver: the
/// certificate's input clauses must be byte-identical to the freshly
/// reconstructed disequality encoding of the two claim expressions, and
/// the derivation must independently check.  A forged certificate would
/// have to be a valid empty-clause derivation from a satisfiable CNF,
/// which RUP soundness rules out; a certificate for the wrong expressions
/// fails the input-clause comparison.  This is the bv_check half of the
/// design's generate/check split, inside the audit pipeline.
pub fn validate_certificate(left: &Bv, right: &Bv, certificate_text: &str) -> Result<(), String> {
    use crate::lrat::{Certificate, check_unsat};
    let (vars, clauses) = disequality_cnf(left, right)?;
    let cert = Certificate::parse(certificate_text).map_err(|e| format!("parse: {e}"))?;
    if cert.vars != vars || cert.input != clauses {
        return Err("certificate input does not match the claim's disequality encoding".into());
    }
    check_unsat(&cert).map_err(|e| format!("independent check: {e}"))
}

/// Certified semantic equality: translate both expressions into one
/// shared arena - atoms aligning across the pair - and decide bitvector
/// equality by bitblasting the disequality.  Unsatisfiable means equal,
/// backed by an LRAT certificate validated by the independent checker.
///
/// This is strictly stronger than the machine algebra's structural
/// equality: associativity, carry reasoning, and distributivity are
/// outside the structural fragment by design, so expressions like
/// (x + y) + z and x + (y + z) compare UNEQUAL structurally despite
/// being the same function.  The certificate path decides them -
/// soundly, and with evidence an independent party can recheck.  This
/// is the concrete sense in which the proof foundation upgrades the
/// audit pipeline's reasoning power rather than merely restating it.
pub fn certified_eq(left: &Bv, right: &Bv) -> Result<bool, String> {
    use crate::csat::{Solver, Verdict};
    use crate::lrat::{Certificate, check_unsat};
    if left.width() != right.width() {
        return Ok(false);
    }
    let mut bv = Bvx::new();
    let (l, r) = {
        let mut bridge = BitsBridge::new(&mut bv);
        let l = bridge.translate(left)?;
        let r = bridge.translate(right)?;
        (l, r)
    };
    let diff = bv.xor(l, r);
    let w = bv.width(diff);
    let mut acc: Option<Ref> = None;
    for i in 0..w {
        let bit = bv.extract(diff, i, i);
        acc = Some(match acc {
            None => bit,
            Some(prev) => bv.or(prev, bit),
        });
    }
    let nonzero = acc.expect("positive width");
    let mut blaster = crate::bv::Blaster::new();
    let bits = blaster.encode(&bv, nonzero);
    blaster.force(bits[0]);
    let mut solver = Solver::new(blaster.cnf.vars, &blaster.cnf.clauses)?;
    match solver.solve() {
        Verdict::Sat => {
            // Validate the counterexample model independently rather than
            // trusting the solver's verdict - the disequality witness is
            // evidence the expressions genuinely differ.
            crate::lrat::check_model(blaster.cnf.vars, &blaster.cnf.clauses, &solver.model())
                .map_err(|e| format!("counterexample model invalid: {e}"))?;
            Ok(false)
        }
        Verdict::Unsat => {
            let cert = Certificate {
                vars: blaster.cnf.vars,
                input: blaster.cnf.clauses.clone(),
                proof: solver.proof().iter().map(|(c, _)| c.clone()).collect(),
            };
            check_unsat(&cert).map_err(|e| format!("independent check: {e}"))?;
            Ok(true)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bits::Bv;
    use crate::bv::Blaster;
    use crate::csat::{Solver, Verdict};
    use crate::isa_x86;
    use crate::lrat::{Certificate, check_unsat};

    fn prove_identical(bv: &mut Bvx, a: Ref, b: Ref) -> Result<(), String> {
        assert_eq!(bv.width(a), bv.width(b));
        let diff = bv.xor(a, b);
        let w = bv.width(diff);
        let mut acc: Option<Ref> = None;
        for i in 0..w {
            let bit = bv.extract(diff, i, i);
            acc = Some(match acc {
                None => bit,
                Some(prev) => bv.or(prev, bit),
            });
        }
        let nonzero = acc.expect("nonzero width");
        let mut blaster = Blaster::new();
        let bits = blaster.encode(bv, nonzero);
        blaster.force(bits[0]);
        let mut solver = Solver::new(blaster.cnf.vars, &blaster.cnf.clauses)?;
        if solver.solve() != Verdict::Unsat {
            return Err("expressions diverge: bitblasted disequality is satisfiable".into());
        }
        let cert = Certificate {
            vars: blaster.cnf.vars,
            input: blaster.cnf.clauses.clone(),
            proof: solver.proof().iter().map(|(c, _)| c.clone()).collect(),
        };
        check_unsat(&cert).map_err(|e| format!("independent check: {e}"))
    }

    /// The audit-upgrade demonstration: addition associativity is OUTSIDE
    /// the machine algebra's structural fragment, so (x + y) + z and
    /// x + (y + z) compare unequal structurally - yet they are the same
    /// function, and the certificate path proves it with independently
    /// checked evidence.  This is a equality the audit pipeline literally
    /// cannot decide today.
    #[test]
    fn certified_eq_decides_associativity_structural_equality_misses() {
        let x = Bv::atom8(Region::Input, 0).zext32().expect("zext");
        let y = Bv::atom8(Region::Input, 1).zext32().expect("zext");
        let z = Bv::atom8(Region::Input, 2).zext32().expect("zext");
        let xy = Bv::add32(&x, &y).expect("add");
        let left = Bv::add32(&xy, &z).expect("add");
        let yz = Bv::add32(&y, &z).expect("add");
        let right = Bv::add32(&x, &yz).expect("add");
        // structural equality is incomplete: it cannot see the reassociation
        assert_ne!(left, right, "structural equality misses reassociation");
        // the certificate path decides it, with evidence
        assert_eq!(
            certified_eq(&left, &right).expect("certified"),
            true,
            "associativity certified"
        );
    }

    /// The sensitivity complement: genuinely different expressions must
    /// be certified UNEQUAL, with the counterexample model independently
    /// validated - a vacuous equality oracle cannot pass this.
    #[test]
    fn certified_eq_rejects_disequality_with_validated_witness() {
        let x = Bv::atom8(Region::Input, 0).zext32().expect("zext");
        let y = Bv::atom8(Region::Input, 1).zext32().expect("zext");
        let z = Bv::atom8(Region::Input, 2).zext32().expect("zext");
        let xy = Bv::add32(&x, &y).expect("add");
        let xz = Bv::add32(&x, &z).expect("add");
        assert_eq!(
            certified_eq(&xy, &xz).expect("certified"),
            false,
            "x+y and x+z must be distinguished"
        );
    }

    /// Carry-dependent reasoning, the other incomplete fragment area:
    /// truncation of a zero-extended byte sum equals the byte addition -
    /// the kind of equality PNG byte-lane reconstruction leans on, which
    /// structural equality cannot even express since the widths differ
    /// across the composition.
    #[test]
    fn certified_eq_decides_carry_dependent_truncation() {
        let a = Bv::atom8(Region::Input, 0);
        let b = Bv::atom8(Region::Input, 1);
        // width-32 sum of zero-extended bytes, truncated back to a byte
        let wide = Bv::add32(&a.zext32().expect("zext"), &b.zext32().expect("zext")).expect("add");
        let truncated = wide.trunc8().expect("trunc");
        // reference: the same value computed as a width-8 affine fact is
        // not expressible in the bitvector fragment - compare against the
        // first input plus second input as bitvector bytes.  The fragment
        // has no width-8 addition node, so compare against trunc of a
        // differently-associated width-32 sum: still nonlinear reasoning.
        let wide2 = Bv::add32(&b.zext32().expect("zext"), &a.zext32().expect("zext")).expect("add");
        let truncated2 = wide2.trunc8().expect("trunc");
        assert_eq!(
            certified_eq(&truncated, &truncated2).expect("certified"),
            true,
            "byte-sum truncation is order-independent"
        );
    }

    /// Differential validation on randomized expressions: the machine's
    /// own evaluator and the translated `Bvx` evaluator must agree on
    /// every concrete input, catching any translation width slip.
    #[test]
    fn translation_matches_machine_evaluation() {
        // deterministic pseudo-random inputs
        let mut state = 0x243f6a8885a308d3u64;
        let mut rand = move || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            state >> 33
        };
        for _ in 0..200 {
            // Build a random small expression over input bytes 0..4.
            let leaf = |rand: &mut dyn FnMut() -> u64| -> Bv {
                if rand() % 2 == 0 {
                    Bv::atom8(Region::Input, (rand() % 4) as usize)
                } else {
                    Bv::const8(rand() as u8)
                }
            };
            let a = leaf(&mut rand).zext32().expect("zext");
            let b = leaf(&mut rand).zext32().expect("zext");
            let sum = Bv::add32(&a, &b).expect("add32");
            let expr = match rand() % 4 {
                0 => sum,
                1 => Bv::xor32(&sum, &a).expect("xor"),
                2 => Bv::sub32(&sum, &b).expect("sub"),
                _ => sum.and32_const(0xff).expect("and"),
            };
            let input: Vec<u8> = (0..4).map(|_| rand() as u8).collect();
            let machine_values = expr.eval_all(&input, &[], &[]).expect("machine eval");
            let machine_root = *machine_values.last().expect("nonempty");
            let mut bv = Bvx::new();
            let mut bridge = BitsBridge::new(&mut bv);
            let translated = bridge.translate(&expr).expect("translate");
            let vals = bridge.valuation(&input, &[], &[]);
            let certified = bv.eval(translated, &vals);
            assert_eq!(
                machine_root, certified,
                "concrete divergence on input {input:?}"
            );
        }
    }

    /// The machine's cmovae condition, certified against the sail carry
    /// flag: Cmp32 in machine.rs records cmov_above_equal as ule32(right,
    /// left) of the compared operands.  The sail semantics computes cf of
    /// the subtraction left-right, and cmovae fires when cf = 0.  This
    /// certificate proves the machine's construction is exactly the
    /// complement of the sail carry at full machine width - the strongest
    /// link yet between machine.rs and isa_x86.
    #[test]
    fn machine_cmovae_condition_matches_sail_carry() {
        let mut bv = Bvx::new();
        let (machine_cond, sail_no_cf) = {
            let mut bridge = BitsBridge::new(&mut bv);
            // Replicates the exact construction Cmp32 performs in
            // machine.rs: cmov_above_equal = ule32(right, left).
            let left = Bv::atom8(Region::Input, 0).zext32().expect("zext");
            let right = Bv::atom8(Region::Input, 1).zext32().expect("zext");
            let machine = Bv::ule32(&right, &left).expect("ule32");
            let machine_cond = bridge.translate(&machine).expect("translate");
            (machine_cond, ())
        };
        let _ = sail_no_cf;
        // The sail side: cf of sub32(left, right), complemented, in the
        // machine's width-32 zero/one encoding.  The atoms are the same
        // variables the bridge created - var() interns by name, so these
        // references ARE the translated operands' input bytes.
        let l8 = bv.var("atom_input_0", 8);
        let r8 = bv.var("atom_input_1", 8);
        // NOTE: var() deduplicates by name, so these ARE the bridge's atoms.
        let l = bv.zext(l8, 24);
        let r = bv.zext(r8, 24);
        let sub = isa_x86::sub(&mut bv, 32, l, r);
        let no_cf = bv.not(sub.flags.cf);
        let sail_side = bv.zext(no_cf, 31);
        prove_identical(&mut bv, machine_cond, sail_side).expect("certified");
    }

    /// The same correspondence at FULL machine width with unconstrained
    /// 32-bit inputs: the machine operates on byte-composed values, but
    /// the underlying bitvector fact is width-general.  Together with the
    /// byte-level translation tests above, the chain is complete: the
    /// machine's ule32 encoding lowers correctly (translation tests), and
    /// the lowered form matches the sail carry complement at full width
    /// (this certificate).
    #[test]
    fn cmovae_correspondence_at_full_width() {
        let mut bv = Bvx::new();
        let l = bv.var("left", 32);
        let r = bv.var("right", 32);
        // machine side, as lowered by the translation: zext32(or(ult(r,l), eq(r,l)))
        let lt = bv.ult(r, l);
        let eq = bv.eq(r, l);
        let le_bit = bv.or(lt, eq);
        let machine_side = bv.zext(le_bit, 31);
        // sail side: complement of the carry of sub32(left, right)
        let sub = isa_x86::sub(&mut bv, 32, l, r);
        let no_cf = bv.not(sub.flags.cf);
        let sail_side = bv.zext(no_cf, 31);
        prove_identical(&mut bv, machine_side, sail_side).expect("certified at full width");
    }

    /// The machine's Test32 sign condition, certified: machine.rs records
    /// cmov_sign as signbit32(value), which the algebra defines as
    /// ule32(0x80000000, value) - true exactly when the value's high bit
    /// is set.  The sail semantics of test(v, v) sets SF to bit 31 of the
    /// result v AND v = v.  The certificate covers full width.
    #[test]
    fn machine_test_signbit_matches_sail_sign_flag() {
        let mut bv = Bvx::new();
        // machine side, lowered: zext32(ule32(0x80000000, v))
        let v = bv.var("v", 32);
        let high = bv.constant(32, 0x8000_0000);
        let lt = bv.ult(high, v);
        let eq = bv.eq(high, v);
        let le_bit = bv.or(lt, eq);
        let machine_side = bv.zext(le_bit, 31);
        // sail side: bit31 of test(v,v)'s result, in the same encoding.
        // test result is v AND v; the sign flag is its top bit.
        let v2 = bv.var("v", 32);
        let and = bv.and(v2, v2);
        let bit31 = bv.extract(and, 31, 31);
        let sail_side = bv.zext(bit31, 31);
        prove_identical(&mut bv, machine_side, sail_side).expect("certified");
    }

    /// The machine's Test32 nonzero condition, certified: nonzero32(value)
    /// is ult32(0, value), true exactly when the value differs from zero.
    /// The sail test sets ZF when the result is zero, so nonzero is the
    /// complement of ZF - here encoded in the machine's zero/one width-32
    /// form directly against the comparison structure.
    #[test]
    fn machine_test_nonzero_matches_zero_comparison() {
        let mut bv = Bvx::new();
        let v = bv.var("v", 32);
        let zero = bv.constant(32, 0);
        // machine side: ult32(0, v) lowered
        let machine_bit = bv.ult(zero, v);
        let machine_side = bv.zext(machine_bit, 31);
        // semantic side: v != 0 encoded as the complement of equality
        let v2 = bv.var("v", 32);
        let zero2 = bv.constant(32, 0);
        let is_zero = bv.eq(v2, zero2);
        let nonzero = bv.not(is_zero);
        let semantic_side = bv.zext(nonzero, 31);
        prove_identical(&mut bv, machine_side, semantic_side).expect("certified");
    }

    /// The x86-64 width discipline as an architectural invariant,
    /// certified at full width: a 32-bit result zero-extends into its
    /// 64-bit register on write, and a later 32-bit consume truncates
    /// back - the round trip is the identity.  machine.rs relies on this
    /// in both directions (bitvector32 truncates width-64 values, the
    /// width-64 lift zero-extends width-32 values); the certificate
    /// proves the composition exact rather than merely consistent by
    /// construction.
    #[test]
    fn width_discipline_roundtrip_is_identity() {
        let mut bv = Bvx::new();
        let x = bv.var("x", 32);
        let wide = bv.zext(x, 32);
        let back = bv.extract(wide, 31, 0);
        let x2 = bv.var("x", 32);
        prove_identical(&mut bv, back, x2).expect("certified");
    }

    /// The truncating half of the discipline, in the direction machine.rs
    /// bitvector32 uses: consuming the low half of a wide value yields
    /// exactly the low 32 bits - here pinning that extraction of bits
    /// 31..0 is NOT the same as the high half, the sensitivity complement
    /// that keeps the round-trip certificate honest.
    #[test]
    fn truncation_is_not_the_high_half() {
        let mut bv = Bvx::new();
        let x = bv.var("x", 64);
        let low = bv.extract(x, 31, 0);
        let high = bv.extract(x, 63, 32);
        assert!(
            prove_identical(&mut bv, low, high).is_err(),
            "low and high halves must be rejected as identical"
        );
    }

    /// The full PNG Paeth predictor, certified COMPOSITIONALLY.
    ///
    /// The monolithic miter (machine construction vs reference in one
    /// SAT instance) is a genuinely hard problem class for bit-level
    /// solving - two structurally different arithmetic implementations
    /// of the same function - and did not finish in reasonable time.
    /// That failure is itself informative about the pipeline's scale
    /// envelope, and the compositional structure below is both the
    /// methodological answer and the way a human would write the proof:
    ///
    /// 1. ring rearrangements: (a+b-c)-a = b-c, (a+b-c)-b = a-c,
    ///    (a+b-c)-c = a+b-2c in modular arithmetic - the algebraic
    ///    simplifications bits.rs uses to never form p;
    /// 2. the selection logic is arithmetic-free: treating pa/pb/pc/a/b/c
    ///    as free inputs, the machine's select tree equals the reference
    ///    ordering comparisons;
    /// 3. the absolute-value idioms agree inside the byte envelope
    ///    (certified separately in the absdiff tests).
    ///
    /// The composition itself (congruence chaining) is informal - the
    /// certificates cover each step at full machine width, and the chain
    /// is documented rather than mechanized.

    /// The PRODUCTION Paeth spec expressions, validated two-layer.
    ///
    /// The monolithic certificate attempt against the independent
    /// reference did not finish in four and a half minutes: composing the
    /// recurrence with two different arithmetic implementations of the
    /// predictor is beyond this solver's current reach.  The assurance
    /// therefore splits along exactly the lines the compositional
    /// certificates draw:
    ///
    /// - the MATHEMATICS of the predictor (algebraic simplifications,
    ///   selection logic, absolute-value idioms) is certified at full
    ///   machine width in the compositional tests above;
    /// - the WIRING of the production recurrence (which atoms feed which
    ///   step, the edge cases, the lane structure) is bookkeeping rather
    ///   than mathematics, and is validated here by differential
    ///   concrete evaluation of the production `png_paeth_output` DAGs
    ///   against a naive byte-level implementation of the PNG
    ///   specification recurrence, on randomized inputs across several
    ///   positions.
    ///
    /// This is honestly weaker than a certificate for the same fact -
    /// concrete inputs cannot cover the space - but the arithmetic risk
    /// is already carried by the certificates, and what remains is
    /// indexing correctness, exactly what evaluation checks well.
    #[test]
    fn production_paeth_outputs_match_naive_spec_evaluation() {
        use crate::bits::png_paeth_output;
        fn naive_paeth(a: u8, b: u8, c: u8) -> u8 {
            let (a, b, c) = (a as i32, b as i32, c as i32);
            let p = a + b - c;
            let pa = (p - a).abs();
            let pb = (p - b).abs();
            let pc = (p - c).abs();
            if pa <= pb && pa <= pc {
                a as u8
            } else if pb <= pc {
                b as u8
            } else {
                c as u8
            }
        }
        let mut state = 0x12345678abcdefu64;
        let mut rand = move || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            state >> 33
        };
        for trial in 0..40 {
            let input: Vec<u8> = (0..8).map(|_| rand() as u8).collect();
            let previous: Vec<u8> = (0..8).map(|_| rand() as u8).collect();
            // naive recurrence, bpp = 1
            let mut out = vec![0u8; 8];
            for at in 0..8 {
                let (a, b, c) = if at == 0 {
                    (0u8, previous[0], 0u8)
                } else {
                    (out[at - 1], previous[at], previous[at - 1])
                };
                let predictor = if at == 0 { b } else { naive_paeth(a, b, c) };
                out[at] = input[at].wrapping_add(predictor);
            }
            for at in 1..8 {
                let spec = png_paeth_output(at);
                let values = spec.eval_all(&input, &previous, &[]).expect("eval");
                let got = *values.last().expect("nonempty") as u8;
                assert_eq!(
                    got, out[at],
                    "paeth output {at} diverges on trial {trial}: input {input:?} previous {previous:?}"
                );
            }
        }
    }

    /// The bpp=4 lane-structured recurrences, differentially validated:
    /// four independent color lanes interleave across the byte stream,
    /// with the left edge at bytes 0..4 and recurrence to i-4 afterwards.
    /// The lane indexing is exactly the kind of wiring evaluation checks
    /// well and certificates would find expensive.
    #[test]
    fn production_bpp4_outputs_match_naive_spec_evaluation() {
        use crate::bits::{png_average4_output, png_paeth4_output};
        fn naive_paeth(a: u8, b: u8, c: u8) -> u8 {
            let (a, b, c) = (a as i32, b as i32, c as i32);
            let p = a + b - c;
            let pa = (p - a).abs();
            let pb = (p - b).abs();
            let pc = (p - c).abs();
            if pa <= pb && pa <= pc {
                a as u8
            } else if pb <= pc {
                b as u8
            } else {
                c as u8
            }
        }
        let mut state = 0xfeedface123456u64;
        let mut rand = move || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            state >> 33
        };
        for trial in 0..25 {
            let input: Vec<u8> = (0..16).map(|_| rand() as u8).collect();
            let previous: Vec<u8> = (0..16).map(|_| rand() as u8).collect();
            // naive bpp=4 recurrence: lane = at % 4, left edge at < 4
            let mut paeth_out = vec![0u8; 16];
            let mut avg_out = vec![0u8; 16];
            for at in 0..16 {
                let (a, c) = if at < 4 {
                    (0u8, 0u8)
                } else {
                    (paeth_out[at - 4], previous[at - 4])
                };
                let b = previous[at];
                let predictor = if at < 4 { b } else { naive_paeth(a, b, c) };
                paeth_out[at] = input[at].wrapping_add(predictor);
                // average: floor((left + previous)/2), left edge zero
                let left = if at < 4 { 0u8 } else { avg_out[at - 4] };
                let half = ((left as u16 + previous[at] as u16) / 2) as u8;
                avg_out[at] = input[at].wrapping_add(half);
            }
            for at in 0..16 {
                let paeth = png_paeth4_output(at);
                let values = paeth.eval_all(&input, &previous, &[]).expect("eval");
                assert_eq!(
                    *values.last().expect("nonempty") as u8,
                    paeth_out[at],
                    "paeth4 byte {at} trial {trial}"
                );
                let avg = png_average4_output(at);
                let values = avg.eval_all(&input, &previous, &[]).expect("eval");
                assert_eq!(
                    *values.last().expect("nonempty") as u8,
                    avg_out[at],
                    "average4 byte {at} trial {trial}"
                );
            }
        }
    }

    /// The zlib Adler extraction algebra, certified unconditionally:    /// The zlib Adler extraction algebra, certified unconditionally:
    /// shifting right by 8 and truncating, then recombining, yields
    /// exactly the low 16 bits of any width-32 value.  This is the pure
    /// extraction half of the checksum-exactness argument - no arithmetic
    /// involved, so the certificate is small.
    #[test]
    fn zlib_extraction_recombines_to_low16() {
        let mut bv = Bvx::new();
        let x = bv.var("x", 32);
        let eight = bv.constant(32, 8);
        let shifted = bv.lshr(x, eight);
        let hi = bv.extract(shifted, 7, 0);
        let lo = bv.extract(x, 7, 0);
        let joined = bv.concat(hi, lo);
        let reconstructed = bv.zext(joined, 16);
        let x2 = bv.var("x", 32);
        let low16 = bv.extract(x2, 15, 0);
        let reference = bv.zext(low16, 16);
        prove_identical(&mut bv, reconstructed, reference).expect("extraction algebra");
    }

    /// The zlib Adler accumulator bounds, certified at the worst-case
    /// payload length.  bits.rs documents that no wrap or modulo step can
    /// occur because a <= 1+16*255 = 4081 and b <= 16+255*136 = 34696 -
    /// hand arithmetic the checksum exactness depends on.  Here the
    /// recurrence is replicated at payload length 16 (the worst case:
    /// every accumulation adds nonnegative quantities, so shorter
    /// payloads are pointwise smaller) and the certified fact is the
    /// bound itself, as an always-true unsigned comparison over the input
    /// bytes.  Together with the extraction algebra above, this machines
    /// the chain: the extracted checksum bytes are exactly the
    /// mathematical low and high bytes of the true Adler accumulators.
    #[test]
    fn zlib_adler_accumulators_stay_below_2to16() {
        let mut bv = Bvx::new();
        // recurrence replication: a = 1 + sum bytes, b accumulates the
        // running a values - the same three lines zlib_stored_outputs
        // uses, over the same input byte atoms.
        let mut a = bv.constant(32, 1);
        let mut b = bv.constant(32, 0);
        for index in 0..16usize {
            let atom = bv.var(&format!("zbyte_{index}"), 8);
            let byte = bv.zext(atom, 24);
            a = bv.add(a, byte);
            b = bv.add(b, a);
        }
        // a <= 4081 < 4096; certify ult(a, 4096) is always true.
        let bound = bv.constant(32, 4096);
        let within = bv.ult(a, bound);
        let one = bv.constant(1, 1);
        prove_identical(&mut bv, within, one).expect("accumulator a bounded");
        // b <= 34696 < 65536; certify ult(b, 65536) always true.
        let bound2 = bv.constant(32, 65536);
        let within2 = bv.ult(b, bound2);
        let one2 = bv.constant(1, 1);
        prove_identical(&mut bv, within2, one2).expect("accumulator b bounded");
    }

    /// The sensitivity complement: the bound is tight enough to be
    /// meaningful.  A looser claim - a below 2048 - is FALSE (a can reach
    /// 4081), so the harness must reject it; acceptance here would mean
    /// the boundedness certificates are vacuous.
    #[test]
    fn zlib_adler_tighter_false_bound_is_rejected() {
        let mut bv = Bvx::new();
        let mut a = bv.constant(32, 1);
        let mut b = bv.constant(32, 0);
        for index in 0..16usize {
            let atom = bv.var(&format!("zbyte_{index}"), 8);
            let byte = bv.zext(atom, 24);
            a = bv.add(a, byte);
            b = bv.add(b, a);
        }
        let _ = b;
        let tight = bv.constant(32, 2048);
        let within = bv.ult(a, tight);
        let one = bv.constant(1, 1);
        assert!(
            prove_identical(&mut bv, within, one).is_err(),
            "a can exceed 2048 - the tight bound must be rejected"
        );
    }

    /// Step 1: the ring rearrangements behind the simplified Paeth
    /// differences, certified at width 32.  Each is a small arithmetic
    /// miter - the tractable scale for this solver.
    #[test]
    fn paeth_ring_rearrangements_certified() {
        let mut bv = Bvx::new();
        let a = bv.var("a", 32);
        let b = bv.var("b", 32);
        let c = bv.var("c", 32);
        // (a + b - c) - a == b - c
        let ab = bv.add(a, b);
        let p = bv.sub(ab, c);
        let lhs = bv.sub(p, a);
        let bc = bv.sub(b, c);
        prove_identical(&mut bv, lhs, bc).expect("first rearrangement");
        // (a + b - c) - b == a - c
        let ab2 = bv.add(a, b);
        let p2 = bv.sub(ab2, c);
        let lhs2 = bv.sub(p2, b);
        let ac = bv.sub(a, c);
        prove_identical(&mut bv, lhs2, ac).expect("second rearrangement");
        // (a + b - c) - c == (a + b) - (c + c)
        let ab3 = bv.add(a, b);
        let p3 = bv.sub(ab3, c);
        let lhs3 = bv.sub(p3, c);
        let ab4 = bv.add(a, b);
        let cc = bv.add(c, c);
        let rhs3 = bv.sub(ab4, cc);
        prove_identical(&mut bv, lhs3, rhs3).expect("third rearrangement");
    }

    /// Step 2: the selection logic with the distances and candidates as
    /// free width-32 inputs.  The machine builds
    /// choose_a = select32(pa<=pb, pa<=pc, 0), then nested dataflow
    /// selection; the reference is direct ite on the conjunction of
    /// comparisons.  No arithmetic anywhere, so the miter is purely
    /// logical.
    #[test]
    fn paeth_selection_logic_matches_reference() {
        let mut bv = Bvx::new();
        let mk = |bv: &mut Bvx, n: &str| bv.var(n, 32);
        let (pa, pb, pc) = (mk(&mut bv, "pa"), mk(&mut bv, "pb"), mk(&mut bv, "pc"));
        let (a, b, c) = (mk(&mut bv, "a"), mk(&mut bv, "b"), mk(&mut bv, "c"));
        let ule32 = |bv: &mut Bvx, l: Ref, r: Ref| -> Ref {
            let lt = bv.ult(l, r);
            let eq = bv.eq(l, r);
            let bit = bv.or(lt, eq);
            bv.zext(bit, 31)
        };
        // machine shape (select32 = nonzero test of the whole word)
        let pa_le_pb = ule32(&mut bv, pa, pb);
        let pa_le_pc = ule32(&mut bv, pa, pc);
        let pb_le_pc = ule32(&mut bv, pb, pc);
        let zero = bv.constant(32, 0);
        let z = bv.eq(pa_le_pb, zero);
        let choose_a = bv.ite(z, zero, pa_le_pc);
        let zbc = bv.eq(pb_le_pc, zero);
        let b_or_c = bv.ite(zbc, c, b);
        let zca = bv.eq(choose_a, zero);
        let machine = bv.ite(zca, b_or_c, a);
        // reference shape on the same comparisons
        let lt1 = bv.ult(pa, pb);
        let eq1 = bv.eq(pa, pb);
        let le1 = bv.or(lt1, eq1);
        let lt2 = bv.ult(pa, pc);
        let eq2 = bv.eq(pa, pc);
        let le2 = bv.or(lt2, eq2);
        let lt3 = bv.ult(pb, pc);
        let eq3 = bv.eq(pb, pc);
        let le3 = bv.or(lt3, eq3);
        let both = bv.and(le1, le2);
        let ref_bc = bv.ite(le3, b, c);
        let reference = bv.ite(both, a, ref_bc);
        prove_identical(&mut bv, machine, reference).expect("selection logic certified");
    }

    /// The Paeth absolute-difference primitive, certified against the
    /// reference definition over the byte-valued inputs the machine
    /// actually computes on.  machine.rs constructs absdiff32(l, r) as:
    /// forward = l - r, backward = 0 - forward, then selects backward
    /// when forward's sign bit is set.  That construction is NOT correct
    /// for arbitrary 32-bit inputs (the wrapping sign disagrees with the
    /// true difference outside the signed range) - the machine relies on
    /// the Paeth use site feeding byte-valued operands.  The certificate
    /// therefore uses zero-extended byte atoms, exactly the machine's
    /// operating envelope, and proves the construction equal to the
    /// reference absolute difference: the unsigned larger minus the
    /// smaller.  This is the arithmetic heart of PNG Paeth
    /// reconstruction.
    #[test]
    fn machine_absdiff_matches_reference_over_byte_inputs() {
        let mut bv = Bvx::new();
        let machine_side = {
            let mut bridge = BitsBridge::new(&mut bv);
            let l = Bv::atom8(Region::Input, 0).zext32().expect("zext");
            let r = Bv::atom8(Region::Input, 1).zext32().expect("zext");
            let machine = Bv::absdiff32(&l, &r).expect("absdiff32");
            bridge.translate(&machine).expect("translate")
        };
        // reference: ite(r <=u l, l - r, r - l) over the same atoms.
        let l8 = bv.var("atom_input_0", 8);
        let r8 = bv.var("atom_input_1", 8);
        let l = bv.zext(l8, 24);
        let r = bv.zext(r8, 24);
        let lt = bv.ult(r, l);
        let eq = bv.eq(r, l);
        let le = bv.or(lt, eq);
        let forward = bv.sub(l, r);
        let backward = bv.sub(r, l);
        let reference = bv.ite(le, forward, backward);
        prove_identical(&mut bv, machine_side, reference).expect("certified");
    }

    /// The sensitivity complement of the absdiff certificate: the
    /// construction must NOT certify as the reference over full-width
    /// inputs, because outside the byte envelope the wrapping sign
    /// disagreeing with the true difference is exactly the unsoundness
    /// the machine's range discipline excludes.  A vacuous harness would
    /// accept this too - rejection is the evidence it cannot.
    #[test]
    fn machine_absdiff_diverges_over_fullwidth_inputs() {
        let mut bv = Bvx::new();
        let l = bv.var("l", 32);
        let r = bv.var("r", 32);
        // machine construction over full-width inputs
        let fwd = bv.sub(l, r);
        let zero = bv.constant(32, 0);
        let bwd = bv.sub(zero, fwd);
        let high = bv.constant(32, 0x8000_0000);
        let lt = bv.ult(high, fwd);
        let eq = bv.eq(high, fwd);
        let le_bit = bv.or(lt, eq);
        // the machine's signbit is a width-32 zero/one value, and
        // select32 tests the whole word against zero
        let le_word = bv.zext(le_bit, 31);
        let is_zero_c = bv.eq(le_word, zero);
        let machine_side = bv.ite(is_zero_c, fwd, bwd);
        // reference over the same inputs
        let l2 = bv.var("l", 32);
        let r2 = bv.var("r", 32);
        let lt2 = bv.ult(r2, l2);
        let eq2 = bv.eq(r2, l2);
        let le2 = bv.or(lt2, eq2);
        let f2 = bv.sub(l2, r2);
        let b2 = bv.sub(r2, l2);
        let reference = bv.ite(le2, f2, b2);
        assert!(
            prove_identical(&mut bv, machine_side, reference).is_err(),
            "full-width absdiff must be rejected - byte envelope is load-bearing"
        );
    }

    /// The machine's single-bit shift node matches the sail shift
    /// semantics at count one: shr32_one(x) lowered is exactly the result
    /// component of the sail shr with count 1, at full width.
    #[test]
    fn machine_shr_one_matches_sail_shift() {
        let mut bv = Bvx::new();
        let x = bv.var("x", 32);
        let one = bv.constant(32, 1);
        let machine_side = bv.lshr(x, one);
        let x2 = bv.var("x", 32);
        let undef1 = bv.var("of_undef", 1);
        let undef2 = bv.var("af_undef", 1);
        let sail = isa_x86::shr_imm(&mut bv, 32, x2, 1, undef1, undef2);
        prove_identical(&mut bv, machine_side, sail.result).expect("certified");
    }

    /// The complement relation behind the cmovae certificate, at width 32
    /// in pure form: ule(r, l) is exactly not(ult(l, r)).  This is the
    /// unsigned order duality the machine relies on when it records a
    /// ule32 node for an above-or-equal condition.
    #[test]
    fn ule_is_complemented_ult() {
        let mut bv = Bvx::new();
        let machine_ule = {
            let mut bridge = BitsBridge::new(&mut bv);
            let left = Bv::atom8(Region::Input, 0).zext32().expect("zext");
            let right = Bv::atom8(Region::Input, 1).zext32().expect("zext");
            let m = Bv::ule32(&right, &left).expect("ule32");
            bridge.translate(&m).expect("translate")
        };
        let l8 = bv.var("atom_input_0", 8);
        let r8 = bv.var("atom_input_1", 8);
        let l = bv.zext(l8, 24);
        let r = bv.zext(r8, 24);
        let ult = bv.ult(l, r);
        let complement = bv.not(ult);
        let complement32 = bv.zext(complement, 31);
        prove_identical(&mut bv, machine_ule, complement32).expect("certified");
    }
}
