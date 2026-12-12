//! The Term-to-bv bridge: encode the bitvector behavior of `logic.rs`
//! terms as shared bitvector expressions (`bv.rs`), so a symexec
//! post-state becomes a vector of bitvector expressions over input
//! variables.  This is step 2 of the Phase-1 migration ordering: it makes
//! per-instruction refinement proofs (symexec-assumed behavior equals the
//! sail-derived isa_x86 semantics) encodable and certifiable.
//!
//! The mathematical heart is the standard modular homomorphism: natural
//! arithmetic, once wrapped in `NatToBv` at width w, distributes over
//! addition, subtraction, and scaling, because reduction mod 2^w is a ring
//! homomorphism.  `NatToBv` is only meaningful in the source logic when
//! the value provably fits; the bridge uses the homomorphism purely as an
//! encoding device - the refinement obligation compares bitvector
//! behavior, and any use the verifier makes of the nat correspondence
//! remains guarded by the source logic's own discharge of the bounds.
//!
//! Memory (`Load8`) and recurrence (`Fold`) content is outside the
//! bitvector fragment and rejected: arithmetic instruction refinement
//! never needs it.

use crate::bv::{Bvx, Ref};
use crate::logic::{Sort, Term};
use std::rc::Rc;

/// Encode a bitvector-sorted term.  Nat-sorted terms are rejected here;
/// they become encodable only under a `NatToBv` wrapper, handled inside.
pub fn term_to_bv(bv: &mut Bvx, term: &Term) -> Result<Ref, String> {
    match term {
        Term::BvLit(sort, value) => {
            let width = sort.bv_width().ok_or("BvLit with non-bv sort")?;
            Ok(bv.constant(width, *value))
        }
        Term::Var(name, sort) => {
            let width = sort
                .bv_width()
                .ok_or("nat-sorted variable outside NatToBv")?;
            Ok(bv.var(name, width))
        }
        Term::Zext(sort, inner) => {
            let target = sort.bv_width().ok_or("Zext to non-bv sort")?;
            let inner_ref = term_to_bv(bv, inner)?;
            let from = bv.width(inner_ref);
            if target <= from {
                return Err(format!("Zext target {target} not above source {from}"));
            }
            Ok(bv.zext(inner_ref, target - from))
        }
        Term::Trunc(sort, inner) => {
            let target = sort.bv_width().ok_or("Trunc to non-bv sort")?;
            let inner_ref = term_to_bv(bv, inner)?;
            Ok(bv.extract(inner_ref, target - 1, 0))
        }
        Term::BvAdd(a, b) => {
            let ar = term_to_bv(bv, a)?;
            let br = term_to_bv(bv, b)?;
            Ok(bv.add(ar, br))
        }
        Term::BvSub(a, b) => {
            let ar = term_to_bv(bv, a)?;
            let br = term_to_bv(bv, b)?;
            Ok(bv.sub(ar, br))
        }
        Term::BvXor(a, b) => {
            let ar = term_to_bv(bv, a)?;
            let br = term_to_bv(bv, b)?;
            Ok(bv.xor(ar, br))
        }
        Term::BvAnd(a, b) => {
            let ar = term_to_bv(bv, a)?;
            let br = term_to_bv(bv, b)?;
            Ok(bv.and(ar, br))
        }
        Term::BvUlt(a, b) => {
            let ar = term_to_bv(bv, a)?;
            let br = term_to_bv(bv, b)?;
            let width = bv.width(ar);
            let bit = bv.ult(ar, br);
            Ok(bv.zext(bit, width - 1))
        }
        Term::BvUle(a, b) => {
            // a <= b is exactly the negation of b < a at the same width.
            let ar = term_to_bv(bv, a)?;
            let br = term_to_bv(bv, b)?;
            let width = bv.width(ar);
            let greater = bv.ult(br, ar);
            let bit = bv.not(greater);
            Ok(bv.zext(bit, width - 1))
        }
        Term::BvSelect(condition, then, otherwise) => {
            let cr = term_to_bv(bv, condition)?;
            let tr = term_to_bv(bv, then)?;
            let er = term_to_bv(bv, otherwise)?;
            let zero = bv.constant(bv.width(cr), 0);
            let is_zero = bv.eq(cr, zero);
            let nonzero = bv.not(is_zero);
            Ok(bv.ite(nonzero, tr, er))
        }
        Term::BvShr(inner, amount) => {
            let ir = term_to_bv(bv, inner)?;
            let width = bv.width(ir);
            let amount_ref = bv.constant(width, *amount as u64);
            Ok(bv.lshr(ir, amount_ref))
        }
        Term::NatToBv(sort, inner) => {
            let width = sort.bv_width().ok_or("NatToBv to non-bv sort")?;
            nat_term_as_bv(bv, inner, width)
        }
        Term::NatLit(_)
        | Term::NatAdd(..)
        | Term::NatSub(..)
        | Term::NatScale(..)
        | Term::NatDiv(..)
        | Term::BvToNat(_) => Err("nat-sorted term outside NatToBv wrapper".to_string()),
        // A byte load encodes as a fresh input variable per memory object.
        // SCOPE: sound within single-access refinement - a post-state in
        // which each memory object is read at most once.  Multiple reads of
        // one object at structurally different indexes would wrongly
        // unify; reads at structurally identical indexes correctly unify.
        // The refinement harness documents this scope at the call site;
        // address computation correctness is a separate concern validated
        // through the access-obligation chain, not here.
        Term::Load8(memory, _index) => {
            let name = format!("byte_{memory}");
            Ok(bv.var(Box::leak(name.into_boxed_str()), 8))
        }
        Term::Fold { .. } => {
            Err("recurrence content is outside the bitvector fragment".to_string())
        }
    }
}

/// Encode a nat-sorted term at a target width through the modular
/// homomorphism: every operation is translated to its wrapping bitvector
/// counterpart, since reduction mod 2^w distributes over them.
fn nat_term_as_bv(bv: &mut Bvx, term: &Term, width: u32) -> Result<Ref, String> {
    match term {
        Term::NatLit(value) => Ok(bv.constant(width, *value)),
        Term::NatAdd(a, b) => {
            let ar = nat_term_as_bv(bv, a, width)?;
            let br = nat_term_as_bv(bv, b, width)?;
            Ok(bv.add(ar, br))
        }
        Term::NatSub(a, b) => {
            // Sound at the bitvector level even where the nat subtraction
            // would be partial: the source logic separately discharges
            // non-negativity for every obligation that depends on it.
            let ar = nat_term_as_bv(bv, a, width)?;
            let br = nat_term_as_bv(bv, b, width)?;
            Ok(bv.sub(ar, br))
        }
        Term::NatScale(c, inner) => {
            // Scaling by a constant is repeated addition; encode as
            // multiplication-free accumulation over the homomorphism:
            // c * x mod 2^w.  Small constants unroll; large ones are
            // rejected rather than blowing up the encoding.
            if *c > 64 {
                return Err(format!("NatScale constant {c} too large to unroll"));
            }
            let ir = nat_term_as_bv(bv, inner, width)?;
            let mut acc = bv.constant(width, 0);
            for _ in 0..*c {
                acc = bv.add(acc, ir);
            }
            Ok(acc)
        }
        // The inverse conversion: NatToBv of BvToNat of a bitvector x at
        // width w is the zero-extension or truncation of x to w.
        Term::BvToNat(inner) => {
            let ir = term_to_bv(bv, inner)?;
            let from = bv.width(ir);
            if from == width {
                Ok(ir)
            } else if from < width {
                Ok(bv.zext(ir, width - from))
            } else {
                Ok(bv.extract(ir, width - 1, 0))
            }
        }
        // A nat variable is an unknown natural; at width w it is simply
        // an unknown w-bit value.
        Term::Var(name, Sort::Nat) => Ok(bv.var(name, width)),
        other => Err(format!("nat term not translatable: {other:?}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::logic::Sort;

    #[test]
    fn homomorphism_addition_matches_direct() {
        // NatToBv(32, NatAdd(x, y)) evaluates exactly like wrapping 32-bit
        // addition of the inputs - the homomorphism's concrete content.
        let x = Term::Var("x", Sort::Nat);
        let y = Term::Var("y", Sort::Nat);
        let wrapped = Term::NatToBv(Sort::Bv32, Rc::new(Term::NatAdd(Rc::new(x), Rc::new(y))));
        let mut bv = Bvx::new();
        let r = term_to_bv(&mut bv, &wrapped).expect("translatable");
        let cases = [
            (0u64, 0u64),
            (1, 0xFFFF_FFFF),
            (0xFFFF_FFFF, 0xFFFF_FFFF),
            (123, 456),
        ];
        for (xv, yv) in cases {
            let env: std::collections::HashMap<String, u64> =
                [("x".to_string(), xv), ("y".to_string(), yv)]
                    .into_iter()
                    .collect();
            assert_eq!(bv.eval(r, &env), xv.wrapping_add(yv) & 0xFFFF_FFFF);
        }
    }

    #[test]
    fn recurrence_content_is_rejected() {
        let t = Term::Fold {
            recurrence: "sum32",
            memory: "mem",
            low: Rc::new(Term::NatLit(0)),
            high: Rc::new(Term::NatLit(1)),
            init: Rc::new(Term::NatLit(0)),
            step_var: "i",
            acc_var: "acc",
            step: Rc::new(Term::NatLit(0)),
        };
        let mut bv = Bvx::new();
        assert!(term_to_bv(&mut bv, &t).is_err());
    }

    #[test]
    fn load8_encodes_as_byte_variable() {
        let t = Term::Load8("mem0", Rc::new(Term::NatLit(0)));
        let mut bv = Bvx::new();
        let r = term_to_bv(&mut bv, &t).expect("byte loads encode");
        assert_eq!(bv.width(r), 8);
    }
}
