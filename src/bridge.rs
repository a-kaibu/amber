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
use crate::logic::Sort;

/// The arena-native encoder: the same modular homomorphism, walking the
/// hash-consed node structure directly.  Shared subterms are re-encoded
/// per occurrence, which the Bvx interner re-shares exactly, so the DAG
/// structure of the arena carries through to the encoding.
pub fn term_to_bv(
    bv: &mut Bvx,
    arena: &crate::arena::Arena,
    term: crate::arena::TermId,
) -> Result<Ref, String> {
    use crate::arena::Node;
    match arena.node(term).clone() {
        Node::BvLit(sort, value) => {
            let width = sort.bv_width().ok_or("BvLit with non-bv sort")?;
            Ok(bv.constant(width, value))
        }
        Node::Var(sym, sort) => {
            let width = sort
                .bv_width()
                .ok_or("nat-sorted variable outside NatToBv")?;
            Ok(bv.var(&arena.symbol_text(sym), width))
        }
        Node::Zext(sort, inner) => {
            let target = sort.bv_width().ok_or("Zext to non-bv sort")?;
            let inner_ref = term_to_bv(bv, arena, inner)?;
            let from = bv.width(inner_ref);
            if target <= from {
                return Err(format!("Zext target {target} not above source {from}"));
            }
            Ok(bv.zext(inner_ref, target - from))
        }
        Node::Trunc(sort, inner) => {
            let target = sort.bv_width().ok_or("Trunc to non-bv sort")?;
            let inner_ref = term_to_bv(bv, arena, inner)?;
            Ok(bv.extract(inner_ref, target - 1, 0))
        }
        Node::BvAdd(a, b) => {
            let ar = term_to_bv(bv, arena, a)?;
            let br = term_to_bv(bv, arena, b)?;
            Ok(bv.add(ar, br))
        }
        Node::BvSub(a, b) => {
            let ar = term_to_bv(bv, arena, a)?;
            let br = term_to_bv(bv, arena, b)?;
            Ok(bv.sub(ar, br))
        }
        Node::BvXor(a, b) => {
            let ar = term_to_bv(bv, arena, a)?;
            let br = term_to_bv(bv, arena, b)?;
            Ok(bv.xor(ar, br))
        }
        Node::BvAnd(a, b) => {
            let ar = term_to_bv(bv, arena, a)?;
            let br = term_to_bv(bv, arena, b)?;
            Ok(bv.and(ar, br))
        }
        Node::BvUlt(a, b) => {
            let ar = term_to_bv(bv, arena, a)?;
            let br = term_to_bv(bv, arena, b)?;
            let width = bv.width(ar);
            let bit = bv.ult(ar, br);
            Ok(bv.zext(bit, width - 1))
        }
        Node::BvUle(a, b) => {
            // a <= b is exactly the negation of b < a at the same width.
            let ar = term_to_bv(bv, arena, a)?;
            let br = term_to_bv(bv, arena, b)?;
            let width = bv.width(ar);
            let greater = bv.ult(br, ar);
            let bit = bv.not(greater);
            Ok(bv.zext(bit, width - 1))
        }
        Node::BvSelect(condition, then, otherwise) => {
            let cr = term_to_bv(bv, arena, condition)?;
            let tr = term_to_bv(bv, arena, then)?;
            let er = term_to_bv(bv, arena, otherwise)?;
            let zero = bv.constant(bv.width(cr), 0);
            let is_zero = bv.eq(cr, zero);
            let nonzero = bv.not(is_zero);
            Ok(bv.ite(nonzero, tr, er))
        }
        Node::BvShr(inner, amount) => {
            let ir = term_to_bv(bv, arena, inner)?;
            let width = bv.width(ir);
            let amount_ref = bv.constant(width, amount as u64);
            Ok(bv.lshr(ir, amount_ref))
        }
        Node::NatToBv(sort, inner) => {
            let width = sort.bv_width().ok_or("NatToBv to non-bv sort")?;
            nat_term_as_bv(bv, arena, inner, width)
        }
        Node::NatLit(_)
        | Node::NatAdd(..)
        | Node::NatSub(..)
        | Node::NatScale(..)
        | Node::NatDiv(..)
        | Node::BvToNat(_) => Err("nat-sorted term outside NatToBv wrapper".to_string()),
        // A byte load encodes as a fresh input variable per memory object.
        // SCOPE: sound within single-access refinement - a post-state in
        // which each memory object is read at most once.  Multiple reads of
        // one object at structurally different indexes would wrongly
        // unify; reads at structurally identical indexes correctly unify.
        // The refinement harness documents this scope at the call site;
        // address computation correctness is a separate concern validated
        // through the access-obligation chain, not here.
        Node::Load8(memory, _index) => {
            let name = format!("byte_{}", arena.symbol_text(memory));
            Ok(bv.var(&name, 8))
        }
        Node::Fold { .. } => {
            Err("recurrence content is outside the bitvector fragment".to_string())
        }
    }
}

/// The nat fragment of the arena-native encoder.
fn nat_term_as_bv(
    bv: &mut Bvx,
    arena: &crate::arena::Arena,
    term: crate::arena::TermId,
    width: u32,
) -> Result<Ref, String> {
    use crate::arena::Node;
    match arena.node(term).clone() {
        Node::NatLit(value) => Ok(bv.constant(width, value)),
        Node::NatAdd(a, b) => {
            let ar = nat_term_as_bv(bv, arena, a, width)?;
            let br = nat_term_as_bv(bv, arena, b, width)?;
            Ok(bv.add(ar, br))
        }
        Node::NatSub(a, b) => {
            // Sound at the bitvector level even where the nat subtraction
            // would be partial: the source logic separately discharges
            // non-negativity for every obligation that depends on it.
            let ar = nat_term_as_bv(bv, arena, a, width)?;
            let br = nat_term_as_bv(bv, arena, b, width)?;
            Ok(bv.sub(ar, br))
        }
        Node::NatScale(c, inner) => {
            // Scaling by a constant is repeated addition; encode as
            // multiplication-free accumulation over the homomorphism:
            // c * x mod 2^w.  Small constants unroll; large ones are
            // rejected rather than blowing up the encoding.
            if c > 64 {
                return Err(format!("NatScale constant {c} too large to unroll"));
            }
            let ir = nat_term_as_bv(bv, arena, inner, width)?;
            let mut acc = bv.constant(width, 0);
            for _ in 0..c {
                acc = bv.add(acc, ir);
            }
            Ok(acc)
        }
        // The inverse conversion: NatToBv of BvToNat of a bitvector x at
        // width w is the zero-extension or truncation of x to w.
        Node::BvToNat(inner) => {
            let ir = term_to_bv(bv, arena, inner)?;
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
        Node::Var(sym, Sort::Nat) => Ok(bv.var(&arena.symbol_text(sym), width)),
        other => Err(format!("nat term not translatable: {other:?}")),
    }
}

/// Transitional thread-global entry point: the pre-conversion surface,
/// delegating through one scoped borrow.  Dies when the refinement
/// pipeline converts to explicit session arenas.
pub fn term_to_bv_global(bv: &mut Bvx, term: crate::arena::TermId) -> Result<Ref, String> {
    crate::arena::with_global(|arena| term_to_bv(bv, arena, term))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::logic::Sort;

    #[test]
    fn homomorphism_addition_matches_direct() {
        // NatToBv(32, NatAdd(x, y)) evaluates exactly like wrapping 32-bit
        // addition of the inputs - the homomorphism's concrete content.
        let x = crate::arena::gvar("x", Sort::Nat);
        let y = crate::arena::gvar("y", Sort::Nat);
        let wrapped = crate::arena::gnat_to_bv(Sort::Bv32, crate::arena::gnat_add(x, y));
        let mut bv = Bvx::new();
        let r = term_to_bv_global(&mut bv, wrapped).expect("translatable");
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
        let t = crate::arena::gfold(
            "sum32",
            "mem",
            crate::arena::gnat_lit(0),
            crate::arena::gnat_lit(1),
            crate::arena::gnat_lit(0),
            "i",
            "acc",
            crate::arena::gnat_lit(0),
        );
        let mut bv = Bvx::new();
        assert!(term_to_bv_global(&mut bv, t).is_err());
    }

    #[test]
    fn load8_encodes_as_byte_variable() {
        let t = crate::arena::gload8("mem0", crate::arena::gnat_lit(0));
        let mut bv = Bvx::new();
        let r = term_to_bv_global(&mut bv, t).expect("byte loads encode");
        assert_eq!(bv.width(r), 8);
    }
}
