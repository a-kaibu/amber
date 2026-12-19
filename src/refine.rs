//! Per-instruction refinement proofs: certify that the bitvector behavior
//! symexec assumes equals the sail-derived isa_x86 semantics.
//!
//! This is step 3 of the Phase-1 migration ordering and the conversion
//! validation the kohaku design requires: the verifier's transition
//! functions are not trusted because they are hand-written, but because
//! each carries an independently checkable proof that it computes the same
//! bitvector function as the transliterated sail-x86 semantics.
//!
//! Method: symbolic-execute one instruction in symexec over the entry
//! state (registers are fresh `entry_*` bitvector variables), encode the
//! post-state term through the bridge, encode the isa_x86 semantics over
//! the same variables, and prove their outputs identical - the
//! disequality is unsatisfiable, certified by an LRAT-proof the
//! independent checker validates.
//!
//! Scope honesty: symexec deliberately abstracts - it does not track
//! CF/OF/AF/SF/PF at all, and ZF only as a source value whose zeroness
//! matters.  The refinement here is exactly on what symexec assumes: the
//! result register value.  Nothing more is claimed.

use crate::bv::{Blaster, Bvx, Ref};
use crate::csat::{Solver, Verdict};
use crate::lrat::{Certificate, check_unsat};

/// Encode the disequality of two same-width expressions into an existing
/// bit-blaster and force the difference to be nonzero.  Callers that need
/// model extraction can pre-encode their input variables in the same
/// blaster before calling this; certificate-oriented callers normally use
/// `disequality_cnf` so encoding is self-contained and reproducible.
pub fn encode_disequality(
    blaster: &mut Blaster,
    bv: &mut Bvx,
    a: Ref,
    b: Ref,
) -> Result<(), String> {
    if bv.width(a) != bv.width(b) {
        return Err(format!(
            "cannot compare widths {} and {}",
            bv.width(a),
            bv.width(b)
        ));
    }
    let diff = bv.xor(a, b);
    let width = bv.width(diff);
    let mut acc: Option<Ref> = None;
    for i in 0..width {
        let bit = bv.extract(diff, i, i);
        acc = Some(match acc {
            None => bit,
            Some(prev) => bv.or(prev, bit),
        });
    }
    let nonzero = acc.ok_or("zero-width comparison")?;
    let bits = blaster.encode(bv, nonzero);
    blaster.force(bits[0]);
    Ok(())
}

/// The self-contained CNF whose satisfying assignments are exactly input
/// valuations on which the two expressions differ.
pub fn disequality_cnf(bv: &mut Bvx, a: Ref, b: Ref) -> Result<(u32, Vec<Vec<i32>>), String> {
    let mut blaster = Blaster::new();
    encode_disequality(&mut blaster, bv, a, b)?;
    Ok((blaster.cnf.vars, blaster.cnf.clauses.clone()))
}

/// Validate an archived unsatisfiability certificate against the exact
/// disequality formula it claims to refute, then run the independent LRAT
/// checker.  The certificate's embedded input clauses are never trusted.
pub fn validate_identical_certificate(
    bv: &mut Bvx,
    a: Ref,
    b: Ref,
    cert: &Certificate,
) -> Result<(), String> {
    let (vars, cnf) = disequality_cnf(bv, a, b)?;
    if cert.vars != vars {
        return Err(format!(
            "certificate variable count {} differs from recomputed {vars}",
            cert.vars
        ));
    }
    if cert.input != cnf {
        return Err("certificate input clauses differ from the recomputed disequality".into());
    }
    check_unsat(cert).map_err(|e| format!("independent checker rejects the proof: {e}"))
}

/// Prove two same-width expressions identical everywhere: encode their
/// disequality, solve, and validate the certificate independently.
/// Returns the certificate on success so callers can archive it.
pub fn prove_identical(bv: &mut Bvx, a: Ref, b: Ref) -> Result<Certificate, String> {
    let (vars, cnf) = disequality_cnf(bv, a, b)?;
    let mut solver = Solver::new(vars, &cnf)?;
    if solver.solve() != Verdict::Unsat {
        return Err("expressions differ: a counterexample input exists".to_string());
    }
    let proof: Vec<Vec<i32>> = solver.proof().iter().map(|(c, _)| c.clone()).collect();
    let cert = Certificate {
        vars,
        input: cnf,
        proof,
    };
    // Generation-side trimming: search-era clauses the final derivation
    // never uses are dropped, so every consumer of this certificate -
    // test suites, audit evidence, CI measurement - checks a smaller
    // proof.  The trimmed proof is what gets independently checked here,
    // exactly as an audit would.
    let cert = crate::lrat::trim_certificate(&cert)?;
    check_unsat(&cert).map_err(|e| format!("independent checker rejects the proof: {e}"))?;
    Ok(cert)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bridge::term_to_bv_global;
    use crate::isa_x86;
    use crate::symexec::State;
    use crate::x86::Insn;

    /// The vertical slice: symexec's Add32 transition computes exactly the
    /// sail-derived add-in-zero-extended-write32 semantics.
    #[test]
    fn add32_result_matches_isa_semantics() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(
                &crate::arena::garena(),
                &Insn::Add32 { dst: 0, src: 1 },
                0,
                &[],
            )
            .expect("step");
        let post = state.regs[0].clone();

        let mut bv = Bvx::new();
        let sym = term_to_bv_global(&mut bv, post).expect("post-state translatable");

        // The isa-side composition over the same entry variables:
        // low 32 bits of each operand added at width 32, zero-extended
        // through the 32-bit register write.
        let dst64 = bv.var("entry_rax", 64);
        let src64 = bv.var("entry_rcx", 64);
        let a32 = bv.extract(dst64, 31, 0);
        let b32 = bv.extract(src64, 31, 0);
        let sum = isa_x86::add(&mut bv, 32, a32, b32);
        let isa = isa_x86::gpr_write(&mut bv, 32, dst64, sum.result);

        prove_identical(&mut bv, sym, isa).expect("refinement certified");
    }

    /// Sensitivity: the harness must REJECT divergent behavior - a
    /// one-bit difference in the least significant position.
    #[test]
    fn divergence_is_detected() {
        let mut bv = Bvx::new();
        let x = bv.var("x", 32);
        let flipped = bv.constant(32, 1);
        let y = bv.xor(x, flipped);
        assert!(
            prove_identical(&mut bv, x, y).is_err(),
            "divergent expressions must not certify"
        );
        // And the identical case must certify, so the rejection is meaningful.
        let x2 = bv.var("x", 32);
        prove_identical(&mut bv, x2, x2).expect("identity certifies");
    }

    /// 64-bit addition refines directly.
    #[test]
    fn add64_result_matches_isa_semantics() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(
                &crate::arena::garena(),
                &Insn::Add64 { dst: 0, src: 1 },
                0,
                &[],
            )
            .expect("step");
        let post = state.regs[0].clone();
        let mut bv = Bvx::new();
        let sym = term_to_bv_global(&mut bv, post).expect("translatable");
        let dst64 = bv.var("entry_rax", 64);
        let src64 = bv.var("entry_rcx", 64);
        let sum = isa_x86::add(&mut bv, 64, dst64, src64);
        prove_identical(&mut bv, sym, sum.result).expect("refinement certified");
    }

    /// inc preserves CF and is addition-of-one for the result value.
    #[test]
    fn inc64_result_matches_isa_semantics() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(&crate::arena::garena(), &Insn::Inc64 { reg: 0 }, 0, &[])
            .expect("step");
        let post = state.regs[0].clone();
        let mut bv = Bvx::new();
        let sym = term_to_bv_global(&mut bv, post).expect("translatable");
        let r64 = bv.var("entry_rax", 64);
        let cf_in = bv.var("cf_in", 1);
        let out = isa_x86::inc(&mut bv, 64, r64, cf_in);
        prove_identical(&mut bv, sym, out.result).expect("refinement certified");
    }

    /// dec is subtraction-of-one for the result value.
    #[test]
    fn dec64_result_matches_isa_semantics() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(&crate::arena::garena(), &Insn::Dec64 { reg: 0 }, 0, &[])
            .expect("step");
        let post = state.regs[0].clone();
        let mut bv = Bvx::new();
        let sym = term_to_bv_global(&mut bv, post).expect("translatable");
        let r64 = bv.var("entry_rax", 64);
        let cf_in = bv.var("cf_in", 1);
        let out = isa_x86::dec(&mut bv, 64, r64, cf_in);
        prove_identical(&mut bv, sym, out.result).expect("refinement certified");
    }

    /// shr by a constrained immediate refines to the sail shift semantics.
    #[test]
    fn shr32_result_matches_isa_semantics() {
        for imm in [1u8, 7, 31] {
            let mut state = State::entry(&crate::arena::garena(), "mem0");
            state
                .step(
                    &crate::arena::garena(),
                    &Insn::Shr32 { reg: 0, imm },
                    0,
                    &[],
                )
                .expect("step");
            let post = state.regs[0].clone();
            let mut bv = Bvx::new();
            let sym = term_to_bv_global(&mut bv, post).expect("translatable");
            let r64 = bv.var("entry_rax", 64);
            let low = bv.extract(r64, 31, 0);
            let undef = bv.var("undef", 1);
            let out = isa_x86::shr_imm(&mut bv, 32, low, u32::from(imm), undef, undef);
            let isa = isa_x86::gpr_write(&mut bv, 32, r64, out.result);
            prove_identical(&mut bv, sym, isa).expect("refinement certified");
        }
    }

    /// mov byte [r64+disp], r8: the stored byte is exactly the low 8 bits
    /// of the source register.  Memory-state content (what the byte array
    /// becomes) is array-valued and outside the bitvector fragment; the
    /// refinement here is the value semantics of the write itself.
    #[test]
    fn store8_value_matches_isa_semantics() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(
                &crate::arena::garena(),
                &Insn::Store8 {
                    base: 1,
                    disp: 0,
                    src8: 0,
                },
                0,
                &[],
            )
            .expect("step");
        let write = state.writes.last().expect("a write is recorded").clone();
        let mut bv = Bvx::new();
        let sym = term_to_bv_global(&mut bv, write.value).expect("translatable");
        let r64 = bv.var("entry_rax", 64);
        let isa_byte = bv.extract(r64, 7, 0);
        prove_identical(&mut bv, sym, isa_byte).expect("refinement certified");
    }

    /// mov r64, imm32 sign-extended: the constant formation itself.  Both
    /// sides are literals, so the certificate is small, but it pins the
    /// sign-extension semantics exactly - negative immediates must sign
    /// extend, not zero extend.
    #[test]
    fn mov64imm32_constant_matches_isa_semantics() {
        for imm in [0i32, 1, -1, -8, i32::MAX, i32::MIN] {
            let mut state = State::entry(&crate::arena::garena(), "mem0");
            state
                .step(
                    &crate::arena::garena(),
                    &Insn::Mov64Imm32 { reg: 0, imm },
                    0,
                    &[],
                )
                .expect("step");
            let post = state.regs[0].clone();
            let mut bv = Bvx::new();
            let sym = term_to_bv_global(&mut bv, post).expect("translatable");
            let imm32 = bv.constant(32, imm as u32 as u64);
            let isa = isa_x86::sext_imm(&mut bv, imm32, 64);
            prove_identical(&mut bv, sym, isa).expect("refinement certified");
        }
    }

    /// movzx r32, byte [r64]: the loaded byte zero-extends through the
    /// 32-bit register write.  Scope: the load-value semantics only - the
    /// address computation is validated through the access-obligation
    /// chain, and the bridge encodes the memory byte as an input.
    #[test]
    fn movzxload8_result_matches_isa_semantics() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(
                &crate::arena::garena(),
                &Insn::MovzxLoad8 {
                    dst32: 0,
                    base: 1,
                    disp: 0,
                },
                0,
                &[],
            )
            .expect("step");
        let post = state.regs[0].clone();
        let mut bv = Bvx::new();
        let sym = term_to_bv_global(&mut bv, post).expect("translatable");
        let byte = bv.var("byte_mem0", 8);
        let old = bv.var("entry_rax", 64);
        let isa = isa_x86::movzx(&mut bv, 32, old, byte);
        prove_identical(&mut bv, sym, isa).expect("refinement certified");
    }

    /// mov r64, r64 transfers exactly the source value.
    #[test]
    fn mov64_result_matches_isa_semantics() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(
                &crate::arena::garena(),
                &Insn::Mov64 { dst: 0, src: 1 },
                0,
                &[],
            )
            .expect("step");
        let post = state.regs[0].clone();
        let mut bv = Bvx::new();
        let sym = term_to_bv_global(&mut bv, post).expect("translatable");
        let src64 = bv.var("entry_rcx", 64);
        prove_identical(&mut bv, sym, src64).expect("refinement certified");
    }

    /// test r64, r64: symexec's zf source, read as "zero iff", must equal
    /// the sail-derived ZF of the bitwise AND.  This is the refinement of
    /// the branch-condition chain: jz/jnz decisions in the verifier depend
    /// on exactly this correspondence.
    #[test]
    fn test64_zf_matches_isa_semantics() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(
                &crate::arena::garena(),
                &Insn::Test64 { a: 0, b: 1 },
                0,
                &[],
            )
            .expect("step");
        let source = state.zf.clone().expect("zf tracked").bv;

        let mut bv = Bvx::new();
        let sym_value = term_to_bv_global(&mut bv, source).expect("translatable");
        let zero64 = bv.constant(64, 0);
        let sym_zf = bv.eq(sym_value, zero64);

        let a64 = bv.var("entry_rax", 64);
        let b64 = bv.var("entry_rcx", 64);
        let v = bv.and(a64, b64);
        let undef = bv.var("undef", 1);
        let flags = isa_x86::logic(&mut bv, 64, v, undef);

        prove_identical(&mut bv, sym_zf, flags.zf).expect("refinement certified");
    }

    /// xor r32, r32 - the zero idiom - must refine to the same composition.
    #[test]
    fn xor32_result_matches_isa_semantics() {
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state
            .step(
                &crate::arena::garena(),
                &Insn::Xor32 { dst: 0, src: 1 },
                0,
                &[],
            )
            .expect("step");
        let post = state.regs[0].clone();

        let mut bv = Bvx::new();
        let sym = term_to_bv_global(&mut bv, post).expect("post-state translatable");

        let dst64 = bv.var("entry_rax", 64);
        let src64 = bv.var("entry_rcx", 64);
        let a32 = bv.extract(dst64, 31, 0);
        let b32 = bv.extract(src64, 31, 0);
        let v = bv.xor(a32, b32);
        let zero = bv.constant(1, 0);
        let undef = bv.var("undef", 1);
        let _flags = isa_x86::logic(&mut bv, 32, v, undef);
        let _ = zero;
        let isa = isa_x86::gpr_write(&mut bv, 32, dst64, v);

        prove_identical(&mut bv, sym, isa).expect("refinement certified");
    }
}
