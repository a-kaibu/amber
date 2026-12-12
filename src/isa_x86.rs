//! x86-64 instruction semantics as bitvector expressions, transliterated
//! from the sail-x86 specification (MIT license, Copyright the sail-x86
//! authors; repository cloned at `target/sail-x86-spec` during development,
//! https://github.com/shina-lab/sail-x86).
//!
//! Every function cites the Sail source it transliterates.  The
//! transliteration is manual and deliberately literal: each construction
//! mirrors the Sail definition operation by operation so the correspondence
//! can be reviewed line by line.  Correspondence is validated three ways:
//!
//! 1. concrete evaluation of these expressions against real x86-64
//!    hardware execution on boundary and randomized inputs
//!    (`tests/isa_conformance.rs` driving `tests/conformance/probe.cc`),
//! 2. LRAT-certified proofs of semantic lemmas encoded over these
//!    expressions, independently checked by `lrat.rs`,
//! 3. reviewability of the literal one-to-one mapping below.
//!
//! Undefined flag bits (x86 leaves several flags unspecified after some
//! instructions) are modeled as fresh input variables: the correct
//! encoding of nondeterminism, since any verification that depends on an
//! undefined bit is forced to consider both values.

use crate::bv::{Bvx, Ref};

/// The six status flags this extraction covers, each a width-1 expression.
#[derive(Clone, Copy)]
pub struct Flags {
    pub cf: Ref,
    pub of: Ref,
    pub af: Ref,
    pub sf: Ref,
    pub zf: Ref,
    pub pf: Ref,
}

/// Result value plus flags of an arithmetic or logical operation.
pub struct AluOut {
    pub result: Ref,
    pub flags: Flags,
}

fn bit(bv: &mut Bvx, r: Ref, index: u32) -> Ref {
    bv.extract(r, index, index)
}

/// SF/ZF/PF from a result value.
///
/// Sail `update_SF_ZF_PF` (model/rflags.sail lines 103-107):
/// ```sail
/// SF = result['n - 1];
/// let zf_wide : bits('n + 1) = (0b0 @ result) - 1;
/// ZF = zf_wide['n];
/// PF = compute_PF(result[7..0])
/// ```
/// The ZF encoding there is exactly "result == 0": at width n+1 the
/// subtraction wraps to all-ones precisely when result is zero.  We use
/// the direct equality, which is the same bitvector function.
fn sf_zf_pf(bv: &mut Bvx, width: u32, result: Ref) -> (Ref, Ref, Ref) {
    let sf = bit(bv, result, width - 1);
    let zero = bv.constant(width, 0);
    let zf = bv.eq(result, zero);
    // compute_PF (model/rflags.sail lines 92-99): fold the low byte with
    // XOR; PF is the negation of the final reduction bit.
    let mut acc: Option<Ref> = None;
    for i in 0..8 {
        let b = bit(bv, result, i);
        acc = Some(match acc {
            None => b,
            Some(prev) => bv.xor(prev, b),
        });
    }
    let reduction = acc.expect("eight bits");
    let pf = bv.not(reduction);
    (sf, zf, pf)
}

/// ADD: `result = a + b` with full flag computation.
///
/// Sail `update_flags_add` (model/rflags.sail lines 128-140):
/// ```sail
/// let cf_wide : bits('n + 1) = (0b0 @ a) + (0b0 @ b);
/// CF = cf_wide['n];
/// OF = (~(a['n-1..'n-1] ^ b['n-1..'n-1]) & (result['n-1..'n-1] ^ a['n-1..'n-1]))[0];
/// let af_wide : bits(5) = (0b0 @ a[3..0]) + (0b0 @ b[3..0]);
/// AF = af_wide[4];
/// ```
pub fn add(bv: &mut Bvx, width: u32, a: Ref, b: Ref) -> AluOut {
    assert_eq!(bv.width(a), width);
    assert_eq!(bv.width(b), width);
    let result = bv.add(a, b);
    let flags = add_flags_preserving_cf(bv, width, result, a, b);
    // CF from the wide addition (the one piece the INC variant omits).
    let aw = bv.zext(a, 1);
    let bw = bv.zext(b, 1);
    let wide = bv.add(aw, bw);
    let cf = bit(bv, wide, width);
    AluOut {
        result,
        flags: Flags { cf, ..flags },
    }
}

/// The OF/AF/SF/ZF/PF computation shared by ADD and INC.
///
/// Sail `update_flags_add_no_cf` (model/rflags.sail lines 109-117): the
/// INC variant, identical except CF is preserved.  Returns flags with a
/// placeholder CF the caller overwrites or discards.
fn add_flags_preserving_cf(bv: &mut Bvx, width: u32, result: Ref, a: Ref, b: Ref) -> Flags {
    let top = width - 1;
    let asign = bit(bv, a, top);
    let bsign = bit(bv, b, top);
    let rsign = bit(bv, result, top);
    let sign_xor = bv.xor(asign, bsign);
    let not_same = bv.not(sign_xor);
    let r_xor_a = bv.xor(rsign, asign);
    let of = bv.and(not_same, r_xor_a);
    // AF: carry out of bit 3 in the low nibbles.
    let an = bv.extract(a, 3, 0);
    let bn = bv.extract(b, 3, 0);
    let an5 = bv.zext(an, 1);
    let bn5 = bv.zext(bn, 1);
    let af_wide = bv.add(an5, bn5);
    let af = bit(bv, af_wide, 4);
    let (sf, zf, pf) = sf_zf_pf(bv, width, result);
    // CF is not computed here; caller responsibility.
    Flags {
        cf: zf,
        of,
        af,
        sf,
        zf,
        pf,
    }
}

/// SUB/CMP: `result = a - b` with full flag computation.
///
/// Sail `update_flags_sub` (model/rflags.sail lines 142-154):
/// ```sail
/// let cf_wide : bits('n + 1) = (0b0 @ a) - (0b0 @ b);
/// CF = cf_wide['n];
/// OF = ((a['n-1..'n-1] ^ b['n-1..'n-1]) & (result['n-1..'n-1] ^ a['n-1..'n-1]))[0];
/// let af_wide : bits(5) = (0b0 @ a[3..0]) - (0b0 @ b[3..0]);
/// AF = af_wide[4];
/// ```
pub fn sub(bv: &mut Bvx, width: u32, a: Ref, b: Ref) -> AluOut {
    assert_eq!(bv.width(a), width);
    assert_eq!(bv.width(b), width);
    let result = bv.sub(a, b);
    let top = width - 1;
    let asign = bit(bv, a, top);
    let bsign = bit(bv, b, top);
    let rsign = bit(bv, result, top);
    let diff_signs = bv.xor(asign, bsign);
    let r_xor_a = bv.xor(rsign, asign);
    let of = bv.and(diff_signs, r_xor_a);
    let an = bv.extract(a, 3, 0);
    let bn = bv.extract(b, 3, 0);
    let an5 = bv.zext(an, 1);
    let bn5 = bv.zext(bn, 1);
    let af_wide = bv.sub(an5, bn5);
    let af = bit(bv, af_wide, 4);
    let (sf, zf, pf) = sf_zf_pf(bv, width, result);
    let aw = bv.zext(a, 1);
    let bw = bv.zext(b, 1);
    let wide = bv.sub(aw, bw);
    let cf = bit(bv, wide, width);
    AluOut {
        result,
        flags: Flags {
            cf,
            of,
            af,
            sf,
            zf,
            pf,
        },
    }
}

/// DEC: `result = a - 1` preserving CF.
///
/// Sail `update_flags_sub_no_cf` (model/rflags.sail lines 119-126): OF/AF
/// are the subtraction forms; CF is not written.
pub fn dec(bv: &mut Bvx, width: u32, a: Ref, old_cf: Ref) -> AluOut {
    let one = bv.constant(width, 1);
    let out = sub(bv, width, a, one);
    AluOut {
        result: out.result,
        flags: Flags {
            cf: old_cf,
            ..out.flags
        },
    }
}

/// INC: `result = a + 1` preserving CF.
///
/// Sail `update_flags_add_no_cf` (model/rflags.sail lines 109-117).
pub fn inc(bv: &mut Bvx, width: u32, a: Ref, old_cf: Ref) -> AluOut {
    let one = bv.constant(width, 1);
    let out = add(bv, width, a, one);
    AluOut {
        result: out.result,
        flags: Flags {
            cf: old_cf,
            ..out.flags
        },
    }
}

/// Logical operations (AND/OR/XOR and the non-writing TEST): CF and OF are
/// cleared, AF is undefined, SF/ZF/PF come from the result.
///
/// Sail `update_flags_logic` (model/rflags.sail lines 216-223):
/// ```sail
/// CF = 0b0;
/// OF = 0b0;
/// AF = undefined;
/// update_SF_ZF_PF(result)
/// ```
///
/// `af_undef` must be a fresh width-1 input variable, unique per dynamic
/// execution instance: it encodes the x86 undefinedness of AF.
pub fn logic(bv: &mut Bvx, width: u32, result: Ref, af_undef: Ref) -> Flags {
    let zero = bv.constant(1, 0);
    let (sf, zf, pf) = sf_zf_pf(bv, width, result);
    Flags {
        cf: zero,
        of: zero,
        af: af_undef,
        sf,
        zf,
        pf,
    }
}

/// SHR by a nonzero immediate count strictly below the operand width - the
/// constrained form Amber's vocabulary uses, under which the general
/// semantics becomes deterministic in CF and OF is undefined for counts
/// above one.
///
/// Sail `exec_shr` (model/insn_groups.sail lines 315-362).  In the general
/// form the count is taken modulo the operand size, count zero restores
/// the old flags, CF is undefined when count reaches the operand size, and
/// OF is undefined except at count one.  With `1 <= count < width` fixed
/// statically, all blending disappears:
///
/// - `result = a >> count`
/// - `CF = a[count - 1]` ("last bit shifted out": `a_ext[cf_count - 1]`
///   with `cf_count = count` since count is nonzero)
/// - OF is `a[width-1]` exactly when count is one, undefined otherwise
/// - SF/ZF/PF from the result; AF undefined
///
/// `of_undef` and `af_undef` are fresh width-1 inputs encoding
/// undefinedness (OF is only consulted through them when count != 1).
pub fn shr_imm(
    bv: &mut Bvx,
    width: u32,
    a: Ref,
    count: u32,
    of_undef: Ref,
    af_undef: Ref,
) -> AluOut {
    assert!(count >= 1 && count < width, "constrained SHR immediate");
    assert_eq!(bv.width(a), width);
    let amount = bv.constant(width, count as u64);
    let result = bv.lshr(a, amount);
    let cf = bit(bv, a, count - 1);
    let of = if count == 1 {
        // OF = MSB of the original value at count one.
        bit(bv, a, width - 1)
    } else {
        of_undef
    };
    let (sf, zf, pf) = sf_zf_pf(bv, width, result);
    AluOut {
        result,
        flags: Flags {
            cf,
            of,
            af: af_undef,
            sf,
            zf,
            pf,
        },
    }
}

/// Condition-code evaluation over the six flags.
///
/// Sail `eval_cc` (model/rflags.sail lines 177-204).  The conditions are
/// the low four bits of Jcc/CMOVcc/SETcc opcodes; this function implements
/// the sixteen cases directly as boolean combinations:
///
/// ```text
/// 0 O=OF  1 NO=~OF  2 B=CF  3 AE=~CF  4 E=ZF  5 NE=~ZF  6 BE=CF|ZF  7 A=~CF&~ZF
/// 8 S=SF  9 NS=~SF  A P=PF  B NP=~PF  C L=SF^OF  D GE=~(SF^OF)  E LE=ZF|(SF^OF)  F G=~ZF&~(SF^OF)
/// ```
pub fn eval_cc(bv: &mut Bvx, cc: u32, flags: &Flags) -> Ref {
    assert!(cc < 16);
    let sf_xor_of = bv.xor(flags.sf, flags.of);
    let not_sf_xor_of = bv.not(sf_xor_of);
    match cc {
        0x0 => flags.of,
        0x1 => bv.not(flags.of),
        0x2 => flags.cf,
        0x3 => bv.not(flags.cf),
        0x4 => flags.zf,
        0x5 => bv.not(flags.zf),
        0x6 => bv.or(flags.cf, flags.zf),
        0x7 => {
            let nc = bv.not(flags.cf);
            let nz = bv.not(flags.zf);
            bv.and(nc, nz)
        }
        0x8 => flags.sf,
        0x9 => bv.not(flags.sf),
        0xA => flags.pf,
        0xB => bv.not(flags.pf),
        0xC => sf_xor_of,
        0xD => not_sf_xor_of,
        0xE => bv.or(flags.zf, sf_xor_of),
        _ => {
            let nz = bv.not(flags.zf);
            bv.and(nz, not_sf_xor_of)
        }
    }
}

// ---------------------------------------------------------------------------
// Memory access and partial-width register writes.
// ---------------------------------------------------------------------------

/// How writing `os` bits affects a 64-bit GPR holding `old`.
///
/// Sail `write_gpr` (model/regs.sail lines 45-50):
/// ```sail
/// 8  => GPR[idx] = GPR[idx][63..8] @ v,
/// 16 => GPR[idx] = GPR[idx][63..16] @ v,
/// 32 => GPR[idx] = if cur_mode == LongMode then zero_extend(v) else ...,
/// 64 => GPR[idx] = v
/// ```
/// Long mode is the only mode in scope.  Byte writes preserve the upper 56
/// bits and 16-bit writes the upper 48, while 32-bit writes zero the upper
/// half - the asymmetry at the heart of x86-64 partial register behavior.
///
/// High-byte registers (AH/CH/DH/BH, indices 4-7 without REX) are out of
/// scope: Amber's vocabulary does not use them.
pub fn gpr_write(bv: &mut Bvx, os: u32, old: Ref, v: Ref) -> Ref {
    assert_eq!(bv.width(old), 64);
    assert_eq!(bv.width(v), os);
    match os {
        8 => {
            let upper = bv.extract(old, 63, 8);
            bv.concat(upper, v)
        }
        16 => {
            let upper = bv.extract(old, 63, 16);
            bv.concat(upper, v)
        }
        32 => bv.zext(v, 32),
        64 => v,
        _ => panic!("operand size {os} not in {{8, 16, 32, 64}}"),
    }
}

/// Assemble a little-endian memory load: `bytes[0]` is the lowest address
/// and forms the least significant byte.
///
/// x86 memory is byte-addressed little-endian; a load of `os` bits
/// concatenates the bytes with the highest-addressed byte most
/// significant.  This is the semantic content of every `mov` load form
/// once the address is computed.
pub fn load_le(bv: &mut Bvx, bytes: &[Ref]) -> Ref {
    assert!(!bytes.is_empty() && bytes.len() <= 8);
    let mut acc = bytes[0];
    for &b in &bytes[1..] {
        acc = bv.concat(b, acc);
    }
    acc
}

/// Decompose a value into little-endian store bytes: result[0] is the
/// lowest-addressed byte.
pub fn store_le(bv: &mut Bvx, os: u32, v: Ref) -> Vec<Ref> {
    assert_eq!(bv.width(v), os);
    let n = os / 8;
    (0..n).map(|i| bv.extract(v, i * 8 + 7, i * 8)).collect()
}

/// movzx semantics: load byte(s) zero-extended through the register write.
/// The interesting content is that the extension is zero, never sign -
/// validated against hardware with the sign bit set.
pub fn movzx(bv: &mut Bvx, os: u32, old: Ref, byte: Ref) -> Ref {
    assert_eq!(bv.width(byte), 8);
    assert!(os == 32 || os == 64);
    let extended = bv.zext(byte, os - 8);
    gpr_write(bv, os, old, extended)
}

/// CMOVcc: `dst = cond ? src : dst`, composing the condition evaluation
/// with a mux.  Flags are never written by cmov.
///
/// The semantic content beyond eval_cc is exactly the mux: sail executes
/// the move conditionally on the evaluated condition bit.  In long mode
/// 32-bit cmov writes zero the upper half through the register write like
/// every 32-bit destination.
pub fn cmov(bv: &mut Bvx, width: u32, cc: u32, flags: &Flags, dst: Ref, src: Ref) -> Ref {
    assert_eq!(bv.width(dst), width);
    assert_eq!(bv.width(src), width);
    let cond = eval_cc(bv, cc, flags);
    bv.ite(cond, src, dst)
}

/// Sign-extended immediate operands: the x86 forms with an 8/32-bit
/// immediate in a 64-bit instruction sign-extend the immediate to the
/// operand width before the operation.
pub fn sext_imm(bv: &mut Bvx, imm: Ref, target_width: u32) -> Ref {
    let from = bv.width(imm);
    assert!(from < target_width);
    bv.sext(imm, target_width - from)
}

/// Push in long mode: the stack pointer is decremented by 8 first, then
/// the value is stored at the new stack pointer.
///
/// Returns (new_rsp, store_address): the store address equals the new
/// stack pointer - the ordering is the entire semantic content beyond the
/// arithmetic, since the memory access itself is the little-endian store
/// already extracted.
pub fn push64(bv: &mut Bvx, rsp: Ref) -> (Ref, Ref) {
    assert_eq!(bv.width(rsp), 64);
    let eight = bv.constant(64, 8);
    let new_rsp = bv.sub(rsp, eight);
    (new_rsp, new_rsp)
}

/// Pop in long mode: the value is loaded from the current stack pointer,
/// then the stack pointer is incremented by 8.
///
/// Returns (load_address, new_rsp): the load address is the OLD stack
/// pointer - the mirror-image ordering of push.
pub fn pop64(bv: &mut Bvx, rsp: Ref) -> (Ref, Ref) {
    assert_eq!(bv.width(rsp), 64);
    let eight = bv.constant(64, 8);
    let new_rsp = bv.add(rsp, eight);
    (rsp, new_rsp)
}

/// Rip-relative target arithmetic: branch displacements and rip-relative
/// memory operands compute `next_rip + sext32(disp)`.
///
/// The sign extension is the semantic content: a negative displacement is
/// a backward branch or a lower memory address, and the arithmetic wraps
/// mod 2^64 like every machine addition.
pub fn rip_relative(bv: &mut Bvx, next_rip: Ref, disp32: Ref) -> Ref {
    assert_eq!(bv.width(next_rip), 64);
    assert_eq!(bv.width(disp32), 32);
    let extended = sext_imm(bv, disp32, 64);
    bv.add(next_rip, extended)
}

#[cfg(test)]
mod mem_tests {
    use super::*;
    use crate::bv::Bvx;
    use crate::csat::{Solver, Verdict};
    use crate::lrat::{Certificate, check_unsat};

    #[test]
    fn store_then_load_is_identity_at_width32() {
        // Little-endian store byte decomposition reassembled by the load
        // is the identity - certified end to end with an independently
        // checked proof.
        let mut bv = Bvx::new();
        let x = bv.var("x", 32);
        let bytes = store_le(&mut bv, 32, x);
        let reloaded = load_le(&mut bv, &bytes);
        let diff = bv.xor(x, reloaded);
        let mut acc: Option<Ref> = None;
        for i in 0..32 {
            let bit = bv.extract(diff, i, i);
            acc = Some(match acc {
                None => bit,
                Some(prev) => bv.or(prev, bit),
            });
        }
        let mut blaster = crate::bv::Blaster::new();
        let bits = blaster.encode(&bv, acc.expect("width"));
        blaster.force(bits[0]);
        let vars = blaster.cnf.vars;
        let cnf = blaster.cnf.clauses.clone();
        let mut solver = Solver::new(vars, &cnf).expect("valid");
        assert_eq!(solver.solve(), Verdict::Unsat);
        let proof: Vec<Vec<i32>> = solver.proof().iter().map(|(c, _)| c.clone()).collect();
        let cert = Certificate {
            vars,
            input: cnf,
            proof,
        };
        check_unsat(&cert).expect("independent check");
    }

    #[test]
    fn rip_relative_backward_is_subtraction_certified() {
        // A displacement of -8 moves the target eight bytes back:
        // rip_relative(r, sext(-8)) == r - 8 at full width, certified.
        let mut bv = Bvx::new();
        let r = bv.var("r", 64);
        let disp = bv.constant(32, (-8i32) as u32 as u64);
        let target = rip_relative(&mut bv, r, disp);
        let eight = bv.constant(64, 8);
        let expected = bv.sub(r, eight);
        let diff = bv.xor(target, expected);
        let mut acc: Option<Ref> = None;
        for i in 0..64 {
            let bit = bv.extract(diff, i, i);
            acc = Some(match acc {
                None => bit,
                Some(prev) => bv.or(prev, bit),
            });
        }
        let mut blaster = crate::bv::Blaster::new();
        let bits = blaster.encode(&bv, acc.expect("width"));
        blaster.force(bits[0]);
        let vars = blaster.cnf.vars;
        let cnf = blaster.cnf.clauses.clone();
        let mut solver = Solver::new(vars, &cnf).expect("valid");
        assert_eq!(solver.solve(), Verdict::Unsat);
        let proof: Vec<Vec<i32>> = solver.proof().iter().map(|(c, _)| c.clone()).collect();
        let cert = Certificate {
            vars,
            input: cnf,
            proof,
        };
        check_unsat(&cert).expect("independent check");
    }

    #[test]
    fn push_pop_rsp_roundtrip_certified() {
        // push then pop restores the stack pointer exactly, at full width.
        let mut bv = Bvx::new();
        let rsp = bv.var("rsp", 64);
        let (pushed, _store) = push64(&mut bv, rsp);
        let (_load, restored) = pop64(&mut bv, pushed);
        let diff = bv.xor(restored, rsp);
        let mut acc: Option<Ref> = None;
        for i in 0..64 {
            let bit = bv.extract(diff, i, i);
            acc = Some(match acc {
                None => bit,
                Some(prev) => bv.or(prev, bit),
            });
        }
        let mut blaster = crate::bv::Blaster::new();
        let bits = blaster.encode(&bv, acc.expect("width"));
        blaster.force(bits[0]);
        let vars = blaster.cnf.vars;
        let cnf = blaster.cnf.clauses.clone();
        let mut solver = Solver::new(vars, &cnf).expect("valid");
        assert_eq!(solver.solve(), Verdict::Unsat);
        let proof: Vec<Vec<i32>> = solver.proof().iter().map(|(c, _)| c.clone()).collect();
        let cert = Certificate {
            vars,
            input: cnf,
            proof,
        };
        check_unsat(&cert).expect("independent check");
    }

    #[test]
    fn byte_write_preserves_upper_bits_certified() {
        // An 8-bit write changes exactly the low byte: the upper 56 bits
        // of the merge equal those of the old value, certified.
        let mut bv = Bvx::new();
        let old = bv.var("old", 64);
        let byte = bv.var("byte", 8);
        let merged = gpr_write(&mut bv, 8, old, byte);
        let upper_merged = bv.extract(merged, 63, 8);
        let upper_old = bv.extract(old, 63, 8);
        let diff = bv.xor(upper_merged, upper_old);
        let mut acc: Option<Ref> = None;
        for i in 0..56 {
            let bit = bv.extract(diff, i, i);
            acc = Some(match acc {
                None => bit,
                Some(prev) => bv.or(prev, bit),
            });
        }
        let mut blaster = crate::bv::Blaster::new();
        let bits = blaster.encode(&bv, acc.expect("width"));
        blaster.force(bits[0]);
        let vars = blaster.cnf.vars;
        let cnf = blaster.cnf.clauses.clone();
        let mut solver = Solver::new(vars, &cnf).expect("valid");
        assert_eq!(solver.solve(), Verdict::Unsat);
        let proof: Vec<Vec<i32>> = solver.proof().iter().map(|(c, _)| c.clone()).collect();
        let cert = Certificate {
            vars,
            input: cnf,
            proof,
        };
        check_unsat(&cert).expect("independent check");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bv::{Blaster, Bvx, Ref};
    use crate::csat::{Solver, Verdict};
    use crate::lrat::{Certificate, check_model, check_unsat};

    /// Encode `e1 != e2` as a constrained CNF: the certificate pipeline.
    /// Returns (vars, clauses).
    fn disequality_cnf(bv: &mut Bvx, e1: Ref, e2: Ref) -> (u32, Vec<Vec<i32>>) {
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
        let nonzero = acc.expect("nonzero width");
        let mut blaster = Blaster::new();
        let bits = blaster.encode(bv, nonzero);
        blaster.force(bits[0]);
        (blaster.cnf.vars, blaster.cnf.clauses.clone())
    }

    fn prove_unsat(vars: u32, cnf: Vec<Vec<i32>>, what: &str) {
        let mut solver = Solver::new(vars, &cnf).expect("valid cnf");
        assert_eq!(solver.solve(), Verdict::Unsat, "{what}: expected a theorem");
        let proof: Vec<Vec<i32>> = solver.proof().iter().map(|(c, _)| c.clone()).collect();
        let cert = Certificate {
            vars,
            input: cnf,
            proof,
        };
        check_unsat(&cert)
            .unwrap_or_else(|e| panic!("{what}: independent checker rejects proof: {e}"));
    }

    /// One-bit assertion: encode the bit expression and constrain it true.
    fn bit_cnf(bv: &mut Bvx, bit: Ref) -> (u32, Vec<Vec<i32>>) {
        assert_eq!(bv.width(bit), 1);
        let mut blaster = Blaster::new();
        let bits = blaster.encode(bv, bit);
        blaster.force(bits[0]);
        (blaster.cnf.vars, blaster.cnf.clauses.clone())
    }

    #[test]
    fn xor_self_is_zero_with_zf_at_width32() {
        // The xor-zeroing idiom: x ^ x == 0 and ZF is set, CF/OF clear,
        // at full machine width.  This is the certificate experiment the
        // kohaku design asks for: semantics encoded over the Sail-derived
        // expressions, proved once by the solver, validated by the small
        // independent checker.
        let mut bv = Bvx::new();
        let x = bv.var("x", 32);
        let undef = bv.var("undef", 1);
        let v = bv.xor(x, x);
        let flags = logic(&mut bv, 32, v, undef);
        let zero = bv.constant(32, 0);
        let (vars, cnf) = disequality_cnf(&mut bv, v, zero);
        prove_unsat(vars, cnf, "x^x == 0");
        // ZF of the result is invariably set: the disequality of zf-bit
        // from one is unsatisfiable.
        let one = bv.constant(1, 1);
        let (vars, cnf) = disequality_cnf(&mut bv, flags.zf, one);
        prove_unsat(vars, cnf, "zf(x^x) == 1");
        // CF and OF are invariably clear after logic operations.
        let zero_bit = bv.constant(1, 0);
        let (vars, cnf) = disequality_cnf(&mut bv, flags.cf, zero_bit);
        prove_unsat(vars, cnf, "cf(x^x) == 0");
        let (vars, cnf) = disequality_cnf(&mut bv, flags.of, zero_bit);
        prove_unsat(vars, cnf, "of(x^x) == 0");
    }

    #[test]
    fn sub_self_is_zero_without_borrow_at_width64() {
        // x - x == 0, ZF set, CF (borrow) clear at full width.
        let mut bv = Bvx::new();
        let x = bv.var("x", 64);
        let r = sub(&mut bv, 64, x, x);
        let zero = bv.constant(64, 0);
        let (vars, cnf) = disequality_cnf(&mut bv, r.result, zero);
        prove_unsat(vars, cnf, "x-x == 0");
        let one = bv.constant(1, 1);
        let (vars, cnf) = disequality_cnf(&mut bv, r.flags.zf, one);
        prove_unsat(vars, cnf, "zf(x-x) == 1");
        let zero_bit = bv.constant(1, 0);
        let (vars, cnf) = disequality_cnf(&mut bv, r.flags.cf, zero_bit);
        prove_unsat(vars, cnf, "cf(x-x) == 0");
    }

    #[test]
    fn addition_commutes_with_identical_flags_at_width32() {
        // Machine addition is commutative including every flag bit.
        let mut bv = Bvx::new();
        let a = bv.var("a", 32);
        let b = bv.var("b", 32);
        let ab = add(&mut bv, 32, a, b);
        let ba = add(&mut bv, 32, b, a);
        let (vars, cnf) = disequality_cnf(&mut bv, ab.result, ba.result);
        prove_unsat(vars, cnf, "a+b == b+a");
        for (name, fa, fb) in [
            ("cf", ab.flags.cf, ba.flags.cf),
            ("of", ab.flags.of, ba.flags.of),
            ("af", ab.flags.af, ba.flags.af),
            ("sf", ab.flags.sf, ba.flags.sf),
            ("zf", ab.flags.zf, ba.flags.zf),
            ("pf", ab.flags.pf, ba.flags.pf),
        ] {
            let (vars, cnf) = disequality_cnf(&mut bv, fa, fb);
            prove_unsat(vars, cnf, &format!("{name}(a+b) == {name}(b+a)"));
        }
    }

    #[test]
    fn unsigned_below_iff_cf_at_width32() {
        // The cmp/cmovae idiom Amber's verification relies on: after
        // cmp a, b (subtraction without writeback), CF is set exactly
        // when a < b unsigned.  Prove the correspondence both directions
        // as one bitvector equality at full width.
        let mut bv = Bvx::new();
        let a = bv.var("a", 32);
        let b = bv.var("b", 32);
        let r = sub(&mut bv, 32, a, b);
        let ult = bv.ult(a, b);
        let (vars, cnf) = disequality_cnf(&mut bv, r.flags.cf, ult);
        prove_unsat(vars, cnf, "cf(a-b) == ult(a, b)");
    }

    #[test]
    fn dec_preserves_cf_and_sets_zf_at_one() {
        // dec preserves CF by construction; validate the interesting part:
        // zf(dec(x)) holds exactly when x == 1, independently of CF.
        let mut bv = Bvx::new();
        let x = bv.var("x", 32);
        let cf_in = bv.var("cf_in", 1);
        let r = dec(&mut bv, 32, x, cf_in);
        let one = bv.constant(32, 1);
        let x_is_one = bv.eq(x, one);
        let (vars, cnf) = disequality_cnf(&mut bv, r.flags.zf, x_is_one);
        prove_unsat(vars, cnf, "zf(dec x) == (x == 1)");
        // CF out must literally be CF in.
        let (vars, cnf) = disequality_cnf(&mut bv, r.flags.cf, cf_in);
        prove_unsat(vars, cnf, "cf(dec x) == cf_in");
    }

    #[test]
    fn non_theorem_about_shr_is_refuted_with_model() {
        // shr x, 1 == x / 2 in the unsigned sense fails when the low bit
        // survives nowhere - actually the result is exact; pick a real
        // non-theorem: shr x,1 == shr x,2 must be SAT (disequality).
        let mut bv = Bvx::new();
        let x = bv.var("x", 32);
        let undef = bv.var("undef", 1);
        let r1 = shr_imm(&mut bv, 32, x, 1, undef, undef);
        let r2 = shr_imm(&mut bv, 32, x, 2, undef, undef);
        let (vars, cnf) = disequality_cnf(&mut bv, r1.result, r2.result);
        let mut solver = Solver::new(vars, &cnf).expect("valid cnf");
        assert_eq!(solver.solve(), Verdict::Sat);
        check_model(vars, &cnf, &solver.model()).expect("model validates");
    }
}
