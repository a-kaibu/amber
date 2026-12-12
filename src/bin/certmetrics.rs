//! Certificate pipeline metrics: measures proof generation time and
//! independent checking time SEPARATELY, as the kohaku design requires.
//!
//! The design rationale: proof search may be slow, but if a generated
//! certificate checks fast, development-time generation and CI-time
//! validation can be split.  This binary produces the measurement as a
//! canonical text report CI can archive and trend.
//!
//! Output columns: lemma, width, variables, clauses, proof steps,
//! generation milliseconds (encode + solve), checking milliseconds
//! (independent validation of the reloaded certificate).

use amber_machine_poc::bits::Bv;
use amber_machine_poc::bitsbridge::BitsBridge;
use amber_machine_poc::bv::Bvx as BvxArena;
use amber_machine_poc::bv::{Blaster, Bvx, Ref};
use amber_machine_poc::csat::{Solver, Verdict};
use amber_machine_poc::isa_x86;
use amber_machine_poc::lrat::{Certificate, check_unsat, trim_certificate};
use amber_machine_poc::machine::Region;
use std::time::Instant;

struct Measurement {
    name: String,
    width: u32,
    vars: u32,
    clauses: usize,
    steps: usize,
    gen_ms: u128,
    check_ms: u128,
    cert_bytes: usize,
    trim_steps: usize,
    trim_check_ms: u128,
    trim_cert_bytes: usize,
}

/// Measure one disequality-unsatisfiable lemma end to end.
fn measure(
    name: &str,
    width: u32,
    build: impl FnOnce(&mut Bvx) -> (Ref, Ref),
) -> Result<Measurement, String> {
    let mut bv = Bvx::new();
    let (a, b) = build(&mut bv);
    assert_eq!(bv.width(a), bv.width(b));
    let gen_start = Instant::now();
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
    let nonzero = acc.expect("width");
    let mut blaster = Blaster::new();
    let bits = blaster.encode(&bv, nonzero);
    blaster.force(bits[0]);
    let vars = blaster.cnf.vars;
    let cnf = blaster.cnf.clauses.clone();
    let mut solver = Solver::new(vars, &cnf)?;
    if solver.solve() != Verdict::Unsat {
        return Err(format!("{name}: not a theorem"));
    }
    let proof: Vec<Vec<i32>> = solver.proof().iter().map(|(c, _)| c.clone()).collect();
    let gen_ms = gen_start.elapsed().as_millis();
    let cert = Certificate {
        vars,
        input: cnf.clone(),
        proof,
    };
    let serialized = cert.serialize();
    let cert_bytes = serialized.len();
    // The checking side: reparse and validate with no solver present.
    let check_start = Instant::now();
    let reloaded = Certificate::parse(&serialized).map_err(|e| format!("parse: {e}"))?;
    check_unsat(&reloaded).map_err(|e| format!("check: {e}"))?;
    let check_ms = check_start.elapsed().as_millis();
    // Generation-side trimming: backward-cone reduction, then the trimmed
    // certificate is validated through the same independent checker.
    let trimmed = trim_certificate(&reloaded).map_err(|e| format!("trim: {e}"))?;
    let trim_serialized = trimmed.serialize();
    let trim_cert_bytes = trim_serialized.len();
    let trim_check_start = Instant::now();
    let trim_reloaded =
        Certificate::parse(&trim_serialized).map_err(|e| format!("trim parse: {e}"))?;
    check_unsat(&trim_reloaded).map_err(|e| format!("trim check: {e}"))?;
    let trim_check_ms = trim_check_start.elapsed().as_millis();
    Ok(Measurement {
        name: name.to_string(),
        width,
        vars,
        clauses: cnf.len(),
        steps: reloaded_steps(&reloaded),
        gen_ms,
        check_ms,
        cert_bytes,
        trim_steps: trim_reloaded.proof.len(),
        trim_check_ms,
        trim_cert_bytes,
    })
}

fn reloaded_steps(cert: &Certificate) -> usize {
    cert.proof.len()
}

fn main() {
    let mut measurements = Vec::new();
    let mut failures = Vec::new();

    // xor-self zeroing at both machine widths.
    for width in [32u32, 64] {
        let m = measure(&format!("xor-self-zero-{width}"), width, |bv| {
            let x = bv.var("x", width);
            let v = bv.xor(x, x);
            let zero = bv.constant(width, 0);
            (v, zero)
        });
        match m {
            Ok(m) => measurements.push(m),
            Err(e) => failures.push(e),
        }
    }

    // addition commutativity including carry-sensitive encoding.
    for width in [32u32, 64] {
        let m = measure(&format!("add-commutative-{width}"), width, |bv| {
            let a = bv.var("a", width);
            let b = bv.var("b", width);
            let ab = bv.add(a, b);
            let ba = bv.add(b, a);
            (ab, ba)
        });
        match m {
            Ok(m) => measurements.push(m),
            Err(e) => failures.push(e),
        }
    }

    // the cf/ult correspondence behind the cmp-carry idioms.
    for width in [32u32, 64] {
        let m = measure(&format!("cf-eq-ult-{width}"), width, |bv| {
            let a = bv.var("a", width);
            let b = bv.var("b", width);
            let r = isa_x86::sub(bv, width, a, b);
            let ult = bv.ult(a, b);
            (r.flags.cf, ult)
        });
        match m {
            Ok(m) => measurements.push(m),
            Err(e) => failures.push(e),
        }
    }

    // Machine-construction certificates: the bitsbridge-verified chains,
    // measured the same way.  These double as the certified-construction
    // coverage registry the design's metrics require - each row is a
    // machine.rs construction whose sail correspondence is certified.
    for (name, width, build) in [
        (
            "machine-cmovae-carry",
            32u32,
            Box::new(|bv: &mut BvxArena| {
                let machine_side = {
                    let mut bridge = BitsBridge::new(bv);
                    let left = Bv::atom8(Region::Input, 0).zext32().expect("zext");
                    let right = Bv::atom8(Region::Input, 1).zext32().expect("zext");
                    let m = Bv::ule32(&right, &left).expect("ule32");
                    bridge.translate(&m).expect("translate")
                };
                let l8 = bv.var("atom_input_0", 8);
                let r8 = bv.var("atom_input_1", 8);
                let l = bv.zext(l8, 24);
                let r = bv.zext(r8, 24);
                let sub = isa_x86::sub(bv, 32, l, r);
                let no_cf = bv.not(sub.flags.cf);
                let sail_side = bv.zext(no_cf, 31);
                (machine_side, sail_side)
            })
                as Box<
                    dyn FnOnce(
                        &mut BvxArena,
                    )
                        -> (amber_machine_poc::bv::Ref, amber_machine_poc::bv::Ref),
                >,
        ),
        (
            "machine-absdiff-paeth",
            32u32,
            Box::new(|bv: &mut BvxArena| {
                let machine_side = {
                    let mut bridge = BitsBridge::new(bv);
                    let l = Bv::atom8(Region::Input, 0).zext32().expect("zext");
                    let r = Bv::atom8(Region::Input, 1).zext32().expect("zext");
                    let m = Bv::absdiff32(&l, &r).expect("absdiff");
                    bridge.translate(&m).expect("translate")
                };
                let l8 = bv.var("atom_input_0", 8);
                let r8 = bv.var("atom_input_1", 8);
                let l = bv.zext(l8, 24);
                let r = bv.zext(r8, 24);
                let lt = bv.ult(r, l);
                let eq = bv.eq(r, l);
                let le = bv.or(lt, eq);
                let fwd = bv.sub(l, r);
                let bwd = bv.sub(r, l);
                let reference = bv.ite(le, fwd, bwd);
                (machine_side, reference)
            })
                as Box<
                    dyn FnOnce(
                        &mut BvxArena,
                    )
                        -> (amber_machine_poc::bv::Ref, amber_machine_poc::bv::Ref),
                >,
        ),
    ] {
        let m = measure(name, width, build);
        match m {
            Ok(m) => measurements.push(m),
            Err(e) => failures.push(e),
        }
    }

    // The compositional-certificate families: the ring rearrangement behind
    // the Paeth algebraic simplifications, and the zlib Adler accumulator
    // boundedness the checksum exactness stands on.  These are the proof
    // shapes the compositional methodology actually spends time in, so
    // their trend is the solver/scaling health metric.
    for (name, width, build) in [
        (
            "paeth-ring-rearrange",
            32u32,
            Box::new(|bv: &mut BvxArena| {
                let a = bv.var("ra", 32);
                let b = bv.var("rb", 32);
                let c = bv.var("rc", 32);
                let ab = bv.add(a, b);
                let p = bv.sub(ab, c);
                let lhs = bv.sub(p, a);
                let bc = bv.sub(b, c);
                (lhs, bc)
            })
                as Box<
                    dyn FnOnce(
                        &mut BvxArena,
                    )
                        -> (amber_machine_poc::bv::Ref, amber_machine_poc::bv::Ref),
                >,
        ),
        (
            "zlib-adler-abound",
            1u32,
            Box::new(|bv: &mut BvxArena| {
                let mut a = bv.constant(32, 1);
                let mut b = bv.constant(32, 0);
                for index in 0..16usize {
                    let atom = bv.var(&format!("zbyte_{index}"), 8);
                    let byte = bv.zext(atom, 24);
                    a = bv.add(a, byte);
                    b = bv.add(b, a);
                }
                let bound = bv.constant(32, 4096);
                let within = bv.ult(a, bound);
                let one = bv.constant(1, 1);
                (within, one)
            })
                as Box<
                    dyn FnOnce(
                        &mut BvxArena,
                    )
                        -> (amber_machine_poc::bv::Ref, amber_machine_poc::bv::Ref),
                >,
        ),
    ] {
        let m = measure(name, width, build);
        match m {
            Ok(m) => measurements.push(m),
            Err(e) => failures.push(e),
        }
    }

    println!(
        "lemma width vars clauses proof_steps gen_ms check_ms cert_bytes trim_steps trim_check_ms trim_cert_bytes"
    );
    let mut total_gen = 0u128;
    let mut total_check = 0u128;
    for m in &measurements {
        println!(
            "{} {} {} {} {} {} {} {} {} {} {}",
            m.name,
            m.width,
            m.vars,
            m.clauses,
            m.steps,
            m.gen_ms,
            m.check_ms,
            m.cert_bytes,
            m.trim_steps,
            m.trim_check_ms,
            m.trim_cert_bytes
        );
        total_gen += m.gen_ms;
        total_check += m.check_ms;
    }
    println!("totals gen_ms={total_gen} check_ms={total_check}");
    if !failures.is_empty() {
        for f in &failures {
            eprintln!("FAILURE: {f}");
        }
        std::process::exit(1);
    }
}
