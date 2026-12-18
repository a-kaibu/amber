//! Development generator for the filter2 rows2 loop-evidence input.
//! The generated evidence is untrusted input to certgen: generation either
//! validates it through the real audit or fails.  This tool exists so the
//! large spec-derived validity and fold terms are reused exactly rather than
//! hand-paraphrased into JSON.

use amber_machine_poc::certcbor::{self, EvidenceInputDoc};
use amber_machine_poc::logic::Sort;
use amber_machine_poc::proof::{BvFact, LoopEvidence, MapFact, NatFact};

use amber_machine_poc::arena::TermId;

fn var(name: &'static str) -> TermId {
    amber_machine_poc::arena::gvar(name, Sort::Nat)
}
fn lit(value: u64) -> TermId {
    amber_machine_poc::arena::gnat_lit(value)
}
fn add(a: TermId, b: TermId) -> TermId {
    amber_machine_poc::arena::gnat_add(a, b)
}
fn sub(a: TermId, b: u64) -> TermId {
    amber_machine_poc::arena::gnat_sub(a, lit(b))
}
fn subterm(a: TermId, b: TermId) -> TermId {
    amber_machine_poc::arena::gnat_sub(a, b)
}
fn n() -> TermId {
    var("n")
}
fn src() -> TermId {
    var("src")
}
fn dst() -> TermId {
    var("dst")
}
fn srcplus(k: u64) -> TermId {
    if k == 0 { src() } else { add(src(), lit(k)) }
}
fn nf(reg: u8, value: TermId) -> NatFact {
    NatFact { reg, value }
}
fn bf(reg: u8, value: TermId) -> BvFact {
    BvFact { reg, value }
}

/// Rebuild a fold template with a different upper bound: the arena node
/// carries every field, and hash-consing shares the untouched parts.
fn fold_with_high(template: TermId, high: TermId) -> TermId {
    let amber_machine_poc::arena::Node::Fold {
        recurrence,
        memory,
        low,
        init,
        step_var,
        acc_var,
        step,
        ..
    } = amber_machine_poc::arena::gnode(template)
    else {
        panic!("expected a fold template");
    };
    amber_machine_poc::arena::gfold(
        &amber_machine_poc::arena::gsymbol_text(recurrence),
        &amber_machine_poc::arena::gsymbol_text(memory),
        low,
        high,
        init,
        &amber_machine_poc::arena::gsymbol_text(step_var),
        &amber_machine_poc::arena::gsymbol_text(acc_var),
        step,
    )
}

/// Positional content for one little-endian width-32 word written as four
/// bytes: position 0 is the low byte, position 3 the high byte.  The
/// nested unsigned thresholds are exact over the map domain 0..4 - the
/// out-of-domain tail is irrelevant because the fact quantifies only
/// below its length.
fn little_endian_complement_map4(position: &'static str, word: TermId) -> TermId {
    let p = amber_machine_poc::arena::gnat_to_bv(Sort::Bv32, var(position));
    // `word` is the pre-complement CRC accumulator.  The machine executes
    // `not` at width 32, then extracts bytes.  For the unshifted low byte
    // its own narrowing canonical form is the byte-width complement; for
    // shifted bytes it keeps the width-32 complement underneath the shift.
    // Both forms are the same mathematical byte, and using the machine's
    // exact canonical boundary keeps the extension chain inside the
    // solverless congruence fragment.
    let complemented32 = amber_machine_poc::arena::gbv_xor(
        word,
        amber_machine_poc::arena::gbv_lit(Sort::Bv32, 0xffff_ffff),
    );
    let byte = |shift: u32| {
        if shift == 0 {
            amber_machine_poc::arena::gbv_xor(
                amber_machine_poc::arena::gbv_lit(Sort::Bv8, 0xff),
                amber_machine_poc::arena::gtrunc(Sort::Bv8, word),
            )
        } else {
            amber_machine_poc::arena::gtrunc(
                Sort::Bv8,
                amber_machine_poc::arena::gbv_shr(complemented32, shift),
            )
        }
    };
    let at_most = |index: u64| {
        amber_machine_poc::arena::gbv_ule(p, amber_machine_poc::arena::gbv_lit(Sort::Bv32, index))
    };
    amber_machine_poc::arena::gbv_select(
        at_most(0),
        byte(0),
        amber_machine_poc::arena::gbv_select(
            at_most(1),
            byte(8),
            amber_machine_poc::arena::gbv_select(at_most(2), byte(16), byte(24)),
        ),
    )
}

fn evidence(
    iter: &'static str,
    count: TermId,
    nats: Vec<NatFact>,
    bvs: Vec<BvFact>,
) -> LoopEvidence {
    let it = var(iter);
    let measure = subterm(count.clone(), it.clone());
    LoopEvidence {
        head: usize::MAX,
        iter,
        bounds: vec![
            amber_machine_poc::arena_logic::ANatCmp::Le(lit(0), it),
            amber_machine_poc::arena_logic::ANatCmp::Lt(it, count),
        ],
        nats,
        bvs,
        memory: Vec::new(),
        maps: Vec::new(),
        measure,
        measure_lower: amber_machine_poc::arena_logic::ANatCmp::Le(lit(0), measure),
    }
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 {
        return Err("usage: evidencegen SOURCE OUTPUT_JSON".into());
    }
    let source = std::fs::read_to_string(&args[1]).map_err(|e| e.to_string())?;
    amber_machine_poc::source::parse(&source)?;
    let registered = amber_machine_poc::registry::entry("filter2_rows2_stream")
        .ok_or("filter2_rows2_stream entry missing")?;
    let spec = &registered.spec;

    let evenseed = amber_machine_poc::spec_audit::definition_term(
        &amber_machine_poc::arena::garena(),
        spec,
        "evenseed",
    )?;
    let w32 = amber_machine_poc::spec_audit::definition_term(
        &amber_machine_poc::arena::garena(),
        spec,
        "w32",
    )?;
    let w53 = amber_machine_poc::spec_audit::definition_term(
        &amber_machine_poc::arena::garena(),
        spec,
        "w53",
    )?;
    let icrc = amber_machine_poc::spec_audit::definition_term(
        &amber_machine_poc::arena::garena(),
        spec,
        "icrc_fin",
    )?;
    let dcrc = amber_machine_poc::spec_audit::definition_term(
        &amber_machine_poc::arena::garena(),
        spec,
        "dcrc_fin",
    )?;
    let afin = amber_machine_poc::spec_audit::definition_term(
        &amber_machine_poc::arena::garena(),
        spec,
        "a_fin",
    )?;
    let bfin = amber_machine_poc::spec_audit::definition_term(
        &amber_machine_poc::arena::garena(),
        spec,
        "b_fin",
    )?;

    let scanline = sub(n(), 56);
    let stream = sub(n(), 45);
    let dcrc_count = sub(n(), 41);

    let i = var("i");
    let crc1_low = srcplus(12);
    let crc1_count = lit(17);
    let crc1 = evidence(
        "i",
        crc1_count.clone(),
        vec![
            nf(2, subterm(crc1_count.clone(), i.clone())),
            nf(9, add(crc1_low.clone(), i.clone())),
            nf(6, src()),
            nf(7, dst()),
            nf(8, scanline.clone()),
        ],
        vec![bf(0, fold_with_high(icrc, i.clone())), bf(11, evenseed)],
    );

    let c = var("c");
    let crc2_low = srcplus(37);
    let mut crc2 = evidence(
        "c",
        dcrc_count.clone(),
        vec![
            nf(2, subterm(dcrc_count.clone(), c.clone())),
            nf(9, add(crc2_low.clone(), c.clone())),
            nf(6, srcplus(33)),
            nf(7, dst()),
            nf(8, stream),
        ],
        vec![bf(0, fold_with_high(dcrc, c.clone())), bf(11, w32)],
    );
    // The straight-line transition into this loop wrote the IHDR CRC
    // little-endian into output[0..4] before comparing it against the
    // input.  The destination invariant abstracts memory at the loop
    // head, so that frame must be explicit even though the checksum loop
    // itself writes nothing.
    crc2.maps.push(MapFact {
        dst: dst(),
        len: lit(4),
        var: "p",
        expr: little_endian_complement_map4("p", icrc),
    });

    let a = var("a");
    let adler_low = srcplus(48);
    let mut adler = evidence(
        "a",
        scanline.clone(),
        vec![
            nf(1, subterm(scanline.clone(), a.clone())),
            nf(9, add(adler_low.clone(), a.clone())),
            nf(6, srcplus(41)),
            nf(7, dst()),
            nf(8, scanline.clone()),
        ],
        vec![
            bf(2, fold_with_high(afin, a.clone())),
            bf(10, fold_with_high(bfin, a)),
            bf(11, w53),
        ],
    );
    // The second checksum transition overwrote the same four output
    // bytes with the data CRC.  That newer little-endian word is the
    // current frame at the Adler loop head; covering the identical range
    // also accounts for the older IHDR footprint it replaced.
    adler.maps.push(MapFact {
        dst: dst(),
        len: lit(4),
        var: "p",
        expr: little_endian_complement_map4("p", dcrc),
    });

    let input = EvidenceInputDoc {
        evidence: crc1,
        additional_evidence: vec![crc2, adler],
        bindings: None,
        regions: None,
        postcondition: None,
        output_base: None,
        memory_postcondition: None,
        callees: Vec::new(),
    };
    let bytes = certcbor::encode_evidence_input(&amber_machine_poc::arena::garena(), &input)?;
    std::fs::write(&args[2], bytes).map_err(|e| e.to_string())?;
    Ok(())
}

fn main() {
    let worker = std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            if let Err(error) = run() {
                eprintln!("{error}");
                std::process::exit(1);
            }
        })
        .expect("evidencegen worker");
    worker.join().expect("evidencegen worker completes");
}
