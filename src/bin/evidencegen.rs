//! Development generator for the filter2 rows2 loop-evidence input.
//! The generated evidence is untrusted input to certgen: generation either
//! validates it through the real audit or fails.  This tool exists so the
//! large spec-derived validity and fold terms are reused exactly rather than
//! hand-paraphrased into JSON.

use amber_machine_poc::certcbor::{self, EvidenceInputDoc};
use amber_machine_poc::logic::Sort;
use amber_machine_poc::proof::{BvFact, LoopEvidence, NatFact};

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
    let crc2 = evidence(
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

    let a = var("a");
    let adler_low = srcplus(48);
    let adler = evidence(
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
