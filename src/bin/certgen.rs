//! Generation side for the first Stage 3 certificate: build the real
//! byte_sum artifact with the production toolchain, extract the entry body,
//! and emit the certificate JSON bound to those exact bytes and the approved
//! contract-set lock.  This is the `verify`-side producer; checking is
//! `amber-machine audit-cert` and never uses this binary.
//!
//! Usage: certgen OUTPUT_JSON

use amber_machine_poc::{cert, common::Role, native, source, stage3};
use std::{env, fs, path::PathBuf};

fn run() -> Result<(), String> {
    let output = env::args()
        .nth(1)
        .ok_or("usage: certgen OUTPUT_JSON")?;
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let source_text = fs::read_to_string(root.join("examples/byte-sum.amber")).map_err(|e| e.to_string())?;
    let package = source::parse(&source_text)?;
    let (bytes, spans, _) = native::link(&package)?;
    let role = Role::Custom("byte_sum");
    let (start, end) = spans
        .iter()
        .find_map(|(r, span)| (*r == role).then_some(*span))
        .ok_or("byte_sum span missing from the linked artifact")?;
    let body = bytes[start..end].to_vec();
    let contract = fs::read(root.join("examples/byte-sum-contract-set.json")).map_err(|e| e.to_string())?;
    let (evidence, bindings, regions, postcondition, dst) = stage3::byte_sum_evidence();
    let certificate = cert::produce_certificate(
        "byte_sum",
        &body,
        &contract,
        &stage3::EntryAudit {
            bytes: body.clone(),
            evidence,
            bindings,
            regions,
            postcondition: Some(postcondition),
            output_base: dst,
        },
    )?;
    fs::write(&output, format!("{certificate}\n")).map_err(|e| e.to_string())?;
    println!("wrote {output}");
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(1);
    }
}
