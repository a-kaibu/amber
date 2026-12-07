//! Generation side for Stage 3 certificates: build the real artifact with
//! the production toolchain, extract the entry body, and emit the
//! certificate JSON bound to those exact bytes and the contract
//! representation.  This is the `verify`-side producer — generation may
//! dispatch on the entry; checking (`amber-machine audit-cert`) is generic
//! and never uses this binary.
//!
//! Usage: amber-certgen ENTRY OUTPUT_JSON
//!   ENTRY: byte_sum | copy_disjoint

use amber_machine_poc::{
    cert,
    common::Role,
    logic::{Sort, Term},
    native, source, stage3,
};
use std::{env, fs, path::PathBuf};

fn extract(root: &PathBuf, example: &str, role: Role) -> Result<Vec<u8>, String> {
    let source_text =
        fs::read_to_string(root.join(example)).map_err(|e| e.to_string())?;
    let package = source::parse(&source_text)?;
    let (bytes, spans, _) = native::link(&package)?;
    let (start, end) = spans
        .iter()
        .find_map(|(r, span)| (*r == role).then_some(*span))
        .ok_or("entry span missing from the linked artifact")?;
    Ok(bytes[start..end].to_vec())
}

fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let entry = args
        .next()
        .ok_or("usage: amber-certgen ENTRY OUTPUT_JSON")?;
    let output = args
        .next()
        .ok_or("usage: amber-certgen ENTRY OUTPUT_JSON")?;
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let certificate = match entry.as_str() {
        "byte_sum" => {
            let body = extract(&root, "examples/byte-sum.amber", Role::Custom("byte_sum"))?;
            let contract = fs::read(root.join("examples/byte-sum-contract-set.json"))
                .map_err(|e| e.to_string())?;
            let (evidence, bindings, regions, postcondition, dst) = stage3::byte_sum_evidence();
            cert::produce_certificate(
                &entry,
                &body,
                &contract,
                &stage3::EntryAudit {
                    bytes: body.clone(),
                    evidence,
                    bindings,
                    regions,
                    postcondition: Some(postcondition),
                    output_base: dst,
text: None,
entry_span: None,
callee_spans: Vec::new(),
callee_effects: Vec::new(),
memory_postcondition: Vec::new(),
                },
            )?
        }
        "copy_disjoint" => {
            let body = extract(
                &root,
                "examples/copy-disjoint.amber",
                Role::Custom("copy_disjoint"),
            )?;
            // The copy package has no bounded contract-set lock (the spec
            // DSL cannot yet express symbolic-length copy semantics — the
            // Stage 3 gap); the certificate binds to the package source,
            // which carries the authoritative contract text.
            let contract = fs::read(root.join("examples/copy-disjoint.amber"))
                .map_err(|e| e.to_string())?;
            let (evidence, bindings, regions) = stage3::copy_evidence();
            cert::produce_certificate(
                &entry,
                &body,
                &contract,
                &stage3::EntryAudit {
                    bytes: body.clone(),
                    evidence,
                    bindings,
                    regions,
                    postcondition: None,
                    output_base: Term::var("dst", Sort::Nat),
text: None,
entry_span: None,
callee_spans: Vec::new(),
callee_effects: Vec::new(),
memory_postcondition: stage3::copy_memory_postcondition(),
                },
            )?
        }
        other => return Err(format!("unknown entry {other}: byte_sum | copy_disjoint")),
    };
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
