//! Generation side for Stage 3 certificates: build the real artifact with
//! the production toolchain, extract the entry body, and emit the
//! certificate JSON bound to those exact bytes and the contract
//! representation.  This is the `verify`-side producer — generation may
//! dispatch on the entry; checking (`amber-machine audit-cert`) is generic
//! and never uses this binary.
//!
//! Usage: amber-certgen ENTRY CERTIFICATE_JSON CONTRACT_JSON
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
        .ok_or("usage: amber-certgen ENTRY CERTIFICATE_JSON CONTRACT_JSON")?;
    let output = args
        .next()
        .ok_or("usage: amber-certgen ENTRY CERTIFICATE_JSON CONTRACT_JSON")?;
    let contract_output = args
        .next()
        .ok_or("usage: amber-certgen ENTRY CERTIFICATE_JSON CONTRACT_JSON")?;
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let (certificate, contract) = match entry.as_str() {
        "byte_sum" => {
            let body = extract(&root, "examples/byte-sum.amber", Role::Custom("byte_sum"))?;
            let audit_input = stage3::EntryAudit {
                bytes: body.clone(),
                evidence: stage3::byte_sum_evidence().0,
                bindings: stage3::byte_sum_evidence().1,
                regions: stage3::byte_sum_evidence().2,
                postcondition: Some(stage3::byte_sum_evidence().3),
                output_base: stage3::byte_sum_evidence().4,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
            };
            let contract = cert::produce_contract(&entry, &audit_input, &[])?;
            // The certificate must bind the exact bytes the contract file
            // will carry — including the trailing newline written below —
            // since the checker hashes what it reads from disk.
            let contract_file = format!("{contract}
");
            let certificate =
                cert::produce_certificate(&entry, &body, contract_file.as_bytes(), &audit_input)?;
            (certificate, contract)
        }
        "copy_disjoint" => {
            let body = extract(
                &root,
                "examples/copy-disjoint.amber",
                Role::Custom("copy_disjoint"),
            )?;
            let (evidence, bindings, regions) = stage3::copy_evidence();
            let audit_input = stage3::EntryAudit {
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
            };
            let contract = cert::produce_contract(
                &entry,
                &audit_input,
                &stage3::copy_memory_postcondition(),
            )?;
            let contract_file = format!("{contract}
");
            let certificate =
                cert::produce_certificate(&entry, &body, contract_file.as_bytes(), &audit_input)?;
            (certificate, contract)
        }
        other => return Err(format!("unknown entry {other}: byte_sum | copy_disjoint")),
    };
    fs::write(&output, format!("{certificate}\n")).map_err(|e| e.to_string())?;
    fs::write(&contract_output, format!("{contract}\n")).map_err(|e| e.to_string())?;
    println!("wrote {output} and {contract_output}");
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(1);
    }
}
