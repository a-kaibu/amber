//! Generation side for Stage 3 certificates: build the real artifact with
//! the production toolchain, extract the entry body, and emit the
//! certificate JSON bound to those exact bytes and the contract
//! representation.  This is the `verify`-side producer — generation may
//! dispatch on the entry; checking (`amber-machine audit-cert`) is generic
//! and never uses this binary.
//!
//! Usage: amber-certgen ENTRY CERTIFICATE_JSON CONTRACT_JSON
//!   ENTRY: byte_sum | copy_disjoint | copy2_chunked

use amber_machine_poc::{
    cert,
    common::Role,
    logic::{Sort, Term},
    native, source, stage3,
};
use std::{env, fs, path::PathBuf};

fn extract_linked(
    root: &PathBuf,
    example: &str,
) -> Result<(Vec<u8>, Vec<(Role, (usize, usize))>), String> {
    let source_text =
        fs::read_to_string(root.join(example)).map_err(|e| e.to_string())?;
    let package = source::parse(&source_text)?;
    let (bytes, spans, _) = native::link(&package)?;
    Ok((bytes, spans.into_iter().collect()))
}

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
        "copy2_chunked" => {
            let (text, spans) = extract_linked(&root, "examples/copy2-chunked.amber")?;
            let span_of = |role: Role| -> Result<(usize, usize), String> {
                spans
                    .iter()
                    .find_map(|(r, span)| (*r == role).then_some(*span))
                    .ok_or_else(|| format!("{role:?} span missing from the linked artifact"))
            };
            let raw_caller_span = span_of(Role::Custom("copy2_chunked"))?;
            let raw_callee_span = span_of(Role::Custom("copy_chunk"))?;
            // The linker output is the ELF-shaped object; the certificate
            // binds exactly the contiguous text covering both entries —
            // the same bytes an audit extracts from the linked artifact —
            // and every span is translated into those text coordinates.
            let text_start = raw_caller_span.0.min(raw_callee_span.0);
            let text_end = raw_caller_span.1.max(raw_callee_span.1);
            let shift = |span: (usize, usize)| (span.0 - text_start, span.1 - text_start);
            let caller_span = shift(raw_caller_span);
            let callee_span = shift(raw_callee_span);
            let text = text[text_start..text_end].to_vec();
            let callee_body = text[callee_span.0..callee_span.1].to_vec();
            // The callee is verified symbolically in its own contract —
            // the caller instantiates that shape at the concrete chunk
            // size.  This is the composition the certificate chain binds:
            // general callee, concrete actuals.
            let (callee_evidence, callee_bindings, callee_regions) = stage3::copy_evidence();
            let callee_input = stage3::EntryAudit {
                bytes: callee_body.clone(),
                evidence: callee_evidence,
                bindings: callee_bindings,
                regions: callee_regions,
                postcondition: None,
                output_base: Term::var("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: stage3::copy_memory_postcondition(),
            };
            let callee_contract = cert::produce_contract(
                "copy_chunk",
                &callee_input,
                &stage3::copy_memory_postcondition(),
            )?;
            let callee_contract_file = format!("{callee_contract}\n");
            let callee_certificate = cert::produce_certificate(
                "copy_chunk",
                &callee_body,
                callee_contract_file.as_bytes(),
                &callee_input,
            )?;
            // The caller copies 2n bytes as two fixed chunks of 32 — its
            // audit contract is concrete: input and output extents of 64,
            // range equality over both halves.
            let dst = Term::var("dst", Sort::Nat);
            let src = Term::var("src", Sort::Nat);
            let thirty_two = Term::NatLit(32);
            let sixty_four = Term::NatLit(64);
            let regions = vec![
                amber_machine_poc::region::Region::new(
                    "mem0",
                    src.clone(),
                    sixty_four.clone(),
                    amber_machine_poc::region::Permissions::READ,
                    true,
                )
                .map_err(|e| e.to_string())?,
                amber_machine_poc::region::Region::new(
                    "mem0",
                    dst.clone(),
                    sixty_four.clone(),
                    amber_machine_poc::region::Permissions::WRITE,
                    false,
                )
                .map_err(|e| e.to_string())?,
            ];
            let plus32 = |base: &Term| {
                Term::NatAdd(Box::new(base.clone()), Box::new(Term::NatLit(32)))
            };
            let memory_postcondition = vec![
                amber_machine_poc::proof::MemoryFact {
                    dst: dst.clone(),
                    src: src.clone(),
                    len: thirty_two.clone(),
                },
                amber_machine_poc::proof::MemoryFact {
                    dst: plus32(&dst),
                    src: plus32(&src),
                    len: thirty_two.clone(),
                },
            ];
            let audit_input = stage3::EntryAudit {
                bytes: text[caller_span.0..caller_span.1].to_vec(),
                evidence: stage3::copy_evidence().0,
                bindings: vec![(7, dst.clone()), (6, src.clone())],
                regions,
                postcondition: None,
                output_base: dst.clone(),
                text: Some(text.clone()),
                entry_span: Some(caller_span),
                callee_spans: vec![callee_span],
                callee_effects: Vec::new(),
                memory_postcondition: memory_postcondition.clone(),
            };
            if std::env::var("CERTGEN_DUMP_TEXT").is_ok() {
                fs::write("target/certgen-text.bin", &text).map_err(|e| e.to_string())?;
            }
            let contract = cert::produce_contract(&entry, &audit_input, &memory_postcondition)?;
            let contract_file = format!("{contract}\n");
            let certificate = cert::produce_certificate_with_composition(
                &entry,
                &text,
                contract_file.as_bytes(),
                &audit_input,
                Some(cert::WireComposition {
                    entry_span: caller_span,
                    callees: vec![cert::WireCallee {
                        entry: "copy_chunk".to_string(),
                        span: callee_span,
                        certificate: callee_certificate,
                        contract: callee_contract_file,
                    }],
                }),
            )?;
            (certificate, contract)
        }
        other => return Err(format!("unknown entry {other}: byte_sum | copy_disjoint | copy2_chunked")),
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
