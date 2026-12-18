//! Generation side for Stage 3 certificates: build the real artifact with
//! the production toolchain, extract the entry body, and emit the
//! certificate bound to those exact bytes and the contract
//! representation.  This is the `verify`-side producer — generation may
//! dispatch on the entry; checking (`amber-machine audit-cert`) is generic
//! and never uses this binary.
//!
//! Certificates, contracts, and evidence inputs are deterministic CBOR
//! over the hash-consed term DAG of `docs/cbor-format.md`.  The files are
//! written as exactly the document bytes — no trailing newline, no
//! whitespace convention: the digest binding covers what the file
//! carries, byte for byte.
//!
//! Usage: amber-certgen ENTRY CERTIFICATE CONTRACT
//!   ENTRY: byte_sum | copy_disjoint | copy2_chunked
//!        | custom ENTRY SOURCE INPUT CERTIFICATE CONTRACT [BODY]

use amber_machine_poc::{
    cert,
    certcbor::{self, CalleeDoc, CompositionDoc},
    common::Role,
    logic::Sort,
    native, source, stage3, workspace,
};
use std::{env, fs, path::PathBuf};

fn extract_linked(
    root: &PathBuf,
    example: &str,
) -> Result<(Vec<u8>, Vec<(Role, (usize, usize))>), String> {
    let source_text = fs::read_to_string(root.join(example)).map_err(|e| e.to_string())?;
    let package = source::parse(&source_text)?;
    let (bytes, spans, _) = native::link(&package)?;
    Ok((bytes, spans.into_iter().collect()))
}

fn extract(root: &PathBuf, example: &str, role: Role) -> Result<Vec<u8>, String> {
    extract_at(&root.join(example), role)
}

/// Read the source from exactly the path given.  Custom mode is a user
/// facing tool: the source path is resolved against the caller's working
/// directory like every other CLI input, never against the directory the
/// compiler itself was built in.
/// Link exactly the input the user pointed at: a flat custom source parses
/// directly, while a JSON workspace manifest resolves through the module
/// system.  Both paths end at the same `native::link` the build command
/// uses, so the bytes certgen validates evidence against are exactly the
/// artifact bytes the certificate later binds.
fn link_input_at(path: &PathBuf) -> Result<(Vec<u8>, Vec<(Role, (usize, usize))>), String> {
    let contents = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let body = std::str::from_utf8(&contents).map_err(|e| e.to_string())?;
    if body.trim_start().starts_with('{') {
        let loaded = workspace::load(path)?;
        let (bytes, spans, _) = native::link(&loaded.package)?;
        return Ok((bytes, spans.into_iter().collect()));
    }
    let package = source::parse(body)?;
    let (bytes, spans, _) = native::link(&package)?;
    Ok((bytes, spans.into_iter().collect()))
}

fn extract_at(path: &PathBuf, role: Role) -> Result<Vec<u8>, String> {
    let (bytes, spans) = link_input_at(path)?;
    let (start, end) = spans
        .iter()
        .find_map(|(r, span)| (*r == role).then_some(*span))
        .ok_or("entry span missing from the linked artifact")?;
    Ok(bytes[start..end].to_vec())
}

/// Link the source at exactly the path given and return the whole text
/// with every entry span - the compositional extraction shape.
fn extract_linked_at(path: &PathBuf) -> Result<(Vec<u8>, Vec<(Role, (usize, usize))>), String> {
    link_input_at(path)
}

fn custom_input_to_audit(
    bytes: Vec<u8>,
    input: &certcbor::EvidenceInputDoc,
    entry_name: &str,
) -> Result<stage3::EntryAudit, String> {
    let evidence = input.evidence.clone();
    let additional_evidence = input.additional_evidence.clone();
    let hand_written = input.bindings.is_some()
        || input.regions.is_some()
        || input.output_base.is_some()
        || input.postcondition.is_some()
        || input.memory_postcondition.is_some();
    let fully_hand_written =
        input.bindings.is_some() && input.regions.is_some() && input.output_base.is_some();
    if hand_written && !fully_hand_written {
        return Err(
            "contract fields are all-or-nothing: supply bindings, regions and output_base              together for the hand-written escape hatch, or none of them so the audit              contract is derived from the source spec"
                .into(),
        );
    }
    if !hand_written {
        // The one-contract path: the spec in the source the artifact was
        // just extracted from drives the audit contract mechanically.
        // users write the loop evidence; the system derives everything
        // the spec already declares - ABI bindings, regions, per-byte
        // postconditions or copy-shape memory facts.
        let registered = amber_machine_poc::registry::entry(entry_name).ok_or_else(|| {
            format!(
                "entry {entry_name} is not registered - does the source declare its implementation?"
            )
        })?;
        let derived = amber_machine_poc::spec_audit::derive(
            &amber_machine_poc::arena::garena(),
            &registered.spec,
        )
        .map_err(|e| format!("spec does not translate to an audit contract: {e}"))?;
        return Ok(stage3::EntryAudit {
            bytes,
            evidence,
            additional_evidence,
            length_domain: derived.length_domain,
            bindings: derived.bindings,
            regions: derived.regions,
            postcondition: derived.postcondition,
            output_base: derived.output_base,
            text: None,
            entry_span: None,
            callee_spans: Vec::new(),
            callee_effects: Vec::new(),
            memory_postcondition: derived.memory_postcondition,
            map_postcondition: derived.map_postcondition,
            register_postcondition: derived.register_postcondition,
        });
    }
    let mut bindings = Vec::new();
    for (reg, term) in input.bindings.as_ref().expect("hand-written checked") {
        bindings.push((*reg, *term));
    }
    let mut regions = Vec::new();
    for region in input.regions.as_ref().expect("hand-written checked") {
        regions.push(
            amber_machine_poc::region::Region::new(
                &amber_machine_poc::arena::garena(),
                cert::intern(&region.memory),
                region.base,
                region.length,
                amber_machine_poc::region::Permissions {
                    readable: region.readable,
                    writable: region.writable,
                },
                region.initialized,
            )
            .map_err(|e| format!("region: {e}"))?,
        );
    }
    let postcondition = input.postcondition.as_ref().map(|bytes| {
        bytes
            .iter()
            .map(|(offset, term)| (*offset, *term))
            .collect()
    });
    let mut memory_postcondition = Vec::new();
    for fact in input.memory_postcondition.iter().flatten() {
        memory_postcondition.push(amber_machine_poc::proof::MemoryFact {
            dst: fact.dst,
            src: fact.src,
            len: fact.len,
        });
    }
    Ok(stage3::EntryAudit {
        bytes,
        evidence,
        additional_evidence,
        length_domain: None,
        bindings,
        regions,
        postcondition,
        output_base: *input.output_base.as_ref().expect("hand-written checked"),
        text: None,
        entry_span: None,
        callee_spans: Vec::new(),
        callee_effects: Vec::new(),
        memory_postcondition,
        map_postcondition: Vec::new(),
        register_postcondition: Vec::new(),
    })
}

/// Extract one callee's share of an input document as a standalone leaf
/// input: the callee's own evidence, nothing else.
fn leaf_input(evidence: amber_machine_poc::proof::LoopEvidence) -> certcbor::EvidenceInputDoc {
    certcbor::EvidenceInputDoc {
        evidence,
        additional_evidence: Vec::new(),
        bindings: None,
        regions: None,
        postcondition: None,
        output_base: None,
        memory_postcondition: None,
        callees: Vec::new(),
    }
}

/// Validate an entry first under the stronger universal-natural contract.
/// Some machines are correct only over the spec's declared bounded length
/// domain - a narrow forward counter is the canonical shape, since its
/// low-width increment cannot be a natural correspondence once the counter
/// wraps.  When the universal attempt fails and the derived contract had
/// strengthened the unit-step zero-minimum domain away, retry once with the
/// spec's exact min/max/step domain.  The escape hatch is excluded: a
/// hand-written contract does not tell generation which variable is the
/// spec length.  This is generation-side proof search only: the emitted
/// contract carries the domain explicitly, and the audit that accepts it
/// is the same independent audit in either case.
fn audit_with_length_domain_fallback(
    entry_name: &str,
    audit_input: stage3::EntryAudit,
    spec_derived_contract: bool,
) -> (stage3::EntryAudit, stage3::AuditReport) {
    let report = stage3::audit(&amber_machine_poc::arena::garena(), &audit_input);
    if matches!(report.verdict, amber_machine_poc::proof::Verdict::Verified)
        || audit_input.length_domain.is_some()
        || !spec_derived_contract
    {
        return (audit_input, report);
    }
    let Some(registered) = amber_machine_poc::registry::entry(entry_name) else {
        return (audit_input, report);
    };
    let mut exact_input = audit_input;
    exact_input.length_domain = Some(amber_machine_poc::spec_audit::exact_length_domain(
        &amber_machine_poc::arena::garena(),
        &registered.spec,
    ));
    let exact_report = stage3::audit(&amber_machine_poc::arena::garena(), &exact_input);
    (exact_input, exact_report)
}

fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let first = args.next().ok_or(
        "usage: amber-certgen ENTRY CERTIFICATE CONTRACT
       amber-certgen custom ENTRY SOURCE INPUT CERTIFICATE CONTRACT [BODY]",
    )?;
    if first == "custom" {
        // Third-party evidence entry point: the user writes the invariant,
        // measure and correspondences by hand; certgen extracts the real
        // artifact bytes from the source, validates the evidence with the
        // same audit the checker runs — invalid evidence is never
        // certified — and only then emits certificate and contract.
        let entry = args.next().ok_or("custom mode: entry name missing")?;
        let source_file = args.next().ok_or("custom mode: source file missing")?;
        let input_file = args.next().ok_or("custom mode: input file missing")?;
        let output = args
            .next()
            .ok_or("custom mode: certificate output missing")?;
        let contract_output = args.next().ok_or("custom mode: contract output missing")?;
        let input_bytes = fs::read(&input_file).map_err(|e| e.to_string())?;
        let input =
            certcbor::decode_evidence_input(&amber_machine_poc::arena::garena(), &input_bytes)
                .map_err(|e| format!("input does not parse: {e}"))?;
        if !input.callees.is_empty() {
            // Compositional generation: the caller certificate binds the
            // whole linked text and the nested callee certificates.  Every
            // callee is validated by the same audit the checker runs before
            // anything is certified; the caller's effects are derived from
            // the produced callee contracts - never annotated.
            let (linked, spans) = extract_linked_at(&PathBuf::from(&source_file))?;
            let span_of = |name: &str| -> Result<(usize, usize), String> {
                spans
                    .iter()
                    .find_map(|(r, span)| {
                        (*r == Role::Custom(Box::leak(name.to_string().into_boxed_str())))
                            .then_some(*span)
                    })
                    .ok_or_else(|| format!("entry {name} span missing from the linked artifact"))
            };
            let raw_caller_span = span_of(&entry)?;
            let mut raw_callee_spans = Vec::new();
            for (name, _) in &input.callees {
                raw_callee_spans.push((name.clone(), span_of(name)?));
            }
            // Canonical order: span start in the linked text.
            raw_callee_spans.sort_by_key(|(_, span)| span.0);
            let mut text_start = raw_caller_span.0;
            let mut text_end = raw_caller_span.1;
            for (_, span) in &raw_callee_spans {
                text_start = text_start.min(span.0);
                text_end = text_end.max(span.1);
            }
            let shift = |span: (usize, usize)| (span.0 - text_start, span.1 - text_start);
            let caller_span = shift(raw_caller_span);
            let text = linked[text_start..text_end].to_vec();
            // Validate and certify every callee first: effects derive from
            // produced contracts, so callee order is generation order.
            let mut wire_callees = Vec::new();
            let mut callee_spans = Vec::new();
            let mut callee_effects = Vec::new();
            for (name, raw_span) in &raw_callee_spans {
                let span = shift(*raw_span);
                let body = text[span.0..span.1].to_vec();
                let callee_evidence = input
                    .callees
                    .iter()
                    .find_map(|(n, e)| (n == name).then_some(e.clone()))
                    .expect("keyed");
                let leaf = leaf_input(callee_evidence);
                let callee_audit = custom_input_to_audit(body.clone(), &leaf, name)?;
                let (callee_audit, report) =
                    audit_with_length_domain_fallback(name, callee_audit, true);
                if !matches!(report.verdict, amber_machine_poc::proof::Verdict::Verified) {
                    return Err(format!(
                        "callee {name} evidence does not verify - no certificate emitted: {:?}: {}",
                        report.verdict, report.detail
                    ));
                }
                let memory_prefixes = callee_audit.memory_postcondition.clone();
                let contract = cert::produce_contract(
                    &amber_machine_poc::arena::garena(),
                    name,
                    &callee_audit,
                    &memory_prefixes,
                )?;
                let certificate = cert::produce_certificate(
                    &amber_machine_poc::arena::garena(),
                    name,
                    &body,
                    &contract,
                    &callee_audit,
                )?;
                // The caller instantiates what the callee's contract
                // establishes - derived, never annotated.
                let parsed =
                    certcbor::decode_contract(&amber_machine_poc::arena::garena(), &contract)
                        .map_err(|e| format!("produced callee contract does not parse: {e}"))?;
                callee_effects.push(
                    cert::derive_callee_effect(&amber_machine_poc::arena::garena(), &parsed)
                        .map_err(|e| format!("callee {name} effect: {e}"))?,
                );
                callee_spans.push(span);
                wire_callees.push(CalleeDoc {
                    entry: name.clone(),
                    span,
                    certificate,
                    contract,
                });
            }
            // The caller contract derives from its spec exactly like leaf
            // entries; the compositional pieces come from the linked text.
            let caller_body = text[caller_span.0..caller_span.1].to_vec();
            let leaf = certcbor::EvidenceInputDoc {
                evidence: input.evidence.clone(),
                additional_evidence: input.additional_evidence.clone(),
                bindings: input.bindings.clone(),
                regions: input.regions.clone(),
                postcondition: input.postcondition.clone(),
                output_base: input.output_base.clone(),
                memory_postcondition: input.memory_postcondition.clone(),
                callees: Vec::new(),
            };
            let mut audit_input = custom_input_to_audit(caller_body, &leaf, &entry)?;
            audit_input.text = Some(text.clone());
            audit_input.entry_span = Some(caller_span);
            audit_input.callee_spans = callee_spans;
            audit_input.callee_effects = callee_effects;
            let (audit_input, report) =
                audit_with_length_domain_fallback(&entry, audit_input, leaf.bindings.is_none());
            if !matches!(report.verdict, amber_machine_poc::proof::Verdict::Verified) {
                return Err(format!(
                    "caller evidence does not verify - no certificate emitted: {:?}: {}",
                    report.verdict, report.detail
                ));
            }
            let memory_prefixes = audit_input.memory_postcondition.clone();
            let contract = cert::produce_contract(
                &amber_machine_poc::arena::garena(),
                &entry,
                &audit_input,
                &memory_prefixes,
            )?;
            let certificate = cert::produce_certificate_with_composition(
                &amber_machine_poc::arena::garena(),
                &entry,
                &text,
                &contract,
                &audit_input,
                Some(CompositionDoc {
                    entry_span: caller_span,
                    callees: wire_callees,
                }),
            )?;
            fs::write(&output, &certificate).map_err(|e| e.to_string())?;
            fs::write(&contract_output, &contract).map_err(|e| e.to_string())?;
            // Optional sixth argument: write the exact linked compositional
            // text the certificate binds.  Call entries are position
            // dependent (call displacements), so only these bytes — not an
            // ELF extraction — can feed the independent audit-cert check.
            if let Some(body_output) = args.next() {
                fs::write(&body_output, &text).map_err(|e| e.to_string())?;
            }
            println!(
                "wrote {output} and {contract_output} (compositional evidence validated by audit)"
            );
            return Ok(());
        }
        let body = extract_at(
            &PathBuf::from(&source_file),
            Role::Custom(Box::leak(entry.clone().into_boxed_str())),
        )?;
        let audit_input = custom_input_to_audit(body.clone(), &input, &entry)?;
        // Validate before certifying: the same audit the independent
        // checker runs.  Generation must never emit a certificate for
        // evidence that does not verify — fail fast with the real verdict.
        // If the stronger universal contract is out of reach, the fallback
        // retries the spec's explicit bounded domain before giving up.
        let (audit_input, report) =
            audit_with_length_domain_fallback(&entry, audit_input, input.bindings.is_none());
        if !matches!(report.verdict, amber_machine_poc::proof::Verdict::Verified) {
            return Err(format!(
                "evidence does not verify — no certificate emitted: {:?}: {}",
                report.verdict, report.detail
            ));
        }
        let memory_prefixes = audit_input.memory_postcondition.clone();
        let contract = cert::produce_contract(
            &amber_machine_poc::arena::garena(),
            &entry,
            &audit_input,
            &memory_prefixes,
        )?;
        let certificate = cert::produce_certificate(
            &amber_machine_poc::arena::garena(),
            &entry,
            &body,
            &contract,
            &audit_input,
        )?;
        fs::write(&output, &certificate).map_err(|e| e.to_string())?;
        fs::write(&contract_output, &contract).map_err(|e| e.to_string())?;
        // Optional sixth argument: the exact entry body the certificate
        // binds, for the independent audit-cert check.
        if let Some(body_output) = args.next() {
            fs::write(&body_output, &body).map_err(|e| e.to_string())?;
        }
        println!("wrote {output} and {contract_output} (evidence validated by audit)");
        return Ok(());
    }
    let entry = first;
    let output = args
        .next()
        .ok_or("usage: amber-certgen ENTRY CERTIFICATE CONTRACT")?;
    let contract_output = args
        .next()
        .ok_or("usage: amber-certgen ENTRY CERTIFICATE CONTRACT")?;
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let (certificate, contract) = match entry.as_str() {
        "byte_sum" => {
            let body = extract(&root, "examples/byte-sum.amber", Role::Custom("byte_sum"))?;
            let audit_input = stage3::EntryAudit {
                bytes: body.clone(),
                evidence: stage3::byte_sum_evidence(&amber_machine_poc::arena::garena()).0,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings: stage3::byte_sum_evidence(&amber_machine_poc::arena::garena()).1,
                regions: stage3::byte_sum_evidence(&amber_machine_poc::arena::garena()).2,
                postcondition: Some(
                    stage3::byte_sum_evidence(&amber_machine_poc::arena::garena()).3,
                ),
                output_base: stage3::byte_sum_evidence(&amber_machine_poc::arena::garena()).4,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            };
            let contract = cert::produce_contract(
                &amber_machine_poc::arena::garena(),
                &entry,
                &audit_input,
                &[],
            )?;
            let certificate = cert::produce_certificate(
                &amber_machine_poc::arena::garena(),
                &entry,
                &body,
                &contract,
                &audit_input,
            )?;
            (certificate, contract)
        }
        "copy_disjoint" => {
            let body = extract(
                &root,
                "examples/copy-disjoint.amber",
                Role::Custom("copy_disjoint"),
            )?;
            let (evidence, bindings, regions) =
                stage3::copy_evidence(&amber_machine_poc::arena::garena());
            let audit_input = stage3::EntryAudit {
                bytes: body.clone(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: None,
                output_base: amber_machine_poc::arena::gvar("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: stage3::copy_memory_postcondition(
                    &amber_machine_poc::arena::garena(),
                ),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            };
            let contract = cert::produce_contract(
                &amber_machine_poc::arena::garena(),
                &entry,
                &audit_input,
                &stage3::copy_memory_postcondition(&amber_machine_poc::arena::garena()),
            )?;
            let certificate = cert::produce_certificate(
                &amber_machine_poc::arena::garena(),
                &entry,
                &body,
                &contract,
                &audit_input,
            )?;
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
            let (callee_evidence, callee_bindings, callee_regions) =
                stage3::copy_evidence(&amber_machine_poc::arena::garena());
            let callee_input = stage3::EntryAudit {
                bytes: callee_body.clone(),
                evidence: callee_evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings: callee_bindings,
                regions: callee_regions,
                postcondition: None,
                output_base: amber_machine_poc::arena::gvar("dst", Sort::Nat),
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: stage3::copy_memory_postcondition(
                    &amber_machine_poc::arena::garena(),
                ),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            };
            let callee_contract = cert::produce_contract(
                &amber_machine_poc::arena::garena(),
                "copy_chunk",
                &callee_input,
                &stage3::copy_memory_postcondition(&amber_machine_poc::arena::garena()),
            )?;
            let callee_certificate = cert::produce_certificate(
                &amber_machine_poc::arena::garena(),
                "copy_chunk",
                &callee_body,
                &callee_contract,
                &callee_input,
            )?;
            // The caller copies 2n bytes as two fixed chunks of 32 — its
            // audit contract is concrete: input and output extents of 64,
            // range equality over both halves.
            let dst = amber_machine_poc::arena::gvar("dst", Sort::Nat);
            let src = amber_machine_poc::arena::gvar("src", Sort::Nat);
            let thirty_two = amber_machine_poc::arena::gnat_lit(32);
            let sixty_four = amber_machine_poc::arena::gnat_lit(64);
            let regions = vec![
                amber_machine_poc::region::Region::new(
                    &amber_machine_poc::arena::garena(),
                    "mem0",
                    src,
                    sixty_four,
                    amber_machine_poc::region::Permissions::READ,
                    true,
                )
                .map_err(|e| e.to_string())?,
                amber_machine_poc::region::Region::new(
                    &amber_machine_poc::arena::garena(),
                    "mem0",
                    dst,
                    sixty_four,
                    amber_machine_poc::region::Permissions::WRITE,
                    false,
                )
                .map_err(|e| e.to_string())?,
            ];
            let plus32 = |base: amber_machine_poc::arena::TermId| {
                amber_machine_poc::arena::gnat_add(base, amber_machine_poc::arena::gnat_lit(32))
            };
            let memory_postcondition = vec![
                amber_machine_poc::proof::MemoryFact {
                    dst,
                    src,
                    len: thirty_two,
                },
                amber_machine_poc::proof::MemoryFact {
                    dst: plus32(dst),
                    src: plus32(src),
                    len: thirty_two,
                },
            ];
            let audit_input = stage3::EntryAudit {
                bytes: text[caller_span.0..caller_span.1].to_vec(),
                evidence: stage3::copy_evidence(&amber_machine_poc::arena::garena()).0,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings: vec![(7, dst), (6, src)],
                regions,
                postcondition: None,
                output_base: dst.clone(),
                text: Some(text.clone()),
                entry_span: Some(caller_span),
                callee_spans: vec![callee_span],
                callee_effects: Vec::new(),
                memory_postcondition: memory_postcondition.clone(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            };
            if std::env::var("CERTGEN_DUMP_TEXT").is_ok() {
                fs::write("target/certgen-text.bin", &text).map_err(|e| e.to_string())?;
            }
            let contract = cert::produce_contract(
                &amber_machine_poc::arena::garena(),
                &entry,
                &audit_input,
                &memory_postcondition,
            )?;
            let certificate = cert::produce_certificate_with_composition(
                &amber_machine_poc::arena::garena(),
                &entry,
                &text,
                &contract,
                &audit_input,
                Some(CompositionDoc {
                    entry_span: caller_span,
                    callees: vec![CalleeDoc {
                        entry: "copy_chunk".to_string(),
                        span: callee_span,
                        certificate: callee_certificate,
                        contract: callee_contract,
                    }],
                }),
            )?;
            (certificate, contract)
        }
        other => {
            return Err(format!(
                "unknown entry {other}: byte_sum | copy_disjoint | copy2_chunked | custom"
            ));
        }
    };
    fs::write(&output, &certificate).map_err(|e| e.to_string())?;
    fs::write(&contract_output, &contract).map_err(|e| e.to_string())?;
    println!("wrote {output} and {contract_output}");
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(1);
    }
}
