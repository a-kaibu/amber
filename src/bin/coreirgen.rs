//! Core IR proof-of-concept compiler driver: the generation-side tooling
//! of the vertical slice.  Builds the sum32 example as Core IR, type
//! checks it under the Core IR discipline, lowers it to x86-64 machine
//! code inside the audit vocabulary, and renders an `.amber` package
//! whose implementation body is the backend output - byte-annotated so
//! the artifact-first build independently revalidates every encoding.
//!
//! Modes beyond the sum32 artifact:
//! - `--compose`: the composition artifact - the wrapper calls the
//!   byte-sum callee, the memory contract discharges at the call site,
//!   compilation inlines, and the machine code is one piece.
//! - `--copy`: the write-side artifact - the byte-copy loop through the
//!   pinned shim path, the first memory-writing machine code the Core
//!   IR pipeline emits.
//! - `--compose-copy`: the write composition artifact - a caller whose
//!   body is one call to the byte-copy callee, the write handoff
//!   discharged at the call site, inlined into one piece of machine
//!   code.
//!
//! The driver also emits the contract-set policy draft: exactly the
//! mechanical derivation the workspace tooling performs - entry contract,
//! specification text, and the instruction forms the implementation
//! declares.  Release review approves that file; the audit trusts it,
//! never this compiler.
//!
//! The architectural point: this binary is a compiler.  It is untrusted
//! generation-side tooling exactly like every other producer in the
//! pipeline - acceptance is decided by the independent audit of the
//! final artifact, which never sees the IR, the type checker, or this
//! driver.
//!
//! Usage: coreirgen OUTPUT.amber
//!    or: coreirgen --forward OUTPUT.amber   (the forward-counter artifact)
//!    or: coreirgen --compose OUTPUT.amber   (the composition artifact)
//!    or: coreirgen --copy OUTPUT.amber      (the write-side artifact)
//!    or: coreirgen --compose-copy OUTPUT.amber   (the write composition)
//!    or: coreirgen --bytes OUTPUT.bin       (the backend's flat machine code)
//!    or: coreirgen --forward-bytes OUTPUT.bin    (the forward flat machine code)
//!    or: coreirgen --evidence OUTPUT.cbor   (the derived loop evidence)
//!    or: coreirgen --forward-evidence OUTPUT.cbor   (the forward loop evidence)
//!    or: coreirgen --copy-evidence OUTPUT.cbor   (the copy loop evidence)
//!    or: coreirgen --twoloop OUTPUT.amber      (the multi-loop package)
//!    or: coreirgen --twoloop-evidence OUTPUT.cbor   (the multi-loop evidence)
//!    or: coreirgen --clamp OUTPUT.amber        (the data-dependent clamp map)
//!    or: coreirgen --clamp-evidence OUTPUT.cbor   (the clamp map evidence)
//!    or: coreirgen --avgmap OUTPUT.amber       (the two-input average map)
//!    or: coreirgen --avgmap-evidence OUTPUT.cbor   (the avgmap evidence)
//!    or: coreirgen --absmap OUTPUT.amber       (the sign-sensitive absolute-difference map)
//!    or: coreirgen --absmap-evidence OUTPUT.cbor  (the absmap evidence)
//!    or: coreirgen --scanmap OUTPUT.amber      (the cumulative-scan recurrence map)
//!    or: coreirgen --scanmap-evidence OUTPUT.cbor  (the scanmap evidence)
//!    or: coreirgen --subscan OUTPUT.amber      (the memory-carried scan - the sub filter)
//!    or: coreirgen --subscan-evidence OUTPUT.cbor  (the subscan evidence)
//!    or: coreirgen --subscan4 OUTPUT.amber     (the strided sub filter at bpp 4)
//!    or: coreirgen --subscan4-evidence OUTPUT.cbor  (the subscan4 evidence)
//!    or: coreirgen --avgscan OUTPUT.amber      (the register-carried average recurrence)
//!    or: coreirgen --avgscan-evidence OUTPUT.cbor  (the avgscan evidence)
//!    or: coreirgen --avgfilter OUTPUT.amber    (the memory-carried average filter)
//!    or: coreirgen --avgfilter-evidence OUTPUT.cbor  (the avgfilter evidence)

use amber_machine_poc::coreir::{
    absmap_example, avgfilter_example, avgmap_example, avgscan_example, clamp8_example,
    copy8_example, cubecopy_example, deptwo_example, mapinc_example, matcopy_example,
    scanmap_example, subscan_example, subscan4_example, sum32_example, sum32_forward_example,
    twoloop_example, type_check, type_check_program, upfilter_example,
};
use amber_machine_poc::coreir_compose::{
    check_calls, copy_wrapper_example, inline_program, wrapper_example,
};
use amber_machine_poc::coreir_x86::{Line, Lowered, lower, render_implementation};

fn json_string(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Emit the `.amber` package and its contract-set policy draft: the
/// mechanical derivation shared by every artifact this driver produces -
/// entry contract, specification text, byte-annotated implementation and
/// the instruction forms it declares.  Release review approves the
/// contract set; the audit trusts it, never this compiler.
fn emit_contract_package(
    output: &str,
    package: &str,
    entry: &str,
    contract: &str,
    spec_flat: &str,
    lowered: &Lowered,
) -> Result<(), String> {
    let body = render_implementation(lowered);
    let mut text = String::new();
    text.push_str(&format!("package {package}\n\n"));
    text.push_str(&format!("contract {contract} = spec {{\n"));
    for line in spec_flat.lines() {
        text.push_str(&format!("  {line}\n"));
    }
    text.push_str("}\n\n");
    text.push_str("require_target x86-64-linux\n\n");
    text.push_str(&format!(
        "implementation x86-64-linux {entry} implements {contract} {{\n"
    ));
    text.push_str(&body);
    text.push_str("}\n");
    std::fs::write(output, &text).map_err(|e| e.to_string())?;
    // The instruction forms the implementation declares - the normalized
    // per-line texts, deduplicated in first-use order, exactly the
    // derivation source::parse performs at build time.
    let mut forms: Vec<String> = Vec::new();
    for line in &lowered.lines {
        let form = match line {
            Line::Inst { text, .. } | Line::Branch { text } => {
                amber_machine_poc::native::normalize_native_form(text)
            }
            Line::Label(_) => continue,
        };
        if !forms.contains(&form) {
            forms.push(form);
        }
    }
    let forms_json = forms
        .iter()
        .map(|f| format!("        {}", json_string(f)))
        .collect::<Vec<_>>()
        .join(",\n");
    let lock = format!(
        "{{\n  \"schema\": \"amber-machine-contract-set-v1\",\n  \"package\": \"{package}\",\n  \"test_corpus\": \"efc908b5072563e8aec3ac77e839979c40b9d65768a50ab1876541eadbeed4e8\",\n  \"targets\": {{\n    \"x86-64-linux\": {{\n      \"machine\": \"amd64-custom-v1\",\n      \"abi\": \"sysv-amd64-linux-entry-v1\",\n      \"loader\": \"elf64-fixed-rx-v1\"\n    }}\n  }},\n  \"stage\": \"{package}\",\n  \"custom_entries\": {{\n    \"{entry}\": {{\n      \"contract\": \"{contract}\",\n      \"spec\": {},\n      \"native_forms\": [\n{}\n      ]\n    }}\n  }}\n}}\n",
        json_string(spec_flat),
        forms_json
    );
    let lock_path = format!("{output}.contract-set.json");
    std::fs::write(&lock_path, &lock).map_err(|e| e.to_string())?;
    println!("wrote core-ir-generated package to {output}");
    println!("wrote contract-set policy draft to {lock_path}");
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let function = sum32_example();
    type_check(&function)
        .map_err(|e| format!("internal: the example itself must type check: {e}"))?;
    let lowered = lower(&function)?;
    match args.as_slice() {
        [_, flag, output]
            if flag == "--evidence"
                || flag == "--forward-evidence"
                || flag == "--copy-evidence"
                || flag == "--twoloop-evidence"
                || flag == "--compose-evidence"
                || flag == "--compose-copy-evidence"
                || flag == "--mapinc-evidence"
                || flag == "--clamp-evidence"
                || flag == "--upfilter-evidence"
                || flag == "--avgmap-evidence"
                || flag == "--absmap-evidence"
                || flag == "--scanmap-evidence"
                || flag == "--subscan-evidence"
                || flag == "--subscan4-evidence"
                || flag == "--avgscan-evidence"
                || flag == "--avgfilter-evidence"
                || flag == "--deptwo-evidence"
                || flag == "--matcopy-evidence"
                || flag == "--cubecopy-evidence" =>
        {
            // the capstone shape: the compiler as the evidence's author.
            // The ghost annotations and the backend placement table
            // derive the loop evidence in machine vocabulary - the
            // artifact-first audit validates it exactly like the
            // hand-written inputs, never seeing this derivation
            if flag == "--compose-evidence" || flag == "--compose-copy-evidence" {
                // the composition capstone: the caller inlines the
                // callee, and the SAME derivation reads the embedded
                // loop - the callee's entry parameters resolve to the
                // caller's own exactly because the caller passes them
                // straight through
                let program = if flag == "--compose-evidence" {
                    vec![wrapper_example(), sum32_example()]
                } else {
                    vec![copy_wrapper_example(), copy8_example()]
                };
                type_check_program(&program)
                    .map_err(|e| format!("internal: the composition must type check: {e}"))?;
                let inlined = inline_program(&program[0], &program)?;
                let lowered_inlined = lower(&inlined)?;
                let cbor = amber_machine_poc::coreir_evidence::derive_evidence_input(
                    &amber_machine_poc::arena::garena(),
                    &inlined,
                    &lowered_inlined,
                )?;
                std::fs::write(output, &cbor).map_err(|e| e.to_string())?;
                println!("wrote {} evidence-input bytes to {output}", cbor.len());
                return Ok(());
            }
            let example = if flag == "--evidence" {
                sum32_example()
            } else if flag == "--forward-evidence" {
                sum32_forward_example()
            } else if flag == "--copy-evidence" {
                copy8_example()
            } else if flag == "--mapinc-evidence" {
                mapinc_example()
            } else if flag == "--clamp-evidence" {
                clamp8_example()
            } else if flag == "--upfilter-evidence" {
                upfilter_example()
            } else if flag == "--avgmap-evidence" {
                avgmap_example()
            } else if flag == "--absmap-evidence" {
                absmap_example()
            } else if flag == "--scanmap-evidence" {
                scanmap_example()
            } else if flag == "--subscan-evidence" {
                subscan_example()
            } else if flag == "--subscan4-evidence" {
                subscan4_example()
            } else if flag == "--avgscan-evidence" {
                avgscan_example()
            } else if flag == "--avgfilter-evidence" {
                avgfilter_example()
            } else if flag == "--deptwo-evidence" {
                deptwo_example()
            } else if flag == "--matcopy-evidence" {
                matcopy_example()
            } else if flag == "--cubecopy-evidence" {
                cubecopy_example()
            } else {
                twoloop_example()
            };
            type_check(&example)
                .map_err(|e| format!("internal: the example itself must type check: {e}"))?;
            let lowered_example = lower(&example)?;
            let cbor = amber_machine_poc::coreir_evidence::derive_evidence_input(
                &amber_machine_poc::arena::garena(),
                &example,
                &lowered_example,
            )?;
            std::fs::write(output, &cbor).map_err(|e| e.to_string())?;
            println!("wrote {} evidence-input bytes to {output}", cbor.len());
        }
        [_, flag, output] if flag == "--bytes" || flag == "--forward-bytes" => {
            let bytes = if flag == "--bytes" {
                lowered.bytes.clone()
            } else {
                let forward = sum32_forward_example();
                type_check(&forward)
                    .map_err(|e| format!("internal: the forward example must type check: {e}"))?;
                lower(&forward)?.bytes
            };
            std::fs::write(output, &bytes).map_err(|e| e.to_string())?;
            println!("wrote {} flat machine bytes to {output}", bytes.len());
        }
        [_, flag, output] if flag == "--compose" => {
            // the composition artifact: the wrapper calls sum32, the
            // contract discharges at the call site, compilation inlines -
            // and the emitted machine code is one piece the audit
            // validates exactly like any other artifact
            let program = vec![wrapper_example(), sum32_example()];
            type_check_program(&program)
                .map_err(|e| format!("internal: the composition must type check: {e}"))?;
            let inlined = inline_program(&program[0], &program)?;
            let composed = lower(&inlined)?;
            emit_contract_package(
                output,
                "amber-coreir-compose",
                "sum32",
                "sum32.words.v1",
                inlined
                    .contract
                    .as_deref()
                    .expect("the inlined composition keeps the caller's contract"),
                &composed,
            )?;
        }
        [_, flag, output] if flag == "--compose-copy" => {
            // the write composition: the caller's body is one call to
            // the byte-copy callee - the callee's write footprint lands
            // exactly in the caller's writable region, and the frame
            // structure is the exclusivity discipline itself
            let program = vec![copy_wrapper_example(), copy8_example()];
            type_check_program(&program)
                .map_err(|e| format!("internal: the write composition must type check: {e}"))?;
            check_calls(&program[0], &program)
                .map_err(|e| format!("internal: the write handoff must discharge: {e}"))?;
            let inlined = inline_program(&program[0], &program)
                .map_err(|e| format!("internal: inlining failed: {e}"))?;
            let lowered = lower(&inlined)?;
            emit_contract_package(
                output,
                "amber-coreir-compose-copy",
                "copy_wrapper",
                "copy8.bytes.v1",
                inlined
                    .contract
                    .as_deref()
                    .expect("the inlined composition keeps the caller's contract"),
                &lowered,
            )?;
        }
        [_, flag, output] if flag == "--forward" => {
            // the forward-counter artifact: the same byte-sum contract,
            // iterated by index < len rather than countdown == 0.  Its
            // machine code exercises the exact unsigned branch semantics
            // the independent audit validates from the bytes alone.
            let forward = sum32_forward_example();
            type_check(&forward)
                .map_err(|e| format!("internal: the forward example must type check: {e}"))?;
            amber_machine_poc::coreir_region::check_memory(&forward).map_err(|e| {
                format!("internal: the forward example must pass memory discipline: {e}")
            })?;
            let lowered_forward = lower(&forward)?;
            emit_contract_package(
                output,
                "amber-coreir-sum32-forward",
                "sum32_forward",
                "sum32forward.words.v1",
                forward
                    .contract
                    .as_deref()
                    .expect("the forward example carries its contract"),
                &lowered_forward,
            )?;
        }
        [_, flag, output] if flag == "--copy" => {
            // the write-side artifact: the byte-copy loop through the
            // pinned shim path - the first memory-writing machine code
            // the Core IR pipeline emits, facing the same audit
            let copy = copy8_example();
            type_check(&copy)
                .map_err(|e| format!("internal: the copy example must type check: {e}"))?;
            let lowered_copy = lower(&copy)?;
            emit_contract_package(
                output,
                "amber-coreir-copy",
                "copy8",
                "copy8.bytes.v1",
                copy.contract
                    .as_deref()
                    .expect("the copy example carries its contract"),
                &lowered_copy,
            )?;
        }
        [_, flag, output] if flag == "--matcopy" => {
            // the nested artifact: the matrix copy - an outer loop
            // counting rows down, an inner loop copying each row's two
            // bytes - the first hierarchical machine code the Core IR
            // pipeline emits.  The contract is the rows-parameterized
            // copy shape output[0..len*2] = input; the audit validates
            // it exactly like every other artifact, never seeing the
            // nesting analysis or the derivation
            let matcopy = matcopy_example();
            type_check(&matcopy)
                .map_err(|e| format!("internal: the matcopy example must type check: {e}"))?;
            let lowered_matcopy = lower(&matcopy)?;
            emit_contract_package(
                output,
                "amber-coreir-matcopy",
                "matcopy",
                "matcopy.bytes.v1",
                matcopy
                    .contract
                    .as_deref()
                    .expect("the matcopy example carries its contract"),
                &lowered_matcopy,
            )?;
        }
        [_, flag, output] if flag == "--cubecopy" => {
            // the three-level artifact: the cube copy - planes of rows
            // of bytes, the affine middle fact coefficient two - the
            // deepest hierarchical machine code the Core IR pipeline
            // emits.  The contract is the planes-parameterized copy
            // shape output[0..len*4] = input; the audit validates it
            // exactly like every other artifact, never seeing the
            // derivation or the widening layout
            let cube = cubecopy_example();
            type_check(&cube)
                .map_err(|e| format!("internal: the cubecopy example must type check: {e}"))?;
            let lowered_cube = lower(&cube)?;
            emit_contract_package(
                output,
                "amber-coreir-cubecopy",
                "cubecopy",
                "cubecopy.bytes.v1",
                cube.contract
                    .as_deref()
                    .expect("the cubecopy example carries its contract"),
                &lowered_cube,
            )?;
        }
        [_, flag, output] if flag == "--mapinc" => {
            // the pointwise-map artifact: the byte-wise increment loop -
            // the simplest shape whose evidence carries the audit's
            // ranged-map fact
            let mapf = mapinc_example();
            type_check(&mapf)
                .map_err(|e| format!("internal: the mapinc example must type check: {e}"))?;
            let lowered_map = lower(&mapf)?;
            emit_contract_package(
                output,
                "amber-coreir-mapinc",
                "mapinc",
                "mapinc.bytes.v1",
                mapf.contract
                    .as_deref()
                    .expect("the mapinc example carries its contract"),
                &lowered_map,
            )?;
        }
        [_, flag, output] if flag == "--clamp" => {
            // the data-dependent pointwise-map artifact: output byte k is
            // min(input(k), 200) - the first compiled shape whose values
            // depend on input data through the cmp+cmov chain rather than
            // through control flow
            let clamp = clamp8_example();
            type_check(&clamp)
                .map_err(|e| format!("internal: the clamp8 example must type check: {e}"))?;
            let lowered_clamp = lower(&clamp)?;
            emit_contract_package(
                output,
                "amber-coreir-clamp8",
                "clamp8",
                "clamp8.bytes.v1",
                clamp
                    .contract
                    .as_deref()
                    .expect("the clamp8 example carries its contract"),
                &lowered_clamp,
            )?;
        }
        [_, flag, output] if flag == "--upfilter" => {
            // the two-input pointwise-map artifact: the PNG up-filter
            // shape - output byte k is input(k) + previous(k)
            let upf = upfilter_example();
            type_check(&upf)
                .map_err(|e| format!("internal: the upfilter example must type check: {e}"))?;
            let lowered_upf = lower(&upf)?;
            emit_contract_package(
                output,
                "amber-coreir-upfilter",
                "upfilter",
                "upfilter.bytes.v1",
                upf.contract
                    .as_deref()
                    .expect("the upfilter example carries its contract"),
                &lowered_upf,
            )?;
        }
        [_, flag, output] if flag == "--avgmap" => {
            // the average-map artifact: output byte k is the floored
            // half of input(k) + previous(k) - the first shift the
            // compiler emits, through the exact shr32 vocabulary
            let avg = avgmap_example();
            type_check(&avg)
                .map_err(|e| format!("internal: the avgmap example must type check: {e}"))?;
            let lowered_avg = lower(&avg)?;
            emit_contract_package(
                output,
                "amber-coreir-avgmap",
                "avgmap",
                "avgmap.bytes.v1",
                avg.contract
                    .as_deref()
                    .expect("the avgmap example carries its contract"),
                &lowered_avg,
            )?;
        }
        [_, flag, output] if flag == "--absmap" => {
            // the absolute-difference map artifact: output byte k is
            // |input(k) - previous(k)| - the first sign-sensitive
            // computation the compiler emits, through the test+cmovs
            // chain the hand-written Paeth migrations validate
            let absm = absmap_example();
            type_check(&absm)
                .map_err(|e| format!("internal: the absmap example must type check: {e}"))?;
            let lowered_absm = lower(&absm)?;
            emit_contract_package(
                output,
                "amber-coreir-absmap",
                "absmap",
                "absmap.bytes.v1",
                absm.contract
                    .as_deref()
                    .expect("the absmap example carries its contract"),
                &lowered_absm,
            )?;
        }
        [_, flag, output] if flag == "--scanmap" => {
            // the scan artifact: output byte k is the cumulative byte sum
            // of input positions 0..=k - the first recurrence the
            // compiler emits, the running sum riding a register exactly
            // as the contract's own fold accumulates it
            let scan = scanmap_example();
            type_check(&scan)
                .map_err(|e| format!("internal: the scanmap example must type check: {e}"))?;
            let lowered_scan = lower(&scan)?;
            emit_contract_package(
                output,
                "amber-coreir-scanmap",
                "scanmap",
                "scanmap.bytes.v1",
                scan.contract
                    .as_deref()
                    .expect("the scanmap example carries its contract"),
                &lowered_scan,
            )?;
        }
        [_, flag, output] if flag == "--subscan" => {
            // the memory-carried scan artifact: the scanmap contract
            // computed through output readback instead of a register
            // accumulator - the true PNG sub-filter shape at unit
            // stride, the recurrence riding memory exactly as the
            // hand-written sub-filter machines carry it
            let sub = subscan_example();
            type_check(&sub)
                .map_err(|e| format!("internal: the subscan example must type check: {e}"))?;
            let lowered_sub = lower(&sub)?;
            emit_contract_package(
                output,
                "amber-coreir-subscan",
                "subscan",
                "subscan.bytes.v1",
                sub.contract
                    .as_deref()
                    .expect("the subscan example carries its contract"),
                &lowered_sub,
            )?;
        }
        [_, flag, output] if flag == "--avgfilter" => {
            // the memory-carried nonlinear recurrence artifact: the true
            // PNG average filter shape, the readback byte IS the spec's
            // masked accumulator through the zext-of-trunc
            // canonicalization
            let avgf = avgfilter_example();
            type_check(&avgf)
                .map_err(|e| format!("internal: the avgfilter example must type check: {e}"))?;
            let lowered_avgf = lower(&avgf)?;
            emit_contract_package(
                output,
                "amber-coreir-avgfilter",
                "avgfilter",
                "avgfilter.bytes.v1",
                avgf.contract
                    .as_deref()
                    .expect("the avgfilter example carries its contract"),
                &lowered_avgf,
            )?;
        }
        [_, flag, output] if flag == "--avgscan" => {
            // the non-telescoping recurrence artifact: the first-row
            // average predictor shape, the fold byte-bounded by its own
            // mask so the stored low byte IS the accumulator
            let avg = avgscan_example();
            type_check(&avg)
                .map_err(|e| format!("internal: the avgscan example must type check: {e}"))?;
            let lowered_avg = lower(&avg)?;
            emit_contract_package(
                output,
                "amber-coreir-avgscan",
                "avgscan",
                "avgscan.bytes.v1",
                avg.contract
                    .as_deref()
                    .expect("the avgscan example carries its contract"),
                &lowered_avg,
            )?;
        }
        [_, flag, output] if flag == "--subscan4" => {
            // the strided memory-carried scan artifact: the PNG sub
            // filter at bytes-per-pixel four, the lane-decomposed
            // recurrence of the hand-written sub4 certificate compiled
            let sub = subscan4_example();
            type_check(&sub)
                .map_err(|e| format!("internal: the subscan4 example must type check: {e}"))?;
            let lowered_sub = lower(&sub)?;
            emit_contract_package(
                output,
                "amber-coreir-subscan4",
                "subscan4",
                "subscan4.bytes.v1",
                sub.contract
                    .as_deref()
                    .expect("the subscan4 example carries its contract"),
                &lowered_sub,
            )?;
        }
        [_, flag, output] if flag == "--deptwo" => {
            // the dependent-loop artifact: input into scratch, scratch
            // into output - memory-mediated sequential dependence
            let dep = deptwo_example();
            type_check(&dep)
                .map_err(|e| format!("internal: the deptwo example must type check: {e}"))?;
            let lowered_dep = lower(&dep)?;
            emit_contract_package(
                output,
                "amber-coreir-deptwo",
                "deptwo",
                "deptwo.bytes.v1",
                dep.contract
                    .as_deref()
                    .expect("the deptwo example carries its contract"),
                &lowered_dep,
            )?;
        }
        [_, flag, output] if flag == "--twoloop" => {
            // the multi-loop artifact: two sequential independent
            // countdown loops - the shape whose evidence is one document
            // per loop, ordered exactly as the machine layout orders the
            // heads
            let two = twoloop_example();
            type_check(&two)
                .map_err(|e| format!("internal: the twoloop example must type check: {e}"))?;
            let lowered_two = lower(&two)?;
            emit_contract_package(
                output,
                "amber-coreir-twoloop",
                "twoloop",
                "twoloop.zero.v1",
                two.contract
                    .as_deref()
                    .expect("the twoloop example carries its contract"),
                &lowered_two,
            )?;
        }
        [_, output] => {
            emit_contract_package(
                output,
                "amber-coreir-sum32",
                "sum32",
                "sum32.words.v1",
                sum32_example()
                    .contract
                    .as_deref()
                    .expect("the sum example carries its contract"),
                &lowered,
            )?;
        }
        _ => {
            return Err(
                "usage: coreirgen OUTPUT.amber | coreirgen --forward OUTPUT.amber | coreirgen --compose OUTPUT.amber | coreirgen --copy OUTPUT.amber | coreirgen --compose-copy OUTPUT.amber | coreirgen --twoloop OUTPUT.amber | coreirgen --bytes OUTPUT.bin | coreirgen --forward-bytes OUTPUT.bin | coreirgen --evidence OUTPUT.cbor | coreirgen --forward-evidence OUTPUT.cbor | coreirgen --copy-evidence OUTPUT.cbor | coreirgen --twoloop-evidence OUTPUT.cbor"
                    .into(),
            );
        }
    }
    Ok(())
}
