//! Core IR proof-of-concept compiler driver: the generation-side tooling
//! of the vertical slice.  Builds the sum32 example as Core IR, type
//! checks it under the Core IR discipline, lowers it to x86-64 machine
//! code inside the audit vocabulary, and renders an `.amber` package
//! whose implementation body is the backend output - byte-annotated so
//! the artifact-first build independently revalidates every encoding.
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
//!    or: coreirgen --bytes OUTPUT.bin   (the backend's flat machine code)

use amber_machine_poc::coreir::{sum32_example, type_check};
use amber_machine_poc::coreir_x86::{lower, render_implementation, Line};

const SPEC: &str = "length 0..=64\nabi input-len\ndef sum = fold(i, 0, len, const32(0), add32(acc, zext32(input(i))))\nresult u32 = sum\n";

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

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let function = sum32_example();
    type_check(&function)
        .map_err(|e| format!("internal: the example itself must type check: {e}"))?;
    let lowered = lower(&function)?;
    match args.as_slice() {
        [_, flag, output] if flag == "--bytes" => {
            std::fs::write(output, &lowered.bytes).map_err(|e| e.to_string())?;
            println!(
                "wrote {} flat machine bytes to {output}",
                lowered.bytes.len()
            );
        }
        [_, output] => {
            let body = render_implementation(&lowered);
            let mut text = String::new();
            text.push_str("package amber-coreir-sum32\n\n");
            text.push_str("contract sum32.words.v1 = spec {\n  length 0..=64\n  abi input-len\n");
            text.push_str(
                "  def sum = fold(i, 0, len, const32(0), add32(acc, zext32(input(i))))\n",
            );
            text.push_str("  result u32 = sum\n}\n\n");
            text.push_str("require_target x86-64-linux\n\n");
            text.push_str("implementation x86-64-linux sum32 implements sum32.words.v1 {\n");
            text.push_str(&body);
            text.push_str("}\n");
            std::fs::write(output, &text).map_err(|e| e.to_string())?;
            // The instruction forms the implementation declares - the
            // normalized per-line texts, deduplicated in first-use order,
            // exactly the derivation source::parse performs at build time.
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
                "{{\n  \"schema\": \"amber-machine-contract-set-v1\",\n  \"package\": \"amber-coreir-sum32\",\n  \"test_corpus\": \"efc908b5072563e8aec3ac77e839979c40b9d65768a50ab1876541eadbeed4e8\",\n  \"targets\": {{\n    \"x86-64-linux\": {{\n      \"machine\": \"amd64-custom-v1\",\n      \"abi\": \"sysv-amd64-linux-entry-v1\",\n      \"loader\": \"elf64-fixed-rx-v1\"\n    }}\n  }},\n  \"stage\": \"amber-coreir-sum32\",\n  \"custom_entries\": {{\n    \"sum32\": {{\n      \"contract\": \"sum32.words.v1\",\n      \"spec\": {},\n      \"native_forms\": [\n{}\n      ]\n    }}\n  }}\n}}\n",
                json_string(SPEC),
                forms_json
            );
            let lock_path = format!("{output}.contract-set.json");
            std::fs::write(&lock_path, &lock).map_err(|e| e.to_string())?;
            println!("wrote core-ir-generated package to {output}");
            println!("wrote contract-set policy draft to {lock_path}");
        }
        _ => {
            return Err("usage: coreirgen OUTPUT.amber | coreirgen --bytes OUTPUT.bin".into());
        }
    }
    Ok(())
}
