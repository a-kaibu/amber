//! Generate or independently audit the first finite-machine-code
//! minimality evidence documents.  Generation validates the exact bytes it
//! is about to write through decode+audit; audit never invokes the solver.

use amber_machine_poc::optproof;

fn usage() -> &'static str {
    "usage:\n  optproof generate OUTPUT.cbor [add64|doubleadd64|inc64|xor64|not64|inc264|orimm64|shl264]\n  optproof audit INPUT.cbor"
}

fn print_summary(summary: &optproof::AuditSummary) {
    println!(
        "ok candidate_cost={} lower_cost_programs={} proof_vars={} proof_input_clauses={} proof_steps={}",
        summary.candidate_cost,
        summary.lower_cost_programs,
        summary.proof_vars,
        summary.proof_input_clauses,
        summary.proof_steps
    );
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        return Err(usage().into());
    }
    match args[1].as_str() {
        "generate" => {
            if args.len() > 4 {
                return Err(usage().into());
            }
            let kernel = if args.len() == 4 {
                args[3].as_str()
            } else {
                "add64"
            };
            let generated = optproof::generate_builtin(kernel)?;
            std::fs::write(&args[2], &generated.bytes)
                .map_err(|e| format!("write {}: {e}", args[2]))?;
            print_summary(&generated.summary);
            println!("wrote {} bytes to {}", generated.bytes.len(), args[2]);
            Ok(())
        }
        "audit" => {
            if args.len() != 3 {
                return Err(usage().into());
            }
            let bytes = std::fs::read(&args[2]).map_err(|e| format!("read {}: {e}", args[2]))?;
            let decoded = optproof::decode_document(&bytes)?;
            let summary = optproof::audit_document(&decoded)?;
            print_summary(&summary);
            Ok(())
        }
        _ => Err(usage().into()),
    }
}

fn main() {
    if let Err(error) = run() {
        eprintln!("error: {error}");
        std::process::exit(1);
    }
}
