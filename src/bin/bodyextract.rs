//! Generation-side extraction of the exact entry body bytes a certificate
//! binds, for the independent `amber-machine audit-cert` check.  Extraction
//! is pure linking - no validation - so this never substitutes for the
//! audit; it only prepares the audit's input artifact.
//!
//! Usage: bodyextract SOURCE ENTRY OUTPUT_BIN

use amber_machine_poc::{common::Role, native, source};

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 4 {
        return Err("usage: bodyextract SOURCE ENTRY OUTPUT_BIN".into());
    }
    let contents = std::fs::read(&args[1]).map_err(|e| e.to_string())?;
    let body_text = std::str::from_utf8(&contents).map_err(|e| e.to_string())?;
    let package = source::parse(body_text)?;
    let (bytes, spans, _) = native::link(&package)?;
    let role = Role::Custom(Box::leak(args[2].clone().into_boxed_str()));
    let (start, end) = spans
        .iter()
        .find_map(|(r, span)| (*r == role).then_some(*span))
        .ok_or("entry span missing from the linked artifact")?;
    std::fs::write(&args[3], &bytes[start..end]).map_err(|e| e.to_string())?;
    println!("wrote {} bytes to {}", end - start, args[3]);
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(1);
    }
}
