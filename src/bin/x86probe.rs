//! Development-time decode probe for the Intel SDM cross-check: reads
//! hex byte sequences on stdin, one per line, and prints the decoded
//! instruction shape - exercising the exact artifact decoders so the
//! checker compares real behavior, never a copy.
//!
//! Lines starting with `n` decode through the native custom-entry decoder
//! (the one custom workspace verification uses); anything else decodes
//! through the flat artifact decoder.  The native mode requires the forms
//! file named by argv[1]: every form the checker intends to exercise, one
//! canonical text per line, registered as a synthetic package so the
//! declare() gate behaves exactly as it does in verification.

use amber_machine_poc::native;
use amber_machine_poc::registry::{self, CustomEntry, CustomPackage};
use amber_machine_poc::spec::parse_spec;
use amber_machine_poc::x86::{build_cfg, decode_all, decode_one, Insn};
use amber_machine_poc::common::{Role, Target};
use std::io::{BufRead, BufWriter, Write};

fn shape(insn: &Insn) -> String {
    match insn {
        Insn::Xor32 { dst, src } => format!("xor32 dst={dst} src={src}"),
        Insn::Test64 { a, b } => format!("test64 a={a} b={b}"),
        Insn::MovzxLoad8 { dst32, base, disp } => format!("movzxload8 dst={dst32} base={base} disp={disp}"),
        Insn::Add32 { dst, src } => format!("add32 dst={dst} src={src}"),
        Insn::Inc64 { reg } => format!("inc64 reg={reg}"),
        Insn::Dec64 { reg } => format!("dec64 reg={reg}"),
        Insn::Shr32 { reg, imm } => format!("shr32 reg={reg} imm={imm}"),
        Insn::Store8 { base, disp, src8 } => format!("store8 base={base} disp={disp} src={src8}"),
        Insn::Mov64 { dst, src } => format!("mov64 dst={dst} src={src}"),
        Insn::Add64 { dst, src } => format!("add64 dst={dst} src={src}"),
        Insn::Mov64Imm32 { reg, imm } => format!("mov64imm32 reg={reg} imm={imm}"),
        other => format!("other {other:?}"),
    }
}

fn hexbytes(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).unwrap())
        .collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() > 1 {
        let forms_text = std::fs::read_to_string(&args[1]).expect("forms file");
        let forms: Vec<String> = forms_text.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect();
        let spec_text = "length 0..=64\nabi input-len\nresult u32 = const32(0)".to_string();
        let spec = parse_spec(&spec_text).expect("probe spec parses");
        let entry = CustomEntry {
            name: "xprobe",
            contract: "xprobe.probe.v1",
            spec,
            spec_text,
            native_forms: forms,
            wasm_forms: Vec::new(),
        };
        let package = CustomPackage {
            name: "xprobe-pkg",
            entries: vec![entry],
            targets: vec![Target::Native],
        };
        registry::register_package(package).expect("probe package registers");
    }
    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    let mut out = BufWriter::new(stdout.lock());
    for line in stdin.lock().lines() {
        let line = line.unwrap();
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix('n') {
            let bytes = hexbytes(rest.trim());
            match native::probe_decode(&bytes, Role::Custom("xprobe")) {
                Ok(code) if code.len() == 1 && code.values().next().unwrap().1 == bytes.len() => {
                    let (op, size) = code.values().next().unwrap();
                    writeln!(out, "ok len={size} {op:?}").unwrap();
                }
                Ok(code) => {
                    writeln!(out, "partial ops={}", code.len()).unwrap();
                }
                Err(_) => writeln!(out, "unsupported").unwrap(),
            }
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix('a') {
            let bytes = hexbytes(rest.trim());
            match decode_all(&bytes) {
                Ok(placed) => writeln!(out, "all count={}", placed.len()).unwrap(),
                Err(err) => writeln!(out, "err {err:?}").unwrap(),
            }
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix('d') {
            let bytes = hexbytes(rest.trim());
            match decode_all(&bytes) {
                Ok(placed) => {
                    for p in placed {
                        writeln!(out, "{}: {}", p.offset, p.insn).unwrap();
                    }
                }
                Err(err) => writeln!(out, "err {err:?}").unwrap(),
            }
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix('c') {
            let bytes = hexbytes(rest.trim());
            match decode_all(&bytes) {
                Ok(placed) => {
                    let total = placed.iter().map(|p| p.offset + p.length).max().unwrap_or(0);
                    match build_cfg(&placed, total) {
                        Ok(cfg) => {
                            writeln!(out, "cfg blocks={} loops={}", cfg.blocks.len(), cfg.loops.len()).unwrap();
                            for natural in &cfg.loops {
                                writeln!(out, "loop head={} headoff={} latch={} latchoff={}",
                                    natural.head, cfg.blocks[natural.head].start,
                                    natural.latch, cfg.blocks[natural.latch].start).unwrap();
                            }
                        }
                        Err(err) => writeln!(out, "cfgerr {err}").unwrap(),
                    }
                }
                Err(err) => writeln!(out, "err {err:?}").unwrap(),
            }
            continue;
        }
        let bytes = hexbytes(trimmed);
        match decode_one(0, &bytes) {
            Ok((insn, len)) => writeln!(out, "ok len={len} {}", shape(&insn)).unwrap(),
            Err(_) => writeln!(out, "unsupported").unwrap(),
        }
    }
}
