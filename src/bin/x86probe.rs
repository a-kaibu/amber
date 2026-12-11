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

use amber_machine_poc::common::{Role, Target};
use amber_machine_poc::native;
use amber_machine_poc::registry::{self, CustomEntry, CustomPackage};
use amber_machine_poc::spec::parse_spec;
use amber_machine_poc::x86::{Insn, build_cfg, decode_all, decode_one};
use std::io::{BufRead, BufWriter, Write};

fn shape(insn: &Insn) -> String {
    match insn {
        Insn::Xor32 { dst, src } => format!("xor32 dst={dst} src={src}"),
        Insn::Test64 { a, b } => format!("test64 a={a} b={b}"),
        Insn::MovzxLoad8 { dst32, base, disp } => {
            format!("movzxload8 dst={dst32} base={base} disp={disp}")
        }
        Insn::Add32 { dst, src } => format!("add32 dst={dst} src={src}"),
        Insn::Inc64 { reg } => format!("inc64 reg={reg}"),
        Insn::Dec64 { reg } => format!("dec64 reg={reg}"),
        Insn::Shr32 { reg, imm } => format!("shr32 reg={reg} imm={imm}"),
        Insn::Store8 { base, disp, src8 } => format!("store8 base={base} disp={disp} src={src8}"),
        Insn::Mov64 { dst, src } => format!("mov64 dst={dst} src={src}"),
        Insn::Add64 { dst, src } => format!("add64 dst={dst} src={src}"),
        Insn::Mov64Imm32 { reg, imm } => format!("mov64imm32 reg={reg} imm={imm}"),
        Insn::Mov32 { dst, src } => format!("mov32 dst={dst} src={src}"),
        Insn::Sub32 { dst, src } => format!("sub32 dst={dst} src={src}"),
        Insn::Sub64 { dst, src } => format!("sub64 dst={dst} src={src}"),
        Insn::Cmp32 { left, right } => format!("cmp32 left={left} right={right}"),
        Insn::Test32 { a, b } => format!("test32 a={a} b={b}"),
        Insn::Neg32 { reg } => format!("neg32 reg={reg}"),
        Insn::Not32 { reg } => format!("not32 reg={reg}"),
        Insn::And32Imm { reg, imm } => format!("and32imm reg={reg} imm={imm}"),
        Insn::Shr64 { reg, imm } => format!("shr64 reg={reg} imm={imm}"),
        Insn::Mov32Imm { reg, imm } => format!("mov32imm reg={reg} imm={imm}"),
        Insn::Cmov32 {
            condition,
            dst,
            src,
        } => {
            format!("cmov32 condition={condition:?} dst={dst} src={src}")
        }
        other => format!("other {other:?}"),
    }
}

fn hexbytes(text: &str) -> Result<Vec<u8>, String> {
    if text.len() % 2 != 0 {
        return Err(format!("odd-length hex input {text:?}"));
    }
    (0..text.len())
        .step_by(2)
        .map(|at| {
            u8::from_str_radix(&text[at..at + 2], 16)
                .map_err(|e| format!("malformed hex byte at {at}: {e}"))
        })
        .collect()
}

/// Mode lines are a letter followed by whitespace: `d 31c0` decodes.
/// Bare hex input never contains whitespace, so a leading byte like `c3`
/// (ret) or `a3..` is data — the single-character prefix test once ate
/// those bytes as a mode selector and panicked slicing the odd remainder.
fn mode<'a>(line: &'a str, letter: char) -> Option<&'a str> {
    let rest = line.strip_prefix(letter)?;
    if rest.starts_with(char::is_whitespace) {
        Some(rest.trim())
    } else {
        None
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() > 1 {
        let forms_text = std::fs::read_to_string(&args[1]).expect("forms file");
        let forms: Vec<String> = forms_text
            .lines()
            .map(|l| l.trim().to_string())
            .filter(|l| !l.is_empty())
            .collect();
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
        if let Some(rest) = mode(trimmed, 'n') {
            let Ok(bytes) = hexbytes(rest) else {
                writeln!(out, "err malformed hex").unwrap();
                continue;
            };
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
        if let Some(rest) = mode(trimmed, 'a') {
            let Ok(bytes) = hexbytes(rest) else {
                writeln!(out, "err malformed hex").unwrap();
                continue;
            };
            match decode_all(&bytes) {
                Ok(placed) => writeln!(out, "all count={}", placed.len()).unwrap(),
                Err(err) => writeln!(out, "err {err:?}").unwrap(),
            }
            continue;
        }
        if let Some(rest) = mode(trimmed, 'd') {
            let Ok(bytes) = hexbytes(rest) else {
                writeln!(out, "err malformed hex").unwrap();
                continue;
            };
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
        if let Some(rest) = mode(trimmed, 'c') {
            let Ok(bytes) = hexbytes(rest) else {
                writeln!(out, "err malformed hex").unwrap();
                continue;
            };
            match decode_all(&bytes) {
                Ok(placed) => {
                    let total = placed
                        .iter()
                        .map(|p| p.offset + p.length)
                        .max()
                        .unwrap_or(0);
                    match build_cfg(&placed, total) {
                        Ok(cfg) => {
                            writeln!(
                                out,
                                "cfg blocks={} loops={}",
                                cfg.blocks.len(),
                                cfg.loops.len()
                            )
                            .unwrap();
                            for natural in &cfg.loops {
                                writeln!(
                                    out,
                                    "loop head={} headoff={} latch={} latchoff={}",
                                    natural.head,
                                    cfg.blocks[natural.head].start,
                                    natural.latch,
                                    cfg.blocks[natural.latch].start
                                )
                                .unwrap();
                            }
                        }
                        Err(err) => writeln!(out, "cfgerr {err}").unwrap(),
                    }
                }
                Err(err) => writeln!(out, "err {err:?}").unwrap(),
            }
            continue;
        }
        let Ok(bytes) = hexbytes(trimmed) else {
            writeln!(out, "err malformed hex").unwrap();
            continue;
        };
        match decode_one(0, &bytes) {
            Ok((insn, len)) => writeln!(out, "ok len={len} {}", shape(&insn)).unwrap(),
            Err(_) => writeln!(out, "unsupported").unwrap(),
        }
    }
}
