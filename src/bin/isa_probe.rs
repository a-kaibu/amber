//! Bitvector-semantics conformance probe: evaluates the Sail-derived
//! instruction semantics in `isa_x86` on concrete inputs and prints result
//! plus flags in exactly the format of `tests/conformance/probe.cc`, so a
//! driver can diff the semantics against real hardware execution.
//!
//! Input lines: `<op> <width> <a-hex> <b-hex>`; output lines:
//! `<result-hex> <cf> <of> <af> <sf> <zf> <pf>`.  Undefined flag bits are
//! evaluated with their undefined-input set to zero; the conformance
//! driver compares only the flag positions x86 defines for each operation.

use amber_machine_poc::bv::Bvx;
use amber_machine_poc::isa_x86;
use std::collections::HashMap;
use std::io::{BufRead, Write};

fn main() {
    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    for line in stdin.lock().lines() {
        let line = line.expect("read");
        if line.is_empty() {
            continue;
        }
        let mut parts = line.split_whitespace();
        let op = parts.next().expect("op").to_string();
        let width: u32 = parts.next().expect("width").parse().expect("width number");
        let a_val = u64::from_str_radix(parts.next().expect("a"), 16).expect("a hex");
        let b_val = u64::from_str_radix(parts.next().expect("b"), 16).expect("b hex");

        let mut bv = Bvx::new();
        let a = bv.var("a", width);
        let b = bv.var("b", width);
        let undef = bv.var("undef", 1);
        let (result, flags) = match op.as_str() {
            "add" => {
                let r = isa_x86::add(&mut bv, width, a, b);
                (r.result, r.flags)
            }
            "sub" | "cmp" => {
                let r = isa_x86::sub(&mut bv, width, a, b);
                // cmp discards the result value; report a like the
                // hardware probe does.
                if op == "cmp" { (a, r.flags) } else { (r.result, r.flags) }
            }
            "and" | "test" => {
                let v = bv.and(a, b);
                let flags = isa_x86::logic(&mut bv, width, v, undef);
                if op == "test" { (a, flags) } else { (v, flags) }
            }
            "xor" => {
                let v = bv.xor(a, b);
                let flags = isa_x86::logic(&mut bv, width, v, undef);
                (v, flags)
            }
            "inc" => {
                let cf_in = bv.var("cf_in", 1);
                let r = isa_x86::inc(&mut bv, width, a, cf_in);
                (r.result, r.flags)
            }
            "dec" => {
                let cf_in = bv.var("cf_in", 1);
                let r = isa_x86::dec(&mut bv, width, a, cf_in);
                (r.result, r.flags)
            }
            "shr" => {
                let count = b_val as u32;
                let r = isa_x86::shr_imm(&mut bv, width, a, count, undef, undef);
                (r.result, r.flags)
            }
            other if other.starts_with("cc") => {
                let idx: u32 = other[2..].parse().expect("cc index");
                let r = isa_x86::sub(&mut bv, width, a, b);
                let bit = isa_x86::eval_cc(&mut bv, idx, &r.flags);
                // The width-1 condition bit evaluates to 0/1 exactly like
                // the setcc byte the hardware probe reports.
                (bit, r.flags)
            }
            other => {
                eprintln!("unknown op {other}");
                std::process::exit(1);
            }
        };
        let mut env: HashMap<String, u64> = HashMap::new();
        env.insert("a".to_string(), a_val);
        env.insert("b".to_string(), b_val);
        env.insert("undef".to_string(), 0);
        env.insert("cf_in".to_string(), 0);
        let rv = bv.eval(result, &env);
        let cf = bv.eval(flags.cf, &env);
        let of = bv.eval(flags.of, &env);
        let af = bv.eval(flags.af, &env);
        let sf = bv.eval(flags.sf, &env);
        let zf = bv.eval(flags.zf, &env);
        let pf = bv.eval(flags.pf, &env);
        writeln!(out, "{rv:x} {cf} {of} {af} {sf} {zf} {pf}").expect("write");
    }
}
