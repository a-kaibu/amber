#!/usr/bin/env python3
"""Conformance validation: the Sail-derived bitvector semantics in
src/isa_x86.rs against real x86-64 hardware execution.

Generates boundary and randomized operand vectors, runs each through both
the hardware probe (tests/conformance/probe.cc compiled with the host C++
compiler) and the semantics probe (src/bin/isa_probe.rs), and compares
exactly the result and the flag positions x86 defines for each operation:

- add/sub/cmp: all six status flags are defined
- inc/dec: CF is preserved (not written), so the five others are compared
- and/xor/test: AF is undefined per the SDM, the other five are compared
- shr: AF undefined; OF defined only at count one; CF/SF/ZF/PF defined

Usage: isa_conformance.py --cxx <g++> --isa-probe <binary> --out <dir>
Exits nonzero with a precise report on the first class of mismatch.
"""

import argparse
import random
import subprocess
import sys
import tempfile
from pathlib import Path

OPS_BINARY = ["add", "sub", "cmp", "and", "xor", "test"]
OPS_UNARY = ["inc", "dec"]

# Flag column order in probe output: cf of af sf zf pf
# Which columns are defined per operation (shift special-cased below).
DEFINED = {
    "add": [0, 1, 2, 3, 4, 5],
    "sub": [0, 1, 2, 3, 4, 5],
    "cmp": [0, 1, 2, 3, 4, 5],
    "inc": [1, 2, 3, 4, 5],  # CF preserved
    "dec": [1, 2, 3, 4, 5],  # CF preserved
    "and": [0, 1, 3, 4, 5],  # AF undefined
    "xor": [0, 1, 3, 4, 5],  # AF undefined
    "test": [0, 1, 3, 4, 5],  # AF undefined
}

FLAG_NAMES = ["cf", "of", "af", "sf", "zf", "pf"]


def shr_defined(count: int) -> list[int]:
    # AF always undefined; OF defined only at count one.
    cols = [0, 3, 4, 5]
    if count == 1:
        cols.insert(1, 1)
    return cols


def edge_values(width: int) -> list[int]:
    m = (1 << width) - 1
    sign = 1 << (width - 1)
    return sorted(set([
        0, 1, 2, m, m - 1, sign, sign - 1, sign + 1,
        m >> 1, (m >> 1) + 1, 0xF, 0x10, 0xFF if width > 8 else 0,
    ]))


def vectors() -> list[str]:
    lines = []
    rng = random.Random(0xC0FFEE)
    for width in (32, 64):
        edges = edge_values(width)
        mask = (1 << width) - 1
        for op in OPS_BINARY:
            # Boundary crossings: every edge paired with a focused set.
            for a in edges:
                for b in edges:
                    lines.append(f"{op} {width} {a:x} {b:x}")
            # Randomized coverage.
            for _ in range(400):
                a = rng.getrandbits(width)
                b = rng.getrandbits(width)
                lines.append(f"{op} {width} {a:x} {b:x}")
        for op in OPS_UNARY:
            for a in edges:
                lines.append(f"{op} {width} {a:x} 0")
            for _ in range(200):
                a = rng.getrandbits(width)
                lines.append(f"{op} {width} {a:x} 0")
        # Stack ordering: push stores at the decremented rsp, pop roundtrips.
        if width == 64:
            for v in edges:
                lines.append(f"pushpop 64 {v:x} 0")
            for _ in range(60):
                lines.append(f"pushpop 64 {rng.getrandbits(64):x} 0")
        # cmov across all sixteen conditions: the result is b when the
        # condition holds and a otherwise, validating condition selection
        # end to end through real cmp/cmov pairs.
        for idx in range(16):
            for a in edges:
                for b in edges:
                    lines.append(f"cmov{idx} {width} {a:x} {b:x}")
            for _ in range(60):
                lines.append(f"cmov{idx} {width} {rng.getrandbits(width):x} {rng.getrandbits(width):x}")
        # Full-width cmov composition: the destination preload carries
        # junk upper bits, so the IA-32e zeroing of the upper half is
        # observable in both arms.  Width 64 in the case line keeps the
        # comparison unmasked; the instruction itself is the width-32 form.
        if width == 32:
            junk = [0xFFFFFFFF00000000, 0xDEADBEEF00000007, 0xFFFFFFFFFFFFFFFF, 0x8000000000000000]
            for idx in range(16):
                for a in junk:
                    for b in (0, 1, 0xFFFFFFFF, 0x12345678):
                        lines.append(f"cmovw{idx} 64 {a:x} {b:x}")
                for _ in range(24):
                    lines.append(f"cmovw{idx} 64 {rng.getrandbits(64):x} {rng.getrandbits(32):x}")
        # Memory access forms: movzx byte extension (high-bit bytes
        # distinguish zero from sign extension), little-endian store
        # byte order, partial register write merging.
        for byte in (0, 1, 0x7F, 0x80, 0xFF, 0x41):
            lines.append(f"movzx {width} {byte:x} 0")
        for _ in range(60):
            lines.append(f"movzx {width} {rng.getrandbits(8):x} 0")
        if width == 64:
            for v in edges:
                lines.append(f"store8 64 {v:x} 0")
            for _ in range(80):
                lines.append(f"store8 64 {rng.getrandbits(64):x} 0")
            wr_cases = [
                (0xDEADBEEFCAFEBABE, 0x41), (0xFFFFFFFFFFFFFFFF, 0),
                (0, 0xFF), (0x1234567890ABCDEF, 0x80),
            ]
            for old, byte in wr_cases:
                lines.append(f"wr8 64 {old:x} {byte:x}")
            for _ in range(60):
                lines.append(f"wr8 64 {rng.getrandbits(64):x} {rng.getrandbits(8):x}")
            for old, v32 in [(0xFFFFFFFFFFFFFFFF, 0), (0, 0xFFFFFFFF), (0xDEADBEEFCAFEBABE, 0x12345678)]:
                lines.append(f"wr32 64 {old:x} {v32:x}")
            for _ in range(60):
                lines.append(f"wr32 64 {rng.getrandbits(64):x} {rng.getrandbits(32):x}")
        # Condition-code evaluation across all sixteen conditions:
        # boundary operand pairs plus randoms.
        for idx in range(16):
            for a in edges:
                for b in edges:
                    lines.append(f"cc{idx} {width} {a:x} {b:x}")
            for _ in range(120):
                a = rng.getrandbits(width)
                b = rng.getrandbits(width)
                lines.append(f"cc{idx} {width} {a:x} {b:x}")
        # shr over the constrained immediate range, counts 1..width-1,
        # boundary operands plus random values.
        for count in (1, 2, 3, width - 2, width - 1, 7, 13):
            if count >= width:
                continue
            for a in edges:
                lines.append(f"shr {width} {a:x} {count:x}")
            for _ in range(60):
                a = rng.getrandbits(width)
                lines.append(f"shr {width} {a:x} {count:x}")
        del mask
    return lines


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--cxx", required=True)
    parser.add_argument("--isa-probe", required=True)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    # Build the hardware probe.
    probe_src = Path(__file__).parent / "conformance" / "probe.cc"
    probe_bin = out / "hwprobe.exe" if sys.platform == "win32" else out / "hwprobe"
    compile_cmd = [args.cxx, "-O2", "-o", str(probe_bin), str(probe_src)]
    built = subprocess.run(compile_cmd, capture_output=True, text=True)
    if built.returncode != 0:
        print("FAIL: hardware probe does not compile")
        print(built.stderr[-2000:])
        return 1

    lines = vectors()
    payload = "\n".join(lines) + "\n"

    hw = subprocess.run([str(probe_bin)], input=payload, capture_output=True, text=True)
    if hw.returncode != 0:
        print("FAIL: hardware probe execution error")
        print(hw.stderr[-2000:])
        return 1
    sem = subprocess.run([args.isa_probe], input=payload, capture_output=True, text=True)
    if sem.returncode != 0:
        print("FAIL: semantics probe execution error")
        print(sem.stderr[-2000:])
        return 1

    hw_lines = hw.stdout.strip().split("\n")
    sem_lines = sem.stdout.strip().split("\n")
    if len(hw_lines) != len(lines) or len(sem_lines) != len(lines):
        print(f"FAIL: line count mismatch inputs={len(lines)} hw={len(hw_lines)} sem={len(sem_lines)}")
        return 1

    mismatches = []
    compared = 0
    for case, hwl, seml in zip(lines, hw_lines, sem_lines):
        op, width_s, a_s, b_s = case.split()
        hw_parts = hwl.split()
        sem_parts = seml.split()
        hw_result, hw_flags = hw_parts[0], hw_parts[1:]
        sem_result, sem_flags = sem_parts[0], sem_parts[1:]
        width = int(width_s)
        # Normalize hex widths: leading zeros may differ.
        if int(hw_result, 16) & ((1 << width) - 1) != int(sem_result, 16) & ((1 << width) - 1):
            mismatches.append((case, hwl, seml, "result"))
            continue
        if op.startswith("cc") or op.startswith("cmov") or op in ("movzx", "store8", "wr8", "wr32", "pushpop"):
            cols = []  # result column carries everything; mov forms do not write flags
        elif op == "shr":
            cols = shr_defined(int(b_s, 16))
        else:
            cols = DEFINED[op]
        for col in cols:
            compared += 1
            if hw_flags[col] != sem_flags[col]:
                mismatches.append((case, hwl, seml, f"flag {FLAG_NAMES[col]}"))
                break

    if mismatches:
        print(f"FAIL: {len(mismatches)} mismatches out of {len(lines)} cases")
        for case, hwl, seml, what in mismatches[:10]:
            print(f"  {case}: hw=`{hwl}` sem=`{seml}` ({what})")
        return 1
    print(
        f"PASS: {len(lines)} cases, {compared} flag comparisons -- "
        "Sail-derived semantics match hardware exactly on every defined position"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
