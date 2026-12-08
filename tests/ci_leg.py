#!/usr/bin/env python3
"""Matrix-leg driver for CI.

Each matrix leg groups several acceptance harnesses that used to run as
separate jobs.  The harnesses are independent (each writes only to its
own --out directory), so the driver runs them concurrently inside the
leg: the leg's wall time is the slowest member, not the sum, while the
checkout / toolchain / artifact-download setup cost is paid once per
leg instead of once per harness.

Usage: python3 tests/ci_leg.py <leg-name>
Exit status is nonzero if any member harness fails; all members always
run to completion so one failure never hides the others.
"""

import shutil
import subprocess
import sys
import threading
from pathlib import Path

# Exact harness commands, preserved verbatim from the individual jobs
# this driver replaces.  Each entry is one shell command line.
def harness(outdir, script, pre="", post=""):
    return (
        f'python3 tests/{script} {pre}--tool target/release/amber-machine '
        f'--prover target/release/amber-prover --node "$(command -v node)" '
        f'--out {outdir}{post}'
    )


ROWS2 = [
    "paeth-avg", "paeth-paeth", "paeth-up", "paeth-sub",
    "up-paeth", "up-avg", "up-sub",
    "sub-paeth", "sub-avg", "sub-sub", "sub-up",
    "avg-paeth", "avg-avg", "avg-sub", "avg-up",
]


def rows2(name):
    script = name.replace("-", "_") + "_rows2_stream.py"
    return harness(f"target/{name}-rows2-stream-linux", script)


LEGS = {
    "core": [
        harness("target/p0-linux", "p0.py"),
        harness("target/header-parse-linux", "header_parse.py"),
        harness("target/compose-demo-linux", "compose_demo.py"),
        harness("target/attestation", "attestation.py"),
    ],
    "byte-family": [
        harness("target/byte-sum-linux", "byte_sum.py"),
        harness("target/byte-sum-inductive-linux", "byte_sum_inductive.py"),
        harness("target/copy-disjoint-inductive-linux", "copy_disjoint_inductive.py"),
        harness("target/copy2-acceptance-linux", "copy2_acceptance.py"),
        harness("target/certgen-custom-linux", "certgen_custom.py"),
    ],
    "rows2-a": [rows2(n) for n in ROWS2[0:4]],
    "rows2-b": [rows2(n) for n in ROWS2[4:8]],
    "rows2-c": [rows2(n) for n in ROWS2[8:12]],
    "rows2-d": [rows2(n) for n in ROWS2[12:15]]
    + [harness("target/filter2-rows2-stream-linux", "filter2_rows2_stream.py")],
    "filters": [
        harness("target/filter0-stream-linux", "filter0_stream.py"),
        harness("target/filter1-stream-linux", "filter1_stream.py"),
        harness("target/filter3-stream-linux", "filter3_stream.py"),
    ],
    "streams-a": [
        harness("target/zlib-stored-stream-linux", "zlib_stored_stream.py"),
        harness("target/up-span-stream-linux", "up_span_stream.py"),
        harness("target/avg-span-stream-linux", "avg_span_stream.py"),
    ],
    "streams-b": [
        harness("target/png-idat-stream-linux", "png_idat_stream.py"),
        harness("target/png-zlib-stream-linux", "png_zlib_stream.py"),
    ],
    "components-a": [
        harness("target/p3-sub-linux", "p3_sub.py"),
        harness("target/zlib-stored-linux", "zlib_stored.py"),
        harness("target/wasi-stdout", "wasi_stdout.py"),
    ],
    "components-b": [
        harness("target/png-idat-linux", "png_idat.py"),
        harness("target/png-zlib-linux", "png_zlib.py"),
    ],
    "parts": [
        harness("target/p1-parts-linux", "p1_parts.py"),
        harness("target/p2-parts-linux", "p1_parts.py", pre="--simd "),
        harness("target/p1-stream", "p1_stream.py"),
    ],
}


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in LEGS:
        print(f"usage: ci_leg.py <one of: {', '.join(sorted(LEGS))}>", file=sys.stderr)
        return 2
    leg = sys.argv[1]
    commands = LEGS[leg]

    # Run the members concurrently.  Output is line-buffered with the
    # harness index prefixed so concurrent logs stay decipherable.
    procs = []
    locks = []

    def stream(idx, pipe):
        for line in iter(pipe.readline, ""):
            sys.stdout.write(f"[{leg}:{idx}] {line}")
            sys.stdout.flush()

    for idx, cmd in enumerate(commands):
        proc = subprocess.Popen(
            cmd, shell=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True, encoding="utf-8",
            errors="replace",
        )
        t = threading.Thread(target=stream, args=(idx, proc.stdout), daemon=True)
        t.start()
        procs.append(proc)
        locks.append(t)

    failures = []
    for idx, proc in enumerate(procs):
        proc.wait()
        if proc.returncode != 0:
            failures.append((idx, proc.returncode, commands[idx]))
    for t in locks:
        t.join(timeout=10)

    # Collect every member's output directory under one results root so
    # the workflow can upload a single artifact path per leg.
    results = Path("target/leg-results")
    for cmd in commands:
        marker = "--out "
        if marker in cmd:
            out = cmd.split(marker, 1)[1].split()[0]
            src = Path(out)
            if src.is_dir():
                dst = results / Path(out).name
                if dst.exists():
                    shutil.rmtree(dst)
                shutil.copytree(src, dst)

    if failures:
        for idx, code, cmd in failures:
            print(f"FAIL[{leg}:{idx}] exit {code}: {cmd[:120]}", file=sys.stderr)
        return 1
    print(f"leg {leg}: all {len(commands)} harnesses passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
