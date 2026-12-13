#!/usr/bin/env python3
"""Matrix-leg driver for CI.

Each matrix leg groups several acceptance harnesses that used to run as
separate jobs.  The harnesses are independent (each writes only to its
own --out directory), so the driver runs them concurrently inside the
leg: the leg's wall time is the slowest member, not the sum, while the
checkout / toolchain / artifact-download setup cost is paid once per
leg instead of once per harness.

Harnesses write directly into ``target/leg-results/<name>`` — the upload
artifact path — so completed results survive even when a slower sibling
is still running or the job times out.  Per-harness logs go to
``target/leg-logs`` instead of the output directories, because some
harnesses delete and recreate their own output directory.

Usage: python3 tests/ci_leg.py <leg-name>
Exit status is nonzero if any member harness fails; all members always
run to completion so one failure never hides the others.
"""

import json
import os
import shutil
import subprocess
import sys
import threading
import time
from pathlib import Path

NODE = shutil.which("node") or "node"
TOOL = "target/release/amber-machine"
PROVER = "target/release/amber-prover"
RESULTS = Path("target/leg-results")
LOGS = Path("target/leg-logs")


def harness(out_name, script, node=True, pre=None):
    """One harness invocation as an argv list - never a shell string.

    attestation.py parses only --tool/--prover/--out, so the node flag is
    per-harness: passing it uniformly was the core-leg failure.
    """
    argv = [sys.executable, f"tests/{script}"]
    if pre:
        argv += pre
    argv += ["--tool", TOOL, "--prover", PROVER]
    if node:
        argv += ["--node", NODE]
    argv += ["--out", str(RESULTS / out_name)]
    return argv


def rows2(name):
    script = name.replace("-", "_") + "_rows2_stream.py"
    return harness(f"{name}-rows2-stream-linux", script)


LEGS = {
    "core": [
        harness("p0-linux", "p0.py"),
        harness("header-parse-linux", "header_parse.py"),
        harness("compose-demo-linux", "compose_demo.py"),
        harness("attestation", "attestation.py", node=False),
    ],
    "byte-family": [
        harness("byte-sum-linux", "byte_sum.py"),
        harness("byte-sum-inductive-linux", "byte_sum_inductive.py"),
        harness("copy-disjoint-inductive-linux", "copy_disjoint_inductive.py"),
        harness("copy2-acceptance-linux", "copy2_acceptance.py"),
        harness("certgen-custom-linux", "certgen_custom.py"),
        harness("sum32-bounded-linux", "sum32_bounded.py"),
        harness("coreir-poc-linux", "coreir_poc.py"),
        harness("crc32-certgen-linux", "crc32_certgen.py"),
        harness("rowsum-certgen-linux", "rowsum_certgen.py"),
        harness("up-filter-certgen-linux", "up_filter_certgen.py"),
        harness("sub-filter-certgen-linux", "sub_filter_certgen.py"),
        harness("sub4-filter-certgen-linux", "sub4_filter_certgen.py"),
        harness("avg-filter-certgen-linux", "avg_filter_certgen.py"),
        harness("twoloop-certgen-linux", "twoloop_certgen.py"),
        harness("filter2-certgen-linux", "filter2_certgen.py"),
        harness("workspace-custom-linux", "workspace_custom.py"),
    ],
    "rows2-a": [rows2(n) for n in
                ("paeth-avg", "paeth-paeth", "paeth-up", "paeth-sub")],
    "rows2-b": [rows2(n) for n in
                ("up-paeth", "up-avg", "up-sub", "sub-paeth")],
    "rows2-c": [rows2(n) for n in
                ("sub-avg", "sub-sub", "sub-up", "avg-paeth")],
    "rows2-d": [rows2(n) for n in ("avg-avg", "avg-sub", "avg-up")]
    + [harness("filter2-rows2-stream-linux", "filter2_rows2_stream.py")],
    "filters": [
        harness("filter0-stream-linux", "filter0_stream.py"),
        harness("filter1-stream-linux", "filter1_stream.py"),
        harness("filter3-stream-linux", "filter3_stream.py"),
    ],
    "streams-a": [
        harness("zlib-stored-stream-linux", "zlib_stored_stream.py"),
        harness("up-span-stream-linux", "up_span_stream.py"),
        harness("avg-span-stream-linux", "avg_span_stream.py"),
    ],
    "streams-b": [
        harness("png-idat-stream-linux", "png_idat_stream.py"),
        harness("png-zlib-stream-linux", "png_zlib_stream.py"),
    ],
    "components-a": [
        harness("p3-sub-linux", "p3_sub.py"),
        harness("zlib-stored-linux", "zlib_stored.py"),
        harness("wasi-stdout", "wasi_stdout.py"),
    ],
    "components-b": [
        harness("png-idat-linux", "png_idat.py"),
    ],
    "parts": [
        harness("p1-parts-linux", "p1_parts.py"),
        harness("p2-parts-linux", "p1_parts.py", pre=["--simd"]),
        harness("p1-stream", "p1_stream.py"),
    ],
}


def run_leg(leg, members):
    """Launch every member in parallel, stream logs, and report per-member
    exit codes and durations.  Returns the process exit code (0/1)."""
    LOGS.mkdir(parents=True, exist_ok=True)
    RESULTS.mkdir(parents=True, exist_ok=True)

    def stream(idx, pipe, log_file):
        # line-buffered: a killed harness must not lose its buffered tail.
        with open(log_file, "w", encoding="utf-8", errors="replace", buffering=1) as log:
            for line in iter(pipe.readline, ""):
                log.write(line)
                sys.stdout.write(f"[{leg}:{idx}] {line}")
                sys.stdout.flush()

    env = dict(os.environ)
    env["PYTHONUNBUFFERED"] = "1"
    procs = []
    threads = []
    started = []
    finished = [None] * len(members)

    for idx, argv in enumerate(members):
        log_file = LOGS / f"{leg}-{idx}.log"
        proc = subprocess.Popen(
            argv, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True, encoding="utf-8",
            errors="replace", env=env,
        )
        t = threading.Thread(target=stream, args=(idx, proc.stdout, log_file), daemon=True)
        t.start()
        procs.append(proc)
        threads.append(t)
        started.append(time.monotonic())

    # one waiter per process: the completion time is recorded when the
    # process itself exits, not when an earlier sibling finishes waiting.
    def waiter(idx, proc):
        proc.wait()
        finished[idx] = time.monotonic()

    waiters = []
    for idx, proc in enumerate(procs):
        w = threading.Thread(target=waiter, args=(idx, proc), daemon=True)
        w.start()
        waiters.append(w)
    for w in waiters:
        w.join()

    summary = []
    failures = []
    for idx, proc in enumerate(procs):
        duration = finished[idx] - started[idx]
        entry = {
            "index": idx,
            "argv": members[idx],
            "exit": proc.returncode,
            "seconds": round(duration, 1),
        }
        summary.append(entry)
        if proc.returncode != 0:
            failures.append(entry)
    for t in threads:
        t.join(timeout=10)

    (LOGS / f"{leg}-summary.json").write_text(
        json.dumps({"leg": leg, "members": summary}, indent=1) + "\n",
        encoding="utf-8",
    )

    if failures:
        for entry in failures:
            print(
                f"FAIL[{leg}:{entry['index']}] exit {entry['exit']}: "
                f"{' '.join(entry['argv'])[:120]}",
                file=sys.stderr,
            )
        return 1
    print(f"leg {leg}: all {len(members)} harnesses passed")
    return 0


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in LEGS:
        print(f"usage: ci_leg.py <one of: {', '.join(sorted(LEGS))}>", file=sys.stderr)
        return 2
    return run_leg(sys.argv[1], LEGS[sys.argv[1]])


if __name__ == "__main__":
    sys.exit(main())
