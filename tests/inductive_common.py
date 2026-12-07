"""Shared Stage 3 acceptance pipeline for inductively verified entries.

The pipeline stages are uniform across entries: build the real artifact,
extract the entry body from the linked ELF, run the solver-less certificate
audit (positive and one-corrupted-byte negative), then compare three legs at
the boundary lengths — real engine (Linux), concrete execution of the
instruction model, and the independent oracle.  What stays per-entry is what
is genuinely algorithm-specific: the oracle transcription, the output buffer
sizing, and the output-tail expectation.
"""
import json
import platform
import random
import sys
from pathlib import Path

from p0 import ROOT, cli, execute
from harness_common import layout_for

LENGTHS = [0, 1, 15, 16, 17, 63, 64, 65, 4095, 4096, 4097, 1024 * 1024]


def extract_body(elf_bytes, layout_file, entry):
    layout = json.loads(Path(layout_file).read_bytes())
    start, end = layout["entries"][entry]
    return elf_bytes[start:end]


def run_acceptance(
    args,
    *,
    entry,
    package,
    source,
    lock,
    certificate,
    oracle_output,
    output_size,
):
    """oracle_output(data) -> expected list of output-region bytes (the full
    region, including preserved tail); output_size(len) -> output region
    size for a case of the given input length."""
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    tool = Path(args.tool).resolve()

    # The inductive acceptance needs the native artifact only — the compared
    # legs are the real engine, the concrete instruction model, and the
    # oracle; the wasm artifact is not one of them.
    short = package.removeprefix("amber-")
    elf = out / f"{short}.elf"
    report = cli(tool, "build", str(source), "x86-64-linux", str(elf), timeout=60)
    assert report["proof"] == "unknown", f"build failed: {report}"
    elf_layout = layout_for(out, elf)

    # --- Audit leg: solver-less certificate check of the real artifact. ---
    elf_bytes = elf.read_bytes()
    body = extract_body(elf_bytes, elf_layout, entry)
    body_file = out / f"{entry}-body.bin"
    body_file.write_bytes(body)
    audit = cli(tool, "audit-cert", body_file, lock, certificate)
    assert audit["detail"]["verdict"] == "Verified", audit
    print(f"certificate audit: verified solver-less ({len(body)} artifact bytes)")

    # --- Negative leg: a single corrupted byte invalidates the binding. ---
    corrupt = bytearray(body)
    corrupt[-2] ^= 0xFF
    corrupt_file = out / f"{entry}-body-corrupt.bin"
    corrupt_file.write_bytes(bytes(corrupt))
    negative = cli(tool, "audit-cert", corrupt_file, lock, certificate)
    assert negative["detail"]["verdict"] == "InvalidCertificate", negative
    print("negative audit: one corrupted artifact byte is invalid_certificate")

    # --- Three-way execution comparison at the boundary lengths. ---
    rng = random.Random(20261208)
    cases = [{"len": length, "data": list(rng.randbytes(length))} for length in LENGTHS]

    model_outputs = []
    input_file = out / "exec-input.json"
    for case in cases:
        # Regions must be disjoint — that is the caller precondition of the
        # contract.  The source is placed at 3 MiB so even the 1 MiB output
        # region starting at zero can never overlap it.
        payload = {
            "len": case["len"],
            "source": case["data"],
            "prior_output": [0x93] * output_size(case["len"]),
            "src": 3 * 1024 * 1024,
            "dst": 0,
        }
        input_file.write_text(json.dumps(payload), encoding="utf-8")
        detail = cli(tool, "exec-body", body_file, input_file, timeout=300)["detail"]
        model_outputs.append(detail["output"])

    # Count discipline before any zip: a truncated comparison must be a
    # harness failure, never a silent pass with fewer checks.
    assert len(model_outputs) == len(cases), (
        f"expected {len(cases)} model executions, got {len(model_outputs)}"
    )
    failures = 0
    for case, output in zip(cases, model_outputs):
        want = oracle_output(case["data"], output_size(case["len"]))
        if output != want:
            failures += 1
            print(f"oracle len {case['len']}: model output != oracle")
    assert failures == 0, f"{failures} instruction-model executions disagree with the oracle"
    print(f"instruction model: {len(cases)}/{len(cases)} lengths match the oracle"
          f" (including {LENGTHS[-1] // 1024} KiB)")

    if platform.system() == "Linux":
        # Every boundary length x both guard placements: the head-placed
        # layout exercises the exact-page-multiple capacity edge, the
        # end-placed layout the trailing-guard adjacency.
        rows = [
            {
                "input": "custom",
                "entry": entry,
                "len": case["len"],
                "source": case["data"],
                "prior_output": [0x93] * output_size(case["len"]),
                "src": placement,
                "dst": 65536 - placement,
            }
            for case in cases
            for placement in (0, 65536)
        ]
        inputs_file = out / "linux-inputs.json"
        inputs_file.write_text(json.dumps({"cases": rows}), encoding="utf-8")
        engine_rows = json.loads(execute([
            sys.executable, str(ROOT / "tests" / "linux-runner.py"),
            str(elf), str(elf_layout), str(inputs_file),
        ], timeout=600))
        assert len(engine_rows) == len(rows), (
            f"expected {len(rows)} engine executions, got {len(engine_rows)}"
        )
        bad = 0
        expanded = [case for case in cases for _ in (0, 1)]
        expanded_models = [output for output in model_outputs for _ in (0, 1)]
        for case, row, model_output in zip(expanded, engine_rows, expanded_models):
            want = oracle_output(case["data"], output_size(case["len"]))
            if row["output"] != model_output:
                bad += 1
                print(f"linux len {case['len']}: engine != instruction model")
            if row["output"] != want:
                bad += 1
                print(f"linux len {case['len']}: engine != oracle")
        assert bad == 0, f"{bad} real-engine executions disagree"
        print(f"real engine: {len(rows)}/{len(rows)} length x placement executions match model and oracle")
    else:
        print("real engine: skipped (linux only)")

    print(f"{entry} inductive acceptance: all checks passed")
