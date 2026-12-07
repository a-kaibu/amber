"""Stage 3 acceptance harness for byte_sum: the first artifact verified by a
single inductive proof covering every length, with solver-less certificate
audit and a three-way execution comparison at the boundary lengths —

    0, 1, 15, 16, 17, 63, 64, 65, 4095, 4096, 4097, and 1 MiB

The three legs, compared case by case:

  1. the real engine executing the final ELF artifact (Linux hosts only),
  2. concrete execution of the instruction model (`amber-machine exec-body`),
     which is independent of the bounded engine's fixed-capacity arrays,
  3. an independent Python oracle transcribing the specification semantics.

The audit leg runs the committed certificate against the real artifact bytes
through `amber-machine audit-cert` — fully solver-less — and the negative leg
checks that a single corrupted artifact byte invalidates the certificate
binding rather than merely failing to verify.
"""
import json
import platform
import random
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, cli, execute
from harness_common import parse_args, build_targets, layout_for

EXAMPLES = ROOT / "examples"
SOURCE = EXAMPLES / "byte-sum.amber"
LOCK = EXAMPLES / "byte-sum-contract-set.json"
CERTIFICATE = EXAMPLES / "byte-sum-certificate.json"

LENGTHS = [0, 1, 15, 16, 17, 63, 64, 65, 4095, 4096, 4097, 1024 * 1024]


def oracle(data):
    total = sum(data) % (1 << 32)
    return [(total >> (8 * i)) & 0xFF for i in range(4)]


def extract_body(elf_bytes, layout_file, entry):
    layout = json.loads(Path(layout_file).read_bytes())
    start, end = layout["entries"][entry]
    return elf_bytes[start:end]


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    tool = Path(args.tool).resolve()

    artifacts = build_targets(args.tool, SOURCE, out, "amber-byte-sum")
    elf = artifacts["x86-64-linux"]
    elf_layout = layout_for(out, elf)

    # --- Audit leg: solver-less certificate check of the real artifact. ---
    elf_bytes = elf.read_bytes()
    body = extract_body(elf_bytes, elf_layout, "byte_sum")
    body_file = out / "byte-sum-body.bin"
    body_file.write_bytes(body)
    audit = cli(tool, "audit-cert", body_file, LOCK, CERTIFICATE)
    assert audit["detail"]["verdict"] == "Verified", audit
    print(f"certificate audit: verified solver-less ({len(body)} artifact bytes)")

    # --- Negative leg: a single corrupted byte invalidates the binding. ---
    corrupt = bytearray(body)
    corrupt[-2] ^= 0xFF
    corrupt_file = out / "byte-sum-body-corrupt.bin"
    corrupt_file.write_bytes(bytes(corrupt))
    negative = cli(tool, "audit-cert", corrupt_file, LOCK, CERTIFICATE)
    assert negative["detail"]["verdict"] == "InvalidCertificate", negative
    print("negative audit: one corrupted artifact byte is invalid_certificate")

    # --- Three-way execution comparison at the boundary lengths. ---
    rng = random.Random(20261208)
    cases = []
    for length in LENGTHS:
        data = list(rng.randbytes(length))
        cases.append({"len": length, "data": data})

    model_outputs = []
    input_file = out / "exec-input.json"
    for case in cases:
        payload = {
            "len": case["len"],
            "source": case["data"],
            "prior_output": [0x93] * 64,
            "src": 65536,
            "dst": 0,
        }
        input_file.write_text(json.dumps(payload), encoding="utf-8")
        detail = cli(tool, "exec-body", body_file, input_file, timeout=300)["detail"]
        model_outputs.append(detail["output"])

    failures = 0
    for case, output in zip(cases, model_outputs):
        want = oracle(case["data"])
        if output[:4] != want:
            failures += 1
            print(f"oracle len {case['len']}: model {output[:4]} != {want}")
        if any(byte != 0x93 for byte in output[4:]):
            failures += 1
            print(f"oracle len {case['len']}: output tail not preserved")
    assert failures == 0, f"{failures} instruction-model executions disagree with the oracle"
    print(f"instruction model: {len(cases)}/{len(cases)} lengths match the oracle"
          f" (including {LENGTHS[-1] // 1024} KiB)")

    if platform.system() == "Linux":
        rows = [
            {
                "input": "custom",
                "entry": "byte_sum",
                "len": case["len"],
                "source": case["data"],
                "prior_output": [0x93] * 64,
                "src": 65536 if i % 2 else 0,
                "dst": 0 if i % 2 else 65536,
            }
            for i, case in enumerate(cases)
        ]
        inputs_file = out / "linux-inputs.json"
        inputs_file.write_text(json.dumps({"cases": rows}), encoding="utf-8")
        engine_rows = json.loads(execute([
            sys.executable, str(ROOT / "tests" / "linux-runner.py"),
            str(elf), str(elf_layout), str(inputs_file),
        ], timeout=300))
        bad = 0
        for case, row, model_output in zip(cases, engine_rows, model_outputs):
            if row["output"] != model_output:
                bad += 1
                print(f"linux len {case['len']}: engine != instruction model")
            if row["output"][:4] != oracle(case["data"]):
                bad += 1
                print(f"linux len {case['len']}: engine != oracle")
        assert bad == 0, f"{bad} real-engine executions disagree"
        print(f"real engine: {len(rows)}/{len(rows)} lengths match model and oracle")
    else:
        print("real engine: skipped (linux only)")

    print("byte-sum inductive acceptance: all checks passed")


if __name__ == "__main__":
    main()
