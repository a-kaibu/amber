"""Stage 3 acceptance harness for copy2_chunked: the first compositionally
verified entry — a straight-line caller copying 64 bytes as two fixed
32-byte chunks through a real linked call to an independently verified
copy callee.

The shape differs from the inductive harnesses because the entry is
loop-free and fixed-length: the certificate chain (nested callee
certificate, effects derived from the callee's own contract) replaces
the single-entry certificate, the artifact under audit is the whole
contiguous text, and the execution comparison runs at the single
contract length 64.
"""
import json
import platform
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, cli, execute
from harness_common import parse_args, layout_for

EXAMPLES = ROOT / "examples"
LENGTH = 64
SLACK = 16


def oracle_output(data, size):
    """The 64 input bytes copied verbatim; the slack tail preserved."""
    return list(data) + [0x93] * (size - len(data))


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    tool = Path(args.tool).resolve()

    elf = out / "copy2-chunked.elf"
    report = cli(tool, "build", str(EXAMPLES / "copy2-chunked.amber"), "x86-64-linux", str(elf), timeout=60)
    assert report["proof"] == "unknown", f"build failed: {report}"
    elf_layout = layout_for(out, elf)

    # The artifact under audit is the whole contiguous text covering both
    # entries — call displacements are layout-fixed, so caller bytes alone
    # are not a meaningful audit target.
    layout = json.loads(Path(elf_layout).read_bytes())
    entries = layout["entries"]
    elf_bytes = elf.read_bytes()
    start = min(s for s, _ in entries.values())
    end = max(e for _, e in entries.values())
    text = elf_bytes[start:end]
    text_file = out / "copy2-text.bin"
    text_file.write_bytes(text)

    # --- Audit leg: solver-less chained certificate check. ---
    audit = cli(
        tool, "audit-cert", text_file,
        EXAMPLES / "copy2-chunked-audit-contract.cbor",
        EXAMPLES / "copy2-chunked-certificate.cbor",
    )
    assert audit["detail"]["verdict"] == "Verified", audit
    print(f"certificate audit: chained composition verified ({len(text)} text bytes, 2 entries)")

    # --- Negative legs: corruption at either end must invalidate. ---
    corrupt = bytearray(text)
    corrupt[-2] ^= 0xFF  # inside the callee body
    corrupt_file = out / "copy2-text-corrupt.bin"
    corrupt_file.write_bytes(bytes(corrupt))
    negative = cli(
        tool, "audit-cert", corrupt_file,
        EXAMPLES / "copy2-chunked-audit-contract.cbor",
        EXAMPLES / "copy2-chunked-certificate.cbor",
    )
    assert negative["detail"]["verdict"] == "InvalidCertificate", negative
    print("negative audit: one corrupted callee byte is invalid_certificate")

    # --- Execution comparison at the contract length. ---
    rng = random.Random(20261209)
    cases = [{"len": LENGTH, "data": list(rng.randbytes(LENGTH))} for _ in range(4)]
    size = LENGTH + SLACK

    model_outputs = []
    input_file = out / "exec-input.json"
    for case in cases:
        payload = {
            "len": case["len"],
            "source": case["data"],
            "prior_output": [0x93] * size,
            "src": 3 * 1024 * 1024,
            "dst": 0,
        }
        input_file.write_text(json.dumps(payload), encoding="utf-8")
        detail = cli(tool, "exec-body", text_file, input_file, timeout=300)["detail"]
        model_outputs.append(detail["output"])

    assert len(model_outputs) == len(cases)
    failures = 0
    for case, output in zip(cases, model_outputs):
        want = oracle_output(case["data"], size)
        if output != want:
            failures += 1
            print("oracle: model output != oracle")
    assert failures == 0, f"{failures} instruction-model executions disagree with the oracle"
    print(f"instruction model: {len(cases)}/{len(cases)} executions match the oracle")

    if platform.system() == "Linux":
        rows = [
            {
                "input": "custom",
                "entry": "copy2_chunked",
                "len": case["len"],
                "source": case["data"],
                "prior_output": [0x93] * size,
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
            want = oracle_output(case["data"], size)
            if row["output"] != model_output:
                bad += 1
                print("linux: engine != instruction model")
            if row["output"] != want:
                bad += 1
                print("linux: engine != oracle")
        assert bad == 0, f"{bad} real-engine executions disagree"
        print(f"real engine: {len(rows)}/{len(rows)} execution x placement pairs match model and oracle")
    else:
        print("real engine: skipped (linux only)")
    print("copy2_chunked compositional acceptance: all checks passed")


if __name__ == "__main__":
    main()
