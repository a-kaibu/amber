"""Acceptance harness for the compose-demo package: two independent custom
entries (byte_sum and byte_xor) composed in one small program.  A single
verification pass covers both entries under one contract set, and the
execution stage pipelines every corpus input through both verified
artifacts in sequence — the additive checksum and the xor checksum of the
same bytes — demonstrating program-level composition of custom entries
without any custom-to-custom call machinery.  Pipeline stages are shared
in harness_common; what lives here is the composition orchestration, the
independent oracle transcriptions, and the mutation selection.
"""
import json
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT
from harness_common import (
    parse_args, build_targets, verify_targets, run_models, run_wasm_engine,
    write_receipts, run_linux_engine, run_gate, run_mutation_test,
)
EXAMPLES = ROOT / "examples"
SOURCE = EXAMPLES / "compose-demo.amber"
LOCK = EXAMPLES / "compose-demo-contract-set.json"
CORPUS = EXAMPLES / "compose-demo-corpus.json"
ENTRIES = ["byte_sum", "byte_xor"]


def oracle_sum(data):
    """byte_sum spec semantics in independent Python: little-endian 32-bit
    byte sum, bytes 4..64 preserve."""
    total = sum(data)
    return [(total >> (8 * i)) & 0xFF for i in range(4)]


def oracle_xor(data):
    """byte_xor spec semantics in independent Python: the xor fold of all
    input bytes, bytes 1..64 preserve."""
    value = 0
    for byte in data:
        value ^= byte
    return [value]


def mutate(data):
    at = data.find(bytes([0x41, 0x08, 0x76]))  # i32.const 8 ; i32.shr_u
    assert at >= 0, "shift immediate not found in wasm artifact"
    data[at + 1] = 0x09


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    artifacts = build_targets(args.tool, SOURCE, out, "amber-compose-demo")
    verify_targets(args.tool, args.prover, LOCK, artifacts, out)

    corpus = json.loads(CORPUS.read_bytes())
    cases = [
        {"input": list(bytes.fromhex(case["source"])[: case["len"]])}
        for case in corpus["custom"]["byte_sum"]["cases"]
    ]

    # Composition: every input flows through both entries of the program in
    # sequence, inside a single acceptance run against one contract set.
    model_inputs = []
    for case in cases:
        source = list(case["input"]) + [0] * (64 - len(case["input"]))
        for entry in ENTRIES:
            model_inputs.append({
                "input": "custom", "entry": entry, "len": len(case["input"]),
                "source": source, "prior_output": [0x93] * 64,
            })
    model_outputs = run_models(args.tool, LOCK, artifacts, out, model_inputs)

    runner_cases = []
    for i, case in enumerate(cases):
        source = list(case["input"]) + [0] * (64 - len(case["input"]))
        for slot, entry in enumerate(ENTRIES):
            runner_cases.append({
                "input": "custom", "entry": entry, "len": len(case["input"]),
                "src": 1024, "dst": 0, "source": source,
                "prior_output": [0x93] * 64,
                "expected_output": model_outputs[i * len(ENTRIES) + slot],
            })
    results = run_wasm_engine(args.node, artifacts["wasm32-core"], runner_cases, out)

    oracles = {"byte_sum": oracle_sum, "byte_xor": oracle_xor}
    widths = {"byte_sum": 4, "byte_xor": 1}
    failures = 0
    for i, case in enumerate(cases):
        for slot, entry in enumerate(ENTRIES):
            result = results[i * len(ENTRIES) + slot]
            want = oracles[entry](case["input"])
            width = widths[entry]
            if result["output"][:width] != want or not all(
                byte == 0x93 for byte in result["output"][width:]
            ):
                failures += 1
                print(f"oracle case {i}/{entry}: got {result['output'][:width]} want {want}")
            if result["output"] != model_outputs[i * len(ENTRIES) + slot]:
                failures += 1
                print(f"model case {i}/{entry}: engine != model")
    assert failures == 0, f"{failures} execution cases disagree"
    print(f"wasm execution: {len(results)}/{len(results)} composed cases match model and oracle")

    write_receipts(args.node, artifacts, LOCK, CORPUS, len(cases) * len(ENTRIES), out)

    linux_rows = []
    for i, case in enumerate(cases):
        for entry in ENTRIES:
            linux_rows.append({
                "input": "custom", "entry": entry, "len": len(case["input"]),
                "source": list(case["input"]), "prior_output": [0x93] * 64,
                "src": 65536 if i % 2 else 0, "dst": 0 if i % 2 else 65536,
            })
    run_linux_engine(None, artifacts, linux_rows, model_outputs, LOCK, CORPUS, out)

    run_gate(args.tool, out, LOCK, CORPUS)
    run_mutation_test(
        args.tool, args.prover, args.node, LOCK, artifacts, out,
        "compose-demo-shift9.wasm", mutate,
    )
    print("compose-demo acceptance: all checks passed")


if __name__ == "__main__":
    main()
