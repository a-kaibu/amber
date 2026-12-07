"""Acceptance harness for the byte-sum custom package: the first algorithm
added to the verification pipeline without any engine edits.  The pipeline
stages — build, verify, target model execution with cross-check, receipts,
release gate, mutation refutation — are shared in harness_common; what
lives here is the algorithm-specific corpus extraction, the independent
oracle transcription, and the mutation selection.
"""
import json
import random
from pathlib import Path

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT
from harness_common import (
    parse_args, build_targets, verify_targets, run_models, run_wasm_engine,
    write_receipts, run_linux_engine, run_gate, run_mutation_test,
)

EXAMPLES = ROOT / "examples"
SOURCE = EXAMPLES / "byte-sum.amber"
LOCK = EXAMPLES / "byte-sum-contract-set.json"
CORPUS = EXAMPLES / "byte-sum-corpus.json"


def oracle(inputs):
    """Spec semantics in independent Python: output is the little-endian
    32-bit byte sum, bytes 4..64 preserve, input stays untouched."""
    out = []
    for data in inputs:
        total = sum(data)
        out.append([(total >> (8 * i)) & 0xFF for i in range(4)])
    return out


def mutate(data):
    at = data.find(bytes([0x41, 0x08, 0x76]))  # i32.const 8 ; i32.shr_u
    assert at >= 0, "shift immediate not found in wasm artifact"
    data[at + 1] = 0x09


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    artifacts = build_targets(args.tool, SOURCE, out, "amber-byte-sum")
    verify_targets(args.tool, args.prover, LOCK, artifacts, out)

    # Cases come from the independently approved corpus: explicit boundary
    # cases plus deterministic random ones.  The corpus digest is pinned in
    # the contract set, so case selection is part of the approved policy.
    corpus = json.loads(CORPUS.read_bytes())
    rng = random.Random(corpus["seed"])
    spec = corpus["custom"]["byte_sum"]
    cases = [
        {"input": list(bytes.fromhex(case["source"])[: case["len"]])}
        for case in spec["cases"]
    ]
    for _ in range(spec["random_cases"]):
        length = rng.randrange(spec["random_len_max"] + 1)
        cases.append({"input": list(rng.randbytes(length))})

    model_inputs = []
    for case in cases:
        source = list(case["input"]) + [0] * (64 - len(case["input"]))
        model_inputs.append({
            "input": "custom", "entry": "byte_sum", "len": len(case["input"]),
            "source": source, "prior_output": [0x93] * 64,
        })
    model_outputs = run_models(args.tool, LOCK, artifacts, out, model_inputs)

    runner_cases = []
    for i, case in enumerate(cases):
        source = list(case["input"]) + [0] * (64 - len(case["input"]))
        runner_cases.append({
            "input": "custom", "entry": "byte_sum", "len": len(case["input"]),
            "src": 1024, "dst": 0, "source": source,
            "prior_output": [0x93] * 64, "expected_output": model_outputs[i],
        })
    results = run_wasm_engine(args.node, artifacts["wasm32-core"], runner_cases, out)

    # Cross-check the hardware rows against both the model and an independent
    # Python transcription of the specification semantics.
    expected = oracle([c["input"] for c in cases])
    failures = 0
    for i, (result, want) in enumerate(zip(results, expected)):
        if result["output"][:4] != want or not all(
            byte == 0x93 for byte in result["output"][4:]
        ):
            failures += 1
            print(f"oracle case {i}: got {result['output'][:4]} want {want}")
        if result["output"] != model_outputs[i]:
            failures += 1
            print(f"model case {i}: engine {result['output'][:4]} != model {model_outputs[i][:4]}")
    assert failures == 0, f"{failures} execution cases disagree"
    print(f"wasm execution: {len(results)}/{len(results)} cases match model and oracle")

    write_receipts(args.node, artifacts, LOCK, CORPUS, len(cases), out)

    linux_rows = []
    for i, case in enumerate(cases):
        linux_rows.append({
            "input": "custom", "entry": "byte_sum", "len": len(case["input"]),
            "source": list(case["input"]), "prior_output": [0x93] * 64,
            "src": 65536 if i % 2 else 0, "dst": 0 if i % 2 else 65536,
        })
    run_linux_engine(None, artifacts, linux_rows, model_outputs, LOCK, CORPUS, out)

    run_gate(args.tool, out, LOCK, CORPUS)
    run_mutation_test(
        args.tool, args.prover, args.node, LOCK, artifacts, out,
        "byte-sum-shift9.wasm", mutate,
    )
    print("byte-sum acceptance: all checks passed")


if __name__ == "__main__":
    main()
