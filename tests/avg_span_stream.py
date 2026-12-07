"""Acceptance harness for the avg-span-stream custom package.
Pipeline stages are shared in harness_common; what lives here is the
algorithm-specific corpus extraction, the independent oracle
transcription, and the mutation selection.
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
SOURCE = EXAMPLES / "avg-span-stream.amber"
LOCK = EXAMPLES / "avg-span-stream-contract-set.json"
CORPUS = EXAMPLES / "avg-span-stream-corpus.json"


def oracle(case):
    length = int(case["len"])
    source = bytes(case["data"])
    previous = bytes(case["previous"])
    out = bytearray(64)
    for at in range(length):
        left = out[at - 1] if at else 0
        half = (left + previous[at]) >> 1
        out[at] = (source[at] + half) & 255
    return bytes(out)


def mutate(data):
    at = data.find(bytes([0x41, 0x01, 0x76]))  # i32.const 1 ; i32.shr_u
    assert at >= 0, "mutation immediate not found in wasm artifact"
    data[at + 1] = 0x02


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    artifacts = build_targets(args.tool, SOURCE, out, "amber-avg-span-stream")
    verify_targets(args.tool, args.prover, LOCK, artifacts, out, timeout=600)

    corpus = json.loads(CORPUS.read_bytes())
    cases = [
        {
            "len": case["len"],
            "data": list(bytes.fromhex(case["source"])),
            "previous": list(bytes.fromhex(case["previous"])),
        }
        for case in corpus["custom"]["avg_span_stream"]["cases"]
    ]

    model_inputs = []
    for case in cases:
        source = list(case["data"]) + [0] * (64 - len(case["data"]))
        model_inputs.append({
            "input": "custom", "entry": "avg_span_stream", "len": case["len"],
            "source": source, "previous": case["previous"], "prior_output": [0x93] * 64,
        })
    model_outputs = run_models(args.tool, LOCK, artifacts, out, model_inputs)

    runner_cases = []
    for i, case in enumerate(cases):
        source = list(case["data"]) + [0] * (64 - len(case["data"]))
        runner_cases.append({
            "input": "custom", "entry": "avg_span_stream", "len": case["len"],
            "src": 1024, "dst": 0, "prev": 2048, "source": source,
            "previous": case["previous"],
            "prior_output": [0x93] * 64, "expected_output": model_outputs[i],
        })
    results = run_wasm_engine(args.node, artifacts["wasm32-core"], runner_cases, out)

    failures = 0
    for i, (result, case) in enumerate(zip(results, cases)):
        want = oracle(case)
        if result["output"][:64] != list(want[:case["len"]]) + [0x93] * (64 - case["len"]):
            failures += 1
            print(f"oracle case {i}: got {result['output'][:20]} want {list(want[:8])}")
        if result["output"] != model_outputs[i]:
            failures += 1
            print(f"model case {i}: engine != model")
    assert failures == 0, f"{failures} execution cases disagree"
    print(f"wasm execution: {len(results)}/{len(results)} cases match model and oracle")

    write_receipts(args.node, artifacts, LOCK, CORPUS, len(cases), out)

    linux_rows = []
    for i, case in enumerate(cases):
        linux_rows.append({
            "input": "custom", "entry": "avg_span_stream", "len": case["len"],
            "source": list(case["data"]), "previous": case["previous"],
            "prior_output": [0x93] * 64,
            "src": 65536 if i % 2 else 0, "dst": 0 if i % 2 else 65536,
            "prev": 131072,
        })
    run_linux_engine(None, artifacts, linux_rows, model_outputs, LOCK, CORPUS, out)

    run_gate(args.tool, out, LOCK, CORPUS)
    run_mutation_test(
        args.tool, args.prover, args.node, LOCK, artifacts, out,
        "avg-span-stream-shr2.wasm", mutate,
    )
    print("avg-span-stream acceptance: all checks passed")


if __name__ == "__main__":
    main()
