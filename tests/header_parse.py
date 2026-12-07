"""Acceptance harness for the stateful header-parse custom package.
Pipeline stages are shared in harness_common; what lives here is the
streaming scenario expansion with oracle-threaded state, the independent
oracle transcription, and the mutation selection.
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
SOURCE = EXAMPLES / "header-parse.amber"
LOCK = EXAMPLES / "header-parse-contract-set.json"
CORPUS = EXAMPLES / "header-parse-corpus.json"


MAGIC = [65, 77, 66, 82]


def oracle_step(data, state):
    """Spec semantics in independent Python: one streaming step.  State is
    [position, sum, status, type_tag, consumed]; consumed is this step's
    count, position is cumulative, status is sticky."""
    pos0, total, status_in, type_tag, _ = state
    pos = pos0
    consumed = 0
    mbad = False
    done7 = False
    chk = total
    for i, b in enumerate(data):
        pi = pos0 + i
        if status_in != 0 or pi >= 8:
            continue
        consumed += 1
        pos += 1
        if pi < 7:
            total = (total + b) & 0xFF
            chk = (chk + b) & 0xFFFFFFFF
        if pi == 4:
            type_tag = b
        if pi < 4 and b != MAGIC[pi]:
            mbad = True
        if pi == 7:
            done7 = True
            chk = (chk - b) & 0xFFFFFFFF
    if status_in != 0:
        status = status_in
    elif mbad or (done7 and chk % 256 != 0):
        status = 2
    elif done7:
        status = 1
    else:
        status = 0
    return [pos & 0xFF, total, status, type_tag, consumed]


def mutate(data):
    at = data.find(bytes([0x41, 0x08]))  # i32.const 8
    assert at >= 0, "mutation immediate not found in wasm artifact"
    data[at + 1] = 0x07


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    artifacts = build_targets(args.tool, SOURCE, out, "amber-header-parse")
    verify_targets(args.tool, args.prover, LOCK, artifacts, out, timeout=600)

    # Streaming scenarios from the approved corpus: state threads through
    # the steps of each scenario, so every step executes with the
    # caller-visible parser state produced by the previous step.
    corpus = json.loads(CORPUS.read_bytes())
    scenarios = corpus["custom"]["header_parse_step"]["scenarios"]
    steps = []
    for scenario in scenarios:
        state = [0, 0, 0, 0, 0]
        for step in scenario["steps"]:
            data = list(bytes.fromhex(step["source"])[: step["len"]])
            steps.append({"input": data, "state": list(state)})
            state = oracle_step(data, state)

    model_inputs = []
    for case in steps:
        source = list(case["input"]) + [0] * (64 - len(case["input"]))
        prior = list(case["state"]) + [0x93] * 59
        model_inputs.append({
            "input": "custom", "entry": "header_parse_step", "len": len(case["input"]),
            "source": source, "prior_output": prior,
        })
    model_outputs = run_models(args.tool, LOCK, artifacts, out, model_inputs)

    runner_cases = []
    for i, case in enumerate(steps):
        source = list(case["input"]) + [0] * (64 - len(case["input"]))
        prior = list(case["state"]) + [0x93] * 59
        runner_cases.append({
            "input": "custom", "entry": "header_parse_step", "len": len(case["input"]),
            "src": 1024, "dst": 0, "source": source,
            "prior_output": prior, "expected_output": model_outputs[i],
        })
    results = run_wasm_engine(args.node, artifacts["wasm32-core"], runner_cases, out)

    failures = 0
    for i, (result, case) in enumerate(zip(results, steps)):
        want = oracle_step(case["input"], case["state"])
        if result["output"][:5] != want or not all(
            byte == 0x93 for byte in result["output"][5:]
        ):
            failures += 1
            print(f"oracle case {i}: got {result['output'][:5]} want {want}")
        if result["output"] != model_outputs[i]:
            failures += 1
            print(f"model case {i}: engine {result['output'][:5]} != model {model_outputs[i][:5]}")
    assert failures == 0, f"{failures} execution cases disagree"
    print(f"wasm execution: {len(results)}/{len(results)} streaming steps match model and oracle")

    write_receipts(args.node, artifacts, LOCK, CORPUS, len(steps), out)

    linux_rows = []
    for i, case in enumerate(steps):
        linux_rows.append({
            "input": "custom", "entry": "header_parse_step", "len": len(case["input"]),
            "source": list(case["input"]),
            "prior_output": list(case["state"]) + [0x93] * 59,
            "src": 65536 if i % 2 else 0, "dst": 0 if i % 2 else 65536,
        })
    run_linux_engine(None, artifacts, linux_rows, model_outputs, LOCK, CORPUS, out)

    run_gate(args.tool, out, LOCK, CORPUS)
    run_mutation_test(
        args.tool, args.prover, args.node, LOCK, artifacts, out,
        "header-parse-done7.wasm", mutate,
    )
    print("header-parse acceptance: all checks passed")


if __name__ == "__main__":
    main()
