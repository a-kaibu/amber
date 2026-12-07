"""Acceptance harness for the stateful header-parse custom package: the first
streaming algorithm with caller-visible state added to the verification
pipeline without any engine edits.  Builds both targets from
examples/header-parse.amber, verifies the artifacts against the independently
approved contract set, executes the Wasm artifact in Node through streaming
scenarios against a spec-derived oracle, and confirms the verifier refutes a
semantic mutation with replayable counterexample evidence.
"""
import argparse
import json
import hashlib
import platform
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, cli, execute, write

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


def checksum(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def receipt(artifact, layout, lock, corpus, target, tag, runner, environment, count, out):
    proof = Path(str(artifact) + ".proof.json")
    model_release = json.loads(proof.read_bytes())["binding"]["model_release"]
    payload = {
        "schema": "amber-machine-test-v3",
        "model_release": model_release,
        "artifact": checksum(artifact), "layout": checksum(layout), "target": target,
        "expected_contract_set": checksum(lock),
        "runner": runner, "environment": environment,
        "corpus": checksum(corpus), "test": "passed", "cases": count,
    }
    Path(str(artifact) + f".{tag}.json").write_text(
        json.dumps(payload, indent=2) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tool", required=True)
    parser.add_argument("--prover", required=True)
    parser.add_argument("--node", required=True)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    artifacts = {}
    for target, name in [("x86-64-linux", "header-parse.elf"), ("wasm32-core", "header-parse.wasm")]:
        artifact = out / name
        report = cli(args.tool, "build", str(SOURCE), target, str(artifact), timeout=60)
        assert report["proof"] == "unknown", f"{target} build failed: {report}"
        artifacts[target] = artifact

    for target, artifact in artifacts.items():
        layout = out / f"{artifact.name}.layout.json"
        proof = Path(str(artifact) + ".proof.json")
        report = cli(
            args.tool, "verify", str(artifact), str(layout), str(LOCK),
            args.prover, str(proof), timeout=180,
        )
        assert report["proof"] == "verified", f"{target} not verified: {json.dumps(report)[:400]}"
        print(f"{target}: verified ({report['detail']['obligations']} obligations)")

    # Streaming scenarios from the approved corpus: state threads through the
    # steps of each scenario, so every step executes with the caller-visible
    # parser state produced by the previous step.
    corpus = json.loads(CORPUS.read_bytes())
    scenarios = corpus["custom"]["header_parse_step"]["scenarios"]
    steps = []
    for scenario in scenarios:
        state = [0, 0, 0, 0, 0]
        for step in scenario["steps"]:
            data = list(bytes.fromhex(step["source"])[: step["len"]])
            steps.append({"input": data, "state": list(state)})
            state = oracle_step(data, state)

    # The executable model evaluates every step first.
    layout = out / "header-parse.wasm.layout.json"
    model_outputs = []
    native_outputs = []
    elf_layout = out / (artifacts["x86-64-linux"].name + ".layout.json")
    for case in steps:
        source = list(case["input"]) + [0] * (64 - len(case["input"]))
        prior = list(case["state"]) + [0x93] * 59
        model_input = out / "model-input.json"
        model_input.write_text(json.dumps({
            "input": "custom", "entry": "header_parse_step", "len": len(case["input"]),
            "source": source, "prior_output": prior,
        }), encoding="utf-8")
        detail = cli(
            args.tool, "model", str(artifacts["wasm32-core"]), str(layout),
            str(LOCK), str(model_input), timeout=60,
        )["detail"]
        model_outputs.append(detail["output"])
        # The native model executes the ELF artifact itself: both model
        # executions must agree step by step, and only an execution that
        # actually ran may produce a receipt below.
        native_detail = cli(
            args.tool, "model", str(artifacts["x86-64-linux"]), str(elf_layout),
            str(LOCK), str(model_input), timeout=60,
        )["detail"]
        native_outputs.append(native_detail["output"])
    for i, (wasm_model, native_model) in enumerate(zip(model_outputs, native_outputs)):
        assert wasm_model == native_model, (
            f"model disagreement at step {i}: "
            f"wasm {wasm_model[:8]} native {native_model[:8]}"
        )
    print(f"native model: {len(native_outputs)}/{len(native_outputs)} steps match wasm model")

    # Hardware execution in the Node engine through the shared runner.
    runner_cases = []
    for i, case in enumerate(steps):
        source = list(case["input"]) + [0] * (64 - len(case["input"]))
        prior = list(case["state"]) + [0x93] * 59
        runner_cases.append({
            "input": "custom", "entry": "header_parse_step", "len": len(case["input"]),
            "src": 1024, "dst": 0, "source": source,
            "prior_output": prior, "expected_output": model_outputs[i],
        })
    inputs_file = out / "wasm-inputs.json"
    inputs_file.write_text(json.dumps({"cases": runner_cases}), encoding="utf-8")
    results = json.loads(subprocess.run(
        [args.node, str(ROOT / "tests" / "wasm-runner.mjs"),
         str(artifacts["wasm32-core"]), str(inputs_file)],
        capture_output=True, text=True, check=True,
    ).stdout.strip())

    # Cross-check hardware rows against both the model and the independent
    # oracle, including output preservation beyond the five state bytes.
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

    node_info = subprocess.run(
        [args.node, "--version"], capture_output=True, text=True, check=True,
    ).stdout.strip()
    wasm_layout = out / "header-parse.wasm.layout.json"
    receipt(artifacts["wasm32-core"], wasm_layout, LOCK, CORPUS,
            "wasm32-core", "model", "amber-model", platform.platform(), len(steps), out)
    receipt(artifacts["wasm32-core"], wasm_layout, LOCK, CORPUS,
            "wasm32-core", "engine", "node-webassembly", node_info, len(steps), out)
    elf_layout = out / "header-parse.elf.layout.json"
    receipt(artifacts["x86-64-linux"], elf_layout, LOCK, CORPUS,
            "x86-64-linux", "model", "amber-model", platform.platform(), len(steps), out)
    print("execution receipts written")

    linux = platform.system() == "Linux"
    if linux:
        rows = []
        for i, case in enumerate(steps):
            rows.append({
                "input": "custom", "entry": "header_parse_step", "len": len(case["input"]),
                "source": list(case["input"]),
                "prior_output": list(case["state"]) + [0x93] * 59,
                "src": 65536 if i % 2 else 0, "dst": 0 if i % 2 else 65536,
            })
        inputs_file = out / "linux-inputs.json"
        inputs_file.write_text(json.dumps({"cases": rows}), encoding="utf-8")
        engine_rows = json.loads(execute([
            sys.executable, ROOT / "tests" / "linux-runner.py",
            artifacts["x86-64-linux"], elf_layout, inputs_file,
        ], timeout=120))
        bad = 0
        for i, row in enumerate(engine_rows):
            if row["output"] != model_outputs[i]:
                bad += 1
                print(f"linux case {i}: hardware {row['output'][:5]} != model {model_outputs[i][:5]}")
        assert bad == 0, f"{bad} linux executions disagree with the model"
        receipt(artifacts["x86-64-linux"], elf_layout, LOCK, CORPUS,
                "x86-64-linux", "engine", "linux-x86-64", platform.platform(), len(steps), out)
        print(f"linux execution: {len(engine_rows)}/{len(engine_rows)} steps match the model")

    gate = cli(
        args.tool, "gate", str(out), str(LOCK), str(CORPUS),
        code=(0 if linux else 1), timeout=120,
    )
    assert gate["test"] == ("passed" if linux else "not_run"), gate
    print(f"release gate: {gate['test']}")

    # A semantic mutation inside the declared forms must refute, and the
    # mutant must genuinely misbehave in the real engine: corrupting the
    # epilogue completion constant 8 to 7 corrupts the done7 comparison, so
    # a completed header no longer reports status 1.
    data = bytearray((out / "header-parse.wasm").read_bytes())
    at = data.find(bytes([0x41, 0x08]))  # i32.const 8
    assert at >= 0, "completion immediate not found in wasm artifact"
    data[at + 1] = 0x07
    mutant = out / "header-parse-done7.wasm"
    mutant.write_bytes(data)
    mutant_run = subprocess.run(
        [args.node, str(ROOT / "tests" / "wasm-runner.mjs"), str(mutant), str(out / "wasm-inputs.json")],
        capture_output=True, text=True, check=False,
    )
    assert mutant_run.returncode != 0, \
        "mutant memory effects match the model in the real engine?!"
    assert "TypeError" not in mutant_run.stderr, \
        f"mutant run failed on an input-format accident, not the memory comparison: {mutant_run.stderr[:200]}"
    proof = out / "proof-done7.json"
    report = cli(
        args.tool, "verify", str(mutant), str(out / "header-parse.wasm.layout.json"),
        str(LOCK), args.prover, str(proof), code=1, timeout=180,
    )
    assert report["proof"] == "refuted", f"mutant not refuted: {json.dumps(report)[:400]}"
    print(f"wasm mutation: refuted at {report['diagnostic']['obligation']} with replay evidence")
    print("header-parse acceptance: all checks passed")


if __name__ == "__main__":
    main()
