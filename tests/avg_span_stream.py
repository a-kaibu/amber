"""Acceptance harness for the migrated avg-span-stream custom package: the
first built-in algorithm moved onto the user-defined package machinery.
Builds both targets from examples/avg-span-stream.amber, verifies the
artifacts against the independently approved contract set, executes the Wasm
artifact in Node against a spec-derived oracle, and confirms the verifier
refutes a semantic mutation with replayable counterexample evidence.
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
    for target, name in [("x86-64-linux", "avg-span-stream.elf"), ("wasm32-core", "avg-span-stream.wasm")]:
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

    corpus = json.loads(CORPUS.read_bytes())
    cases = [
        {
            "len": case["len"],
            "data": list(bytes.fromhex(case["source"])),
            "previous": list(bytes.fromhex(case["previous"])),
        }
        for case in corpus["custom"]["avg_span_stream"]["cases"]
    ]

    layout = out / "avg-span-stream.wasm.layout.json"
    model_outputs = []
    native_outputs = []
    elf_layout = out / (artifacts["x86-64-linux"].name + ".layout.json")
    for case in cases:
        source = list(case["data"]) + [0] * (64 - len(case["data"]))
        model_input = out / "model-input.json"
        model_input.write_text(json.dumps({
            "input": "custom", "entry": "avg_span_stream", "len": case["len"],
            "source": source, "previous": case["previous"], "prior_output": [0x93] * 64,
        }), encoding="utf-8")
        detail = cli(
            args.tool, "model", str(artifacts["wasm32-core"]), str(layout),
            str(LOCK), str(model_input), timeout=60,
        )["detail"]
        model_outputs.append(detail["output"])
        # The native model executes the ELF artifact itself, not just the
        # wasm artifact: both model executions must agree case by case, and
        # only an execution that actually ran may produce a receipt below.
        native_detail = cli(
            args.tool, "model", str(artifacts["x86-64-linux"]), str(elf_layout),
            str(LOCK), str(model_input), timeout=60,
        )["detail"]
        native_outputs.append(native_detail["output"])
    for i, (wasm_model, native_model) in enumerate(zip(model_outputs, native_outputs)):
        assert wasm_model == native_model, (
            f"model disagreement at case {i}: "
            f"wasm {wasm_model[:8]} native {native_model[:8]}"
        )
    print(f"native model: {len(native_outputs)}/{len(native_outputs)} cases match wasm model")

    runner_cases = []
    for i, case in enumerate(cases):
        source = list(case["data"]) + [0] * (64 - len(case["data"]))
        runner_cases.append({
            "input": "custom", "entry": "avg_span_stream", "len": case["len"],
            "src": 1024, "dst": 0, "prev": 2048, "source": source,
            "previous": case["previous"],
            "prior_output": [0x93] * 64, "expected_output": model_outputs[i],
        })
    inputs_file = out / "wasm-inputs.json"
    inputs_file.write_text(json.dumps({"cases": runner_cases}), encoding="utf-8")
    results = json.loads(subprocess.run(
        [args.node, str(ROOT / "tests" / "wasm-runner.mjs"),
         str(artifacts["wasm32-core"]), str(inputs_file)],
        capture_output=True, text=True, check=True,
    ).stdout.strip())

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

    node_info = subprocess.run(
        [args.node, "--version"], capture_output=True, text=True, check=True,
    ).stdout.strip()
    wasm_layout = out / "avg-span-stream.wasm.layout.json"
    receipt(artifacts["wasm32-core"], wasm_layout, LOCK, CORPUS,
            "wasm32-core", "model", "amber-model", platform.platform(), len(cases), out)
    receipt(artifacts["wasm32-core"], wasm_layout, LOCK, CORPUS,
            "wasm32-core", "engine", "node-webassembly", node_info, len(cases), out)
    elf_layout = out / "avg-span-stream.elf.layout.json"
    receipt(artifacts["x86-64-linux"], elf_layout, LOCK, CORPUS,
            "x86-64-linux", "model", "amber-model", platform.platform(), len(cases), out)
    print("execution receipts written")

    linux = platform.system() == "Linux"
    if linux:
        rows = []
        for i, case in enumerate(cases):
            rows.append({
                "input": "custom", "entry": "avg_span_stream", "len": case["len"],
                "source": list(case["data"]), "previous": case["previous"],
                "prior_output": [0x93] * 64,
                "src": 65536 if i % 2 else 0, "dst": 0 if i % 2 else 65536,
                "prev": 131072,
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
                print(f"linux case {i}: hardware != model")
        assert bad == 0, f"{bad} linux executions disagree with the model"
        receipt(artifacts["x86-64-linux"], elf_layout, LOCK, CORPUS,
                "x86-64-linux", "engine", "linux-x86-64", platform.platform(), len(cases), out)
        print(f"linux execution: {len(engine_rows)}/{len(engine_rows)} cases match the model")

    gate = cli(
        args.tool, "gate", str(out), str(LOCK), str(CORPUS),
        code=(0 if linux else 1), timeout=120,
    )
    assert gate["test"] == ("passed" if linux else "not_run"), gate
    print(f"release gate: {gate['test']}")

    # A semantic mutation inside the declared forms must refute, and the
    # mutant must genuinely misbehave in the real engine: shifting by two
    # instead of one computes a quarter of (left + previous) rather than
    # the average half.
    data = bytearray((out / "avg-span-stream.wasm").read_bytes())
    at = data.find(bytes([0x41, 0x01, 0x76]))  # i32.const 1 ; i32.shr_u
    assert at >= 0, "average shift immediate not found in wasm artifact"
    data[at + 1] = 0x02
    mutant = out / "avg-span-stream-shr2.wasm"
    mutant.write_bytes(data)
    mutant_run = subprocess.run(
        [args.node, str(ROOT / "tests" / "wasm-runner.mjs"), str(mutant), str(out / "wasm-inputs.json")],
        capture_output=True, text=True, check=False,
    )
    assert mutant_run.returncode != 0, \
        "mutant memory effects match the model in the real engine?!"
    assert "TypeError" not in mutant_run.stderr, \
        f"mutant run failed on an input-format accident, not the memory comparison: {mutant_run.stderr[:200]}"
    proof = out / "proof-shr2.json"
    report = cli(
        args.tool, "verify", str(mutant), str(out / "avg-span-stream.wasm.layout.json"),
        str(LOCK), args.prover, str(proof), code=1, timeout=180,
    )
    assert report["proof"] == "refuted", f"mutant not refuted: {json.dumps(report)[:400]}"
    print(f"wasm mutation: refuted at {report['diagnostic']['obligation']} with replay evidence")
    print("avg-span-stream acceptance: all checks passed")


if __name__ == "__main__":
    main()
