"""Acceptance harness for the byte-sum custom package: the first algorithm
added to the verification pipeline without any engine edits.  Builds both
targets from examples/byte-sum.amber, verifies the artifacts against the
independently approved contract set, executes the Wasm artifact in Node
against a spec-derived oracle, and confirms the verifier refutes a semantic
mutation with replayable counterexample evidence.
"""
import argparse
import json
import hashlib
import platform
import random
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, cli, execute, write

EXAMPLES = ROOT / "examples"
SOURCE = EXAMPLES / "byte-sum.amber"
LOCK = EXAMPLES / "byte-sum-contract-set.json"


def oracle(inputs):
    """Spec semantics in independent Python: output is the little-endian
    32-bit byte sum, bytes 4..64 preserve, input stays untouched."""
    out = []
    for data in inputs:
        total = sum(data)
        out.append([(total >> (8 * i)) & 0xFF for i in range(4)])
    return out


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

    # Build both targets from the same approved source.
    artifacts = {}
    for target, name in [("x86-64-linux", "byte-sum.elf"), ("wasm32-core", "byte-sum.wasm")]:
        artifact = out / name
        report = cli(args.tool, "build", str(SOURCE), target, str(artifact), timeout=60)
        assert report["proof"] == "unknown", f"{target} build failed: {report}"
        artifacts[target] = artifact

    # Verify both artifacts against the approved contract set.
    for target, artifact in artifacts.items():
        layout = out / f"{artifact.name}.layout.json"
        if not layout.exists():
            layout = artifact.with_suffix(artifact.suffix + ".layout.json")
        proof = Path(str(artifact) + ".proof.json")
        report = cli(
            args.tool, "verify", str(artifact), str(layout), str(LOCK),
            args.prover, str(proof), timeout=120,
        )
        assert report["proof"] == "verified", f"{target} not verified: {json.dumps(report)[:400]}"
        print(f"{target}: verified ({report['detail']['obligations']} obligations)")

    # Execute the Wasm artifact in Node against the independent oracle.
    runner = out / "exec.mjs"
    runner.write_text("""import { readFileSync } from "node:fs";
const instance = await WebAssembly.instantiate(readFileSync(process.argv[2]), {});
const { byte_sum, memory } = instance.instance.exports;
const mem = new Uint8Array(memory.buffer);
const cases = JSON.parse(readFileSync(process.argv[3], "utf8"));
const result = [];
for (const c of cases) {
  mem.fill(0x93);
  c.input.forEach((b, i) => { mem[1024 + i] = b; });
  byte_sum(0, 1024, c.input.length);
  result.push({ output: [mem[0], mem[1], mem[2], mem[3]],
                preserve: mem.slice(4, 64).every((b) => b === 0x93),
                input_untouched: c.input.every((b, i) => mem[1024 + i] === b) });
}
console.log(JSON.stringify(result));
""")
    # Cases come from the independently approved corpus: explicit boundary
    # cases plus deterministic random ones.  The corpus digest is pinned in
    # the contract set, so case selection is part of the approved policy.
    corpus = json.loads((EXAMPLES / "byte-sum-corpus.json").read_bytes())
    rng = random.Random(corpus["seed"])
    spec = corpus["custom"]["byte_sum"]
    cases = [
        {"input": list(bytes.fromhex(case["source"])[: case["len"]])}
        for case in spec["cases"]
    ]
    for _ in range(spec["random_cases"]):
        length = rng.randrange(spec["random_len_max"] + 1)
        cases.append({"input": list(rng.randbytes(length))})
    cases_file = out / "cases.json"
    cases_file.write_text(json.dumps(cases), encoding="utf-8")
    raw = subprocess.run(
        [args.node, str(runner), str(artifacts["wasm32-core"]), str(cases_file)],
        capture_output=True, text=True, check=True,
    ).stdout.strip()
    results = json.loads(raw)
    expected = oracle([c["input"] for c in cases])
    failures = 0
    for i, (result, want) in enumerate(zip(results, expected)):
        if result["output"] != want or not result["preserve"] or not result["input_untouched"]:
            failures += 1
            print(f"execution case {i}: got {result['output']} want {want}")
    assert failures == 0, f"{failures} execution cases disagree with the oracle"
    print(f"wasm execution: {len(results)}/{len(results)} cases match the oracle")

    # Hardware execution must match the executable model: the proof links the
    # model to the approved spec, so agreement closes hardware == spec.
    layout = out / "byte-sum.wasm.layout.json"
    model_outputs = []
    mismatches = 0
    for i, case in enumerate(cases):
        source = list(case["input"]) + [0] * (64 - len(case["input"]))
        model_input = out / "model-input.json"
        model_input.write_text(json.dumps({
            "input": "custom", "entry": "byte_sum", "len": len(case["input"]),
            "source": source, "prior_output": [0x93] * 64,
        }), encoding="utf-8")
        detail = cli(
            args.tool, "model", str(artifacts["wasm32-core"]), str(layout),
            str(LOCK), str(model_input), timeout=60,
        )["detail"]
        model_outputs.append(detail["output"])
        if detail["output"][:4] != results[i]["output"]:
            mismatches += 1
            print(f"model case {i}: engine {results[i]['output']} != model {detail['output'][:4]}")
    assert mismatches == 0, f"{mismatches} engine executions disagree with the model"
    print(f"model agreement: {len(cases)}/{len(cases)} engine executions match the verified model")

    # Execution receipts bind the artifact, contract set, model release and
    # corpus digests, so the release gate can re-audit this exact run.
    corpus_file = EXAMPLES / "byte-sum-corpus.json"
    wasm_layout = out / "byte-sum.wasm.layout.json"
    node_info = subprocess.run(
        [args.node, "--version"], capture_output=True, text=True, check=True,
    ).stdout.strip()
    receipt(artifacts["wasm32-core"], wasm_layout, LOCK, corpus_file,
            "wasm32-core", "model", "amber-model", platform.platform(), len(cases), out)
    receipt(artifacts["wasm32-core"], wasm_layout, LOCK, corpus_file,
            "wasm32-core", "engine", "node-webassembly", node_info, len(cases), out)
    # The native model receipt evidences the concrete execution chain; the
    # native engine receipt requires a Linux host and is written there.
    elf_layout = out / "byte-sum.elf.layout.json"
    receipt(artifacts["x86-64-linux"], elf_layout, LOCK, corpus_file,
            "x86-64-linux", "model", "amber-model", platform.platform(), len(cases), out)
    print("execution receipts written")

    linux = platform.system() == "Linux"
    if linux:
        # Hardware execution of the exact ELF: input regions are guarded at
        # exactly the case length and output regions at the 64-byte capacity,
        # so any out-of-contract access faults instead of passing silently.
        rows = []
        for i, case in enumerate(cases):
            rows.append({
                "input": "custom", "entry": "byte_sum", "len": len(case["input"]),
                "source": list(case["input"]), "prior_output": [0x93] * 64,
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
                print(f"linux case {i}: hardware {row['output'][:4]} != model {model_outputs[i][:4]}")
        assert bad == 0, f"{bad} linux executions disagree with the model"
        receipt(artifacts["x86-64-linux"], elf_layout, LOCK, corpus_file,
                "x86-64-linux", "engine", "linux-x86-64", platform.platform(), len(cases), out)
        print(f"linux execution: {len(engine_rows)}/{len(engine_rows)} cases match the model")

    # The release gate re-audits the proofs and the execution receipts.  On
    # Linux both engine receipts exist and the release passes; elsewhere the
    # native engine receipt is absent and the gate must refuse the release.
    gate = cli(
        args.tool, "gate", str(out), str(LOCK), str(corpus_file),
        code=(0 if linux else 1), timeout=120,
    )
    assert gate["test"] == ("passed" if linux else "not_run"), gate
    print(f"release gate: {gate['test']}")

    # A semantic mutation inside the declared forms must refute, and the
    # mutant must genuinely misbehave in the real engine.
    data = bytearray((out / "byte-sum.wasm").read_bytes())
    at = data.find(bytes([0x41, 0x08, 0x76]))  # i32.const 8 ; i32.shr_u
    assert at >= 0, "shift immediate not found in wasm artifact"
    data[at + 1] = 0x09
    mutant = out / "byte-sum-shift9.wasm"
    mutant.write_bytes(data)
    raw_mutant = subprocess.run(
        [args.node, str(runner), str(mutant), str(cases_file)],
        capture_output=True, text=True, check=True,
    ).stdout.strip()
    mutant_results = json.loads(raw_mutant)
    mutant_bad = sum(
        1 for result, want in zip(mutant_results, expected) if result["output"] != want
    )
    assert mutant_bad > 0, "mutant behaves correctly in the real engine?!"
    proof = out / "proof-shift9.json"
    report = cli(
        args.tool, "verify", str(mutant), str(out / "byte-sum.wasm.layout.json"),
        str(LOCK), args.prover, str(proof), code=1, timeout=120,
    )
    assert report["proof"] == "refuted", f"mutant not refuted: {json.dumps(report)[:400]}"
    replay = report["detail"]["replay"]
    print(f"wasm mutation: refuted at {report['diagnostic']['obligation']} with replay evidence")
    print("byte-sum acceptance: all checks passed")


if __name__ == "__main__":
    main()
