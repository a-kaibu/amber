"""Shared acceptance-harness pipeline for custom algorithm packages.

The 24 custom harnesses were originally copies of one another; the copies
diverged and at one point all of them wrote native-model receipts for
executions that never ran.  This module owns the pipeline stages whose
correctness is uniform across algorithms — building, verification, target
model execution with its cross-check, receipts, the release gate, and the
mutation refutation — so the evidence logic exists exactly once.  What
stays in each harness is what is genuinely algorithm-specific: the corpus
case extraction, the independent oracle transcription, and the mutation
selection.
"""
import argparse
import functools
import hashlib
import json
import platform
import subprocess
import sys
import time
from pathlib import Path

from p0 import ROOT, cli, execute


def timed(fn):
    """Print the wall-clock duration of a pipeline phase when it completes.
    The per-phase lines let CI attribute stream-harness time to proof
    generation, model execution, engine runs or the gate."""
    @functools.wraps(fn)
    def wrapper(*args, **kwargs):
        start = time.monotonic()
        try:
            return fn(*args, **kwargs)
        finally:
            print(f"[phase] {fn.__name__}: {time.monotonic() - start:.1f}s", flush=True)
    return wrapper


def parse_args():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tool", required=True)
    parser.add_argument("--prover", required=True)
    parser.add_argument("--node", required=True)
    parser.add_argument("--out", required=True)
    return parser.parse_args()


def checksum(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def receipt(artifact, layout, lock, corpus, target, tag, runner, environment, count):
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


@timed
def build_targets(tool, source, out, package):
    """Build both targets of the package; artifact names derive from the
    package name because the release gate locates artifacts that way."""
    artifacts = {}
    short = package.removeprefix("amber-")
    for target, suffix in [("x86-64-linux", ".elf"), ("wasm32-core", ".wasm")]:
        artifact = out / f"{short}{suffix}"
        report = cli(tool, "build", str(source), target, str(artifact), timeout=60)
        assert report["proof"] == "unknown", f"{target} build failed: {report}"
        artifacts[target] = artifact
    return artifacts


def layout_for(out, artifact):
    return out / f"{artifact.name}.layout.json"


@timed
def verify_targets(tool, prover, lock, artifacts, out, timeout=300):
    for target, artifact in artifacts.items():
        layout = layout_for(out, artifact)
        proof = Path(str(artifact) + ".proof.json")
        report = cli(
            tool, "verify", str(artifact), str(layout), str(lock),
            prover, str(proof), timeout=timeout,
        )
        assert report["proof"] == "verified", f"{target} not verified: {json.dumps(report)[:400]}"
        print(f"{target}: verified ({report['detail']['obligations']} obligations)")


@timed
def run_models(tool, lock, artifacts, out, model_inputs):
    """Execute the executable model of both artifacts on every input case.
    The native model runs against the ELF itself — only executions that
    actually happen may produce receipts — and the two executions must
    agree case by case.  Returns the wasm-model outputs as the canonical
    expected memory effects."""
    wasm_layout = layout_for(out, artifacts["wasm32-core"])
    elf_layout = layout_for(out, artifacts["x86-64-linux"])
    model_outputs = []
    native_outputs = []
    input_file = out / "model-input.json"
    for payload in model_inputs:
        input_file.write_text(json.dumps(payload), encoding="utf-8")
        detail = cli(
            tool, "model", str(artifacts["wasm32-core"]), str(wasm_layout),
            str(lock), str(input_file), timeout=60,
        )["detail"]
        model_outputs.append(detail["output"])
        native_detail = cli(
            tool, "model", str(artifacts["x86-64-linux"]), str(elf_layout),
            str(lock), str(input_file), timeout=60,
        )["detail"]
        native_outputs.append(native_detail["output"])
    for i, (wasm_model, native_model) in enumerate(zip(model_outputs, native_outputs)):
        assert wasm_model == native_model, (
            f"model disagreement at case {i}: "
            f"wasm {wasm_model[:8]} native {native_model[:8]}"
        )
    print(f"native model: {len(native_outputs)}/{len(native_outputs)} cases match wasm model")
    return model_outputs


@timed
def run_wasm_engine(node, artifact, runner_cases, out):
    inputs_file = out / "wasm-inputs.json"
    inputs_file.write_text(json.dumps({"cases": runner_cases}), encoding="utf-8")
    return json.loads(subprocess.run(
        [node, str(ROOT / "tests" / "wasm-runner.mjs"), str(artifact), str(inputs_file)],
        capture_output=True, text=True, check=True,
    ).stdout.strip())


@timed
def write_receipts(node, artifacts, lock, corpus_file, count, out):
    wasm_layout = layout_for(out, artifacts["wasm32-core"])
    node_info = subprocess.run(
        [node, "--version"], capture_output=True, text=True, check=True,
    ).stdout.strip()
    receipt(artifacts["wasm32-core"], wasm_layout, lock, corpus_file,
            "wasm32-core", "model", "amber-model", platform.platform(), count)
    receipt(artifacts["wasm32-core"], wasm_layout, lock, corpus_file,
            "wasm32-core", "engine", "node-webassembly", node_info, count)
    elf_layout = layout_for(out, artifacts["x86-64-linux"])
    receipt(artifacts["x86-64-linux"], elf_layout, lock, corpus_file,
            "x86-64-linux", "model", "amber-model", platform.platform(), count)
    print("execution receipts written")


@timed
def run_linux_engine(tool_free_runner, artifacts, linux_rows, model_outputs, lock, corpus_file, out):
    """Hardware execution of the exact ELF on a Linux host.  Returns True if
    the engine ran (Linux only); the caller skips the engine receipt
    otherwise, which the release gate treats as an incomplete release."""
    if platform.system() != "Linux":
        return False
    elf_layout = layout_for(out, artifacts["x86-64-linux"])
    inputs_file = out / "linux-inputs.json"
    inputs_file.write_text(json.dumps({"cases": linux_rows}), encoding="utf-8")
    engine_rows = json.loads(execute([
        sys.executable, ROOT / "tests" / "linux-runner.py",
        artifacts["x86-64-linux"], elf_layout, inputs_file,
    ], timeout=120))
    bad = 0
    for i, row in enumerate(engine_rows):
        if row["output"] != model_outputs[i]:
            bad += 1
            print(f"linux case {i}: hardware {row['output'][:8]} != model {model_outputs[i][:8]}")
    assert bad == 0, f"{bad} linux executions disagree with the model"
    receipt(artifacts["x86-64-linux"], elf_layout, lock, corpus_file,
            "x86-64-linux", "engine", "linux-x86-64", platform.platform(), len(engine_rows))
    print(f"linux execution: {len(engine_rows)}/{len(engine_rows)} cases match the model")
    return True


@timed
def run_gate(tool, out, lock, corpus_file):
    linux = platform.system() == "Linux"
    # The gate re-verifies every proof before auditing receipts; on shared
    # CI runners that re-verification of both targets takes minutes, so the
    # timeout matches the verify stage rather than the fast local path.
    gate = cli(
        tool, "gate", str(out), str(lock), str(corpus_file),
        code=(0 if linux else 1), timeout=600,
    )
    assert gate["test"] == ("passed" if linux else "not_run"), gate
    print(f"release gate: {gate['test']}")


@timed
def run_mutation_test(tool, prover, node, lock, artifacts, out, mutant_name, mutate):
    """Refutation evidence for a semantic mutation: the mutant must
    genuinely misbehave in the real engine on the same inputs the
    unmodified artifact passed with, and the verifier must refute it with
    replayable counterexample evidence.  `mutate` rewrites the wasm bytes
    in place and is algorithm-specific."""
    data = bytearray(artifacts["wasm32-core"].read_bytes())
    mutate(data)
    mutant = out / mutant_name
    mutant.write_bytes(data)
    mutant_run = subprocess.run(
        [node, str(ROOT / "tests" / "wasm-runner.mjs"), str(mutant), str(out / "wasm-inputs.json")],
        capture_output=True, text=True, check=False,
    )
    assert mutant_run.returncode != 0, \
        "mutant memory effects match the model in the real engine?!"
    assert "TypeError" not in mutant_run.stderr, \
        f"mutant run failed on an input-format accident, not the memory comparison: {mutant_run.stderr[:200]}"
    layout = layout_for(out, artifacts["wasm32-core"])
    proof = out / f"proof-{mutant_name.removesuffix('.wasm')}.json"
    report = cli(
        tool, "verify", str(mutant), str(layout), lock, prover, str(proof),
        code=1, timeout=300,
    )
    assert report["proof"] == "refuted", f"mutant not refuted: {json.dumps(report)[:400]}"
    print(f"wasm mutation: refuted at {report['diagnostic']['obligation']} with replay evidence")
