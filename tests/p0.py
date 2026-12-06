import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "examples/contract-set.json"
CORPUS = ROOT / "examples/corpus.json"
SOURCE = ROOT / "examples/p0.amber"
ENV = {**os.environ, "PATH": ""}


def write(file, value):
    file.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def checksum(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def execute(command, expected=0, timeout=20, env=ENV):
    outcome = subprocess.run([str(arg) for arg in command], env=env, capture_output=True, timeout=timeout)
    assert outcome.returncode == expected, (command, outcome.returncode, outcome.stdout, outcome.stderr)
    return outcome.stdout


def cli(tool, *arguments, code=0, timeout=20):
    return json.loads(execute([tool, *arguments], expected=code, timeout=timeout))


def sidecar(file, suffix):
    return Path(str(file) + suffix)


def cases():
    corpus = json.loads(CORPUS.read_bytes())
    rng = random.Random(corpus["seed"])
    additions = [(int(a), int(b)) for a, b in corpus["add"]]
    additions.extend((rng.getrandbits(64), rng.getrandbits(64)) for _ in range(corpus["random_add"]))
    rows = [{"input": "add", "a": str(a), "b": str(b)} for a, b in additions]
    copies = corpus["copy"] + [[rng.randrange(9), 11, 73] for _ in range(corpus["random_copy"])]
    for n, src, dst in copies:
        source_limit = min(src + 8, 65536)
        output_limit = min(dst + 8, 65536)
        assert source_limit <= dst or output_limit <= src
        rows.append({"input": "copy", "len": n, "src": src, "dst": dst,
                     "source": list(rng.randbytes(8)), "prior_output": list(rng.randbytes(8))})
    return rows


def oracle(row):
    if row["input"] == "add":
        return {"value": str((int(row["a"]) + int(row["b"])) % (1 << 64))}
    size = row["len"]
    return {"output": row["source"][:size] + row["prior_output"][size:]}


def receipt(path, layout, target, tag, runner, environment, count):
    write(sidecar(path, f".{tag}.json"), {
        "schema": "amber-machine-test-v3",
        "model_release": json.loads(sidecar(path, ".proof.json").read_bytes())["binding"]["model_release"],
        "artifact": checksum(path), "layout": checksum(layout), "target": target,
        "expected_contract_set": checksum(LOCK),
        "runner": runner, "environment": environment,
        "corpus": checksum(CORPUS), "test": "passed", "cases": count,
    })


def change(source, destination, before, after):
    data = source.read_bytes()
    assert len(before) == len(after) and data.count(before) == 1
    destination.write_bytes(data.replace(before, after))


def positive(tool, prover, node, work):
    artifacts = work / "artifacts"
    artifacts.mkdir(exist_ok=True)
    candidates = [("x86-64-linux", artifacts / "p0.elf"), ("wasm32-core", artifacts / "p0.wasm")]
    cli(tool, "check", SOURCE)
    proofless = work / "audit-only"
    proofless.mkdir(exist_ok=True)
    auditor = proofless / tool.name
    shutil.copy2(tool, auditor)
    rows = cases()
    assert len(rows) == json.loads(CORPUS.read_bytes())["case_count"]
    expected = [oracle(row) for row in rows]
    inputs = work / "runtime-inputs.json"
    write(inputs, {"cases": rows})
    linux = sys.platform.startswith("linux") and platform.machine() in ("x86_64", "AMD64")
    details = []
    for target, artifact in candidates:
        result = cli(tool, "build", SOURCE, target, artifact)
        assert result["proof"] == "unknown"
        layout = sidecar(artifact, ".layout.json")
        proof = sidecar(artifact, ".proof.json")
        verify = cli(tool, "verify", artifact, layout, LOCK, prover, proof)
        scope = verify["detail"]["binding"]["guarantees"]
        assert scope["scope"] == ("whole_program" if target == "x86-64-linux" else "component")
        assert ("linux.exit" in scope["external"]) == (target == "x86-64-linux")
        assert verify["proof"] == "verified" and verify["test"] == "not_run"
        audit = cli(auditor, "audit", artifact, layout, LOCK, proof)
        assert audit["proof"] == "verified" and audit["detail"]["obligations"] == (74 if target == "x86-64-linux" else 73)
        for row, answer in zip(rows, expected, strict=True):
            case = work / "model-input.json"
            if row["input"] == "add":
                write(case, {"input": "add", "a": int(row["a"]), "b": int(row["b"])})
            else:
                write(case, {k: v for k, v in row.items() if k not in ("src", "dst")})
            assert cli(tool, "model", artifact, layout, LOCK, case)["detail"] == answer
        receipt(artifact, layout, target, "model", "amber-model", platform.platform(), len(rows))
        if target == "wasm32-core":
            engine_rows = json.loads(execute([node, ROOT / "tests/wasm-runner.mjs", artifact, inputs]))
            assert engine_rows == expected
            info = execute([node, "--version"]).decode().strip()
            receipt(artifact, layout, target, "engine", "node-webassembly", info, len(rows))
        elif linux:
            engine_rows = json.loads(execute([sys.executable, ROOT / "tests/linux-runner.py", artifact, layout, inputs]))
            assert engine_rows == expected
            execute([artifact], expected=1)
            receipt(artifact, layout, target, "engine", "linux-x86-64", platform.platform(), len(rows))
        else:
            assert not sidecar(artifact, ".engine.json").exists(), "use a fresh output directory when skipping Linux"
        details.append({"target": target, "build":result["detail"], "verify":verify["detail"],
                        "audit":audit["detail"], "proof_size":proof.stat().st_size,
                        "engine": "passed" if linux or target == "wasm32-core" else "not_run"})
    write(work / "measurements-and-status.json", details)
    result = cli(tool, "gate", artifacts, LOCK, CORPUS, code=(0 if linux else 1))
    assert result["test"] == ("passed" if linux else "not_run")
    return artifacts, linux


def negatives(tool, prover, node, work, artifacts, linux):
    elf = artifacts / "p0.elf"
    wasm = artifacts / "p0.wasm"
    expected = work / "mutant.proof.json"
    results = {}

    def verify(mutant, original, status, *extra, lock=LOCK):
        path = sidecar(original, ".layout.json")
        outcome = cli(tool, "verify", mutant, path, lock, prover, expected, *extra, code=1)
        assert outcome["proof"] == status, outcome
        return outcome

    native_sub = work / "n01.elf"
    wasm_sub = work / "n01.wasm"
    change(elf, native_sub, b"\x48\x01\xf0", b"\x48\x29\xf0")
    change(wasm, wasm_sub, b"\x20\x00\x20\x01\x7c", b"\x20\x00\x20\x01\x7d")
    for artifact, mutant in [(elf, native_sub), (wasm, wasm_sub)]:
        report = verify(mutant, artifact, "refuted")
        trace = Path(report["detail"]["replay"])
        replay = cli(tool, "replay", mutant, sidecar(artifact, ".layout.json"), LOCK, trace)
        assert replay["detail"]["model_replayed"] and replay["detail"]["input"] == {"input": "add", "a": 0, "b": 1}
        passing = work / "passing-add.replay.json"
        write(passing, dict(json.loads(trace.read_bytes()), input={"input": "add", "a": 0, "b": 0}))
        refused = cli(tool, "replay", mutant, sidecar(artifact, ".layout.json"), LOCK, passing, code=1)
        assert "does not violate" in refused["diagnostic"]["message"]
        assert report["diagnostic"]["obligation"] == "add.all-u64"
        assert json.loads(trace.read_bytes())["binding"]["artifact"] == checksum(mutant)
        preserved = work / f"{mutant.name}.replay.json"
        shutil.copy2(trace, preserved)
        engine_case = work / "witness-input.json"
        write(engine_case, {"cases": [{"input": "add", "a": "0", "b": "1"}]})
        if artifact == wasm:
            actual = execute([node, ROOT / "tests/wasm-runner.mjs", mutant, engine_case])
            assert json.loads(actual) == [{"value": str((1 << 64) - 1)}]
        elif linux:
            actual = execute([sys.executable, ROOT / "tests/linux-runner.py", mutant,
                              sidecar(artifact, ".layout.json"), engine_case])
            assert json.loads(actual) == [{"value": str((1 << 64) - 1)}]
        results[f"N01-{artifact.suffix}"] = report["diagnostic"]
        stale = cli(tool, "audit", mutant, sidecar(artifact, ".layout.json"), LOCK, sidecar(artifact, ".proof.json"), code=1)
        assert "binding" in stale["diagnostic"]["message"]
        results[f"N03-{artifact.suffix}"] = stale["diagnostic"]

    native_unsafe = work / "n02.elf"
    change(elf, native_unsafe, b"\x48\x85\xd2\x74", b"\x48\x85\xd2\x75")
    failure = verify(native_unsafe, elf, "refuted")
    error = failure["diagnostic"]
    assert error["obligation"] == "region-access" and error["length"] == 0
    results["N02"] = error
    layout = sidecar(elf, ".layout.json")
    trace = Path(failure["detail"]["replay"])
    replay = cli(tool, "replay", native_unsafe, layout, LOCK, trace)
    record = json.loads(trace.read_bytes())
    assert replay["detail"] == {"model_replayed": True, "input": record["input"]}
    changed = work / "n02-changed.replay.json"
    case = work / "n02-input.json"
    write(case, record["input"])
    assert cli(tool, "model", native_unsafe, layout, LOCK, case, code=1)["diagnostic"] == error
    wrong_entry = {"input": "add", "a": 0, "b": 0}
    for name, data in (
        ("wrong-entry", dict(record, input=wrong_entry)),
        ("wrong-length", dict(record, input=dict(record["input"], len=1))),
        ("wrong-shape", dict(record, input=dict(record["input"], source=[]))),
        ("absent-input", {key: value for key, value in record.items() if key != "input"}),
        ("null-input", dict(record, input=None)),
    ):
        write(changed, data)
        outcome = cli(tool, "replay", native_unsafe, layout, LOCK, changed, code=1)
        assert not (outcome.get("detail") or {}).get("model_replayed"), outcome
        results[f"N02-{name}"] = outcome["diagnostic"]
    write(case, wrong_entry)
    assert cli(tool, "model", native_unsafe, layout, LOCK, case)["detail"] == {"value": "0"}

    zero_copy = work / "copy-zero.amber"
    zero_copy.write_text(SOURCE.read_text().replace("movzx eax, byte [rsi]", "mov eax, 0"), encoding="utf-8")
    zero_elf = work / "copy-zero.elf"
    cli(tool, "build", zero_copy, "x86-64-linux", zero_elf)
    failure = verify(zero_elf, zero_elf, "refuted")
    witness = failure["detail"]["replay"]
    replay = cli(tool, "replay", zero_elf, sidecar(zero_elf, ".layout.json"), LOCK, witness)
    assert replay["detail"]["model_replayed"] and len(replay["detail"]["input"]["source"]) == 8

    incorrect_call = work / "n04.elf"
    elf_bytes = bytearray(elf.read_bytes())
    entries = json.loads(sidecar(elf, ".layout.json").read_bytes())["entries"]
    call = entries["start"][0] + 10
    assert elf_bytes[call] == 0xe8
    elf_bytes[call + 1:call + 5] = (entries["copy"][0] - call - 5).to_bytes(4, "little", signed=True)
    incorrect_call.write_bytes(elf_bytes)
    error = verify(incorrect_call, elf, "unsupported")["diagnostic"]
    assert "unapproved call target" in error["message"]
    results["N04"] = error
    discarded = work / "n04-return.amber"
    discarded.write_text(SOURCE.read_text().replace("mov rdi, rax", "mov edi, 1"), encoding="utf-8")
    discarded_elf = work / "n04-return.elf"
    cli(tool, "build", discarded, "x86-64-linux", discarded_elf)
    error = verify(discarded_elf, discarded_elf, "refuted")["diagnostic"]
    assert error["obligation"] == "entry-call-result"
    results["N04-unused-return"] = error

    wrong_proof = work / "n06.proof.json"
    evidence = json.loads(sidecar(elf, ".proof.json").read_bytes())
    evidence["obligations"][0]["rule"]["difference"]["constant"] = 1
    write(wrong_proof, evidence)
    error = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, wrong_proof, code=1)["diagnostic"]
    assert "invalid proof step" in error["message"]
    results["N06"] = error

    policy = json.loads(LOCK.read_bytes())
    for key in ("machine", "abi", "loader"):
        modified = work / f"n07-{key}.json"
        old = policy["targets"]["x86-64-linux"][key]
        policy["targets"]["x86-64-linux"][key] = "invented"
        write(modified, policy)
        results[f"N07-{key}"] = verify(elf, elf, "unsupported", lock=modified)["diagnostic"]
        policy["targets"]["x86-64-linux"][key] = old

    source = work / "n08.amber"
    source.write_text(SOURCE.read_text().replace("wrapping-add-u64", "true"), encoding="utf-8")
    results["N08"] = cli(tool, "check", source, code=1)["diagnostic"]
    error = verify(wasm, wasm, "unknown", "--fuel", "4")["diagnostic"]
    assert error["obligation"] == "termination"
    results["N09"] = error

    bad_region = work / "n12.wasm"
    change(wasm, bad_region, b"\x2d\x00\x00", b"\x2d\x00\x08")
    failure = verify(bad_region, wasm, "refuted")
    error = failure["diagnostic"]
    assert error["obligation"] == "region-access" and error["length"] == 1
    replay = cli(tool, "replay", bad_region, sidecar(wasm, ".layout.json"), LOCK, failure["detail"]["replay"])
    assert replay["detail"]["model_replayed"]
    results["N12"] = error

    unknown = work / "n13.wasm"
    change(wasm, unknown, b"\x20\x00\x20\x01\x7c", b"\x20\x00\x20\x01\xff")
    error = verify(unknown, wasm, "unsupported")["diagnostic"]
    assert "opcode" in error["message"]
    results["N13"] = error

    error = verify(elf, elf, "unknown", "--timeout-ms", "0")["diagnostic"]
    assert error["obligation"] == "generator-timeout"
    results["N14-timeout"] = error
    missing = work / "not-a-generator"
    result = cli(tool, "verify", elf, sidecar(elf, ".layout.json"), LOCK, missing, expected, code=1)
    assert result["proof"] == "error"
    results["N14-error"] = result["diagnostic"]
    receipt_path = sidecar(wasm, ".engine.json")
    saved = receipt_path.read_bytes()
    try:
        receipt_json = json.loads(saved)
        receipt_json["test"] = "not_run"
        write(receipt_path, receipt_json)
        failed = cli(tool, "gate", artifacts, LOCK, CORPUS, code=1)
        assert failed["test"] == "not_run"
        results["N14-not-run"] = failed["diagnostic"]
    finally:
        receipt_path.write_bytes(saved)
    # A receipt produced by a different instruction-model release must not
    # satisfy the gate.  The native model receipt is the first receipt the
    # gate examines and exists on every platform (the model runner is not
    # OS-specific), so this rejection is exercised everywhere rather than
    # only where the Linux engine receipt exists.
    model_receipt_path = sidecar(elf, ".model.json")
    saved_model = model_receipt_path.read_bytes()
    try:
        receipt_json = json.loads(saved_model)
        receipt_json["model_release"] = "0" * 64
        write(model_receipt_path, receipt_json)
        failed = cli(tool, "gate", artifacts, LOCK, CORPUS, code=1)
        assert failed["test"] == "not_run"
        assert "receipt" in failed["diagnostic"]["message"]
        results["N15-stale-model-release"] = failed["diagnostic"]
    finally:
        model_receipt_path.write_bytes(saved_model)
    unapproved = work / "changed-corpus.json"
    write(unapproved, {"seed": 0})
    failure = cli(tool, "gate", artifacts, LOCK, unapproved, code=1)
    assert "independently approved" in failure["diagnostic"]["message"]
    results["N14-unapproved-corpus"] = failure["diagnostic"]
    if linux:
        assert cli(tool, "gate", artifacts, LOCK, CORPUS)["test"] == "passed"
    write(work / "negative-results.json", results)


def main():
    parser = argparse.ArgumentParser()
    for flag in ("tool", "prover", "node", "out"):
        parser.add_argument(f"--{flag}", required=True, type=Path)
    args = parser.parse_args()
    work = args.out.resolve()
    work.mkdir(parents=True, exist_ok=True)
    artifacts, linux = positive(args.tool.resolve(), args.prover.resolve(), args.node.resolve(), work)
    negatives(args.tool.resolve(), args.prover.resolve(), args.node.resolve(), work, artifacts, linux)
    print("P0 ELF and Wasm proofs, offline audits, model tests, Wasm engine and mutations passed")
    print("Linux final ELF and component execution " + ("passed" if linux else "not_run"))


if __name__ == "__main__":
    main()
