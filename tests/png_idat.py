import argparse
import json
import platform
import random
import sys
import zlib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, cli, execute, sidecar, write

EXAMPLES = ROOT / "examples"
LOCK = EXAMPLES / "png-idat-contract-set.json"
CORPUS = EXAMPLES / "png-idat-corpus.json"
SOURCE = EXAMPLES / "png-idat.amber"
SOURCE_LOCK = ROOT / "tests" / "png-idat.amber.lock"
CAP = 64


def checksum(path):
    import hashlib
    return hashlib.sha256(path.read_bytes()).hexdigest()


def png_row(rng, length, mutate=None):
    n = length - 12
    source = list(rng.randbytes(CAP))
    prior = list(rng.randbytes(CAP))
    payload = list(rng.randbytes(n))
    source[:4] = [0, 0, 0, n]
    source[4:8] = [0x49, 0x44, 0x41, 0x54]
    source[8:8 + n] = payload
    crc = zlib.crc32(bytes(source[4:8 + n])) & 0xffffffff
    source[8 + n:12 + n] = list(crc.to_bytes(4, "big"))
    if mutate is not None:
        if mutate == "length-high":
            source[0] ^= 1
        elif mutate == "length-mid":
            source[1] ^= 1
        elif mutate in ("length-low", "length-relation"):
            source[3] ^= 1
        elif mutate == "type-I":
            source[4] ^= 1
        elif mutate == "type-D":
            source[5] ^= 1
        elif mutate == "type-A":
            source[6] ^= 1
        elif mutate == "type-T":
            source[7] ^= 1
        elif mutate == "crc-0":
            source[8 + n] ^= 1
        elif mutate == "crc-1":
            source[9 + n] ^= 1
        elif mutate == "crc-3":
            source[11 + n] ^= 1
        elif mutate == "payload-crc":
            source[8] ^= 1
        else:
            raise AssertionError(mutate)
    return {
        "input": "png_idat", "len": length, "src": 1024, "dst": 2048,
        "source": source, "prior_output": prior,
    }


def cases():
    corpus = json.loads(CORPUS.read_bytes())
    rng = random.Random(corpus["seed"])
    rows = [
        {"input": "add", "a": "0", "b": "0"},
        {"input": "add", "a": "255", "b": "2"},
        {"input": "add", "a": str((1 << 64) - 1), "b": "1"},
    ]
    for n in (0, CAP):
        rows.append({
            "input": "copy", "len": n, "src": 1024, "dst": 2048,
            "source": list(rng.randbytes(CAP)), "prior_output": list(rng.randbytes(CAP)),
        })
    for length in corpus["lengths"]:
        rows.append(png_row(rng, length))
    for _ in range(corpus["random_cases"]):
        rows.append(png_row(rng, rng.randrange(12, 29)))
    for spec in corpus["invalid_cases"]:
        rows.append(png_row(rng, spec["len"], spec["mutation"]))
    assert len(rows) == corpus["case_count"]
    return rows


def oracle(row):
    if row["input"] == "add":
        return {"value": str((int(row["a"]) + int(row["b"])) % (1 << 64))}
    if row["input"] == "copy":
        return {"output": row["source"][:row["len"]] + row["prior_output"][row["len"]:]}
    n = row["len"] - 12
    source = row["source"]
    crc = zlib.crc32(bytes(source[4:8 + n])) & 0xffffffff
    valid = (
        source[:4] == [0, 0, 0, n]
        and source[4:8] == [0x49, 0x44, 0x41, 0x54]
        and source[8 + n:12 + n] == list(crc.to_bytes(4, "big"))
    )
    prefix = (source[8:8 + n] + [0] * (16 - n)) if valid else [0] * 16
    return {"output": prefix + [1 if valid else 0] + row["prior_output"][17:]}


def receipt(path, layout, target, tag, runner, environment, count):
    write(sidecar(path, f".{tag}.json"), {
        "schema": "amber-machine-test-v3",
        "model_release": json.loads(sidecar(path, ".proof.json").read_bytes())["binding"]["model_release"],
        "artifact": checksum(path), "layout": checksum(layout), "target": target,
        "expected_contract_set": checksum(LOCK),
        "runner": runner, "environment": environment,
        "corpus": checksum(CORPUS), "test": "passed", "cases": count,
    })


def change_first(source, destination, before, after):
    data = source.read_bytes()
    assert len(before) == len(after) and before in data
    destination.write_bytes(data.replace(before, after, 1))


def positive(tool, prover, node, work):
    assert SOURCE.read_bytes() == SOURCE_LOCK.read_bytes()
    artifacts = work / "artifacts"
    artifacts.mkdir(exist_ok=True)
    rows = cases()
    expected = [oracle(row) for row in rows]
    inputs = work / "runtime-inputs.json"
    write(inputs, {"cases": rows})
    linux = sys.platform.startswith("linux") and platform.machine() in ("x86_64", "AMD64")
    details = []
    for target, artifact in [("x86-64-linux", artifacts / "png-idat.elf"), ("wasm32-core", artifacts / "png-idat.wasm")]:
        assert cli(tool, "build", SOURCE, target, artifact)["proof"] == "unknown"
        layout = sidecar(artifact, ".layout.json")
        proof = sidecar(artifact, ".proof.json")
        verify = cli(tool, "verify", artifact, layout, LOCK, prover, proof, timeout=30)
        assert verify["proof"] == "verified"
        want_obligations = 3170 if target == "x86-64-linux" else 3169
        assert verify["detail"]["obligations"] == want_obligations
        audit = cli(tool, "audit", artifact, layout, LOCK, proof)
        assert audit["proof"] == "verified" and audit["detail"]["obligations"] == want_obligations
        evidence = json.loads(proof.read_bytes())
        assert evidence["schema"] == "amber-machine-proof-v19"
        assert evidence["evidence_format"] == "amber-machine-evidence-v19"
        assert len(evidence["bitvectors"]) == 201
        assert evidence["bitvectors"][0] == {"width": 8, "nodes": [[0, 0]]}
        steps = [row for row in evidence["obligations"] if row["entry"] == "png_idat_span"]
        assert len(steps) == 17 * 64
        assert steps[0]["obligation"] == "png_idat_span.length-12.bv-byte-0"
        assert steps[-1]["obligation"] == "png_idat_span.length-28.bv-byte-63"
        valid_step = next(row for row in steps if row["obligation"] == "png_idat_span.length-28.bv-byte-16")
        valid_dag = evidence["bitvectors"][valid_step["rule"]["bitvector"]]
        assert valid_dag["width"] == 8 and len(valid_dag["nodes"]) == 966
        assert sorted({node[0] for node in valid_dag["nodes"]}) == [1, 2, 3, 5, 6, 7, 9, 10, 11, 12]
        for row, answer in zip(rows, expected, strict=True):
            case = work / "model-input.json"
            model_row = {k: v for k, v in row.items() if k not in ("src", "dst")}
            if row["input"] == "add":
                model_row["a"] = int(model_row["a"])
                model_row["b"] = int(model_row["b"])
            write(case, model_row)
            assert cli(tool, "model", artifact, layout, LOCK, case)["detail"] == answer
        receipt(artifact, layout, target, "model", "amber-model", platform.platform(), len(rows))
        engine = "not_run"
        if target == "wasm32-core":
            engine_rows = json.loads(execute([node, ROOT / "tests/wasm-runner.mjs", artifact, inputs], timeout=30))
            assert engine_rows == expected
            info = execute([node, "--version"]).decode().strip()
            receipt(artifact, layout, target, "engine", "node-webassembly", info, len(rows))
            engine = "passed"
        elif linux:
            engine_rows = json.loads(execute([sys.executable, ROOT / "tests/linux-runner.py", artifact, layout, inputs], timeout=30))
            assert engine_rows == expected
            execute([artifact], expected=1)
            receipt(artifact, layout, target, "engine", "linux-x86-64", platform.platform(), len(rows))
            engine = "passed"
        details.append({
            "target": target, "verify": verify["detail"], "audit": audit["detail"],
            "proof_size": proof.stat().st_size, "engine": engine,
        })
    write(work / "measurements-and-status.json", details)
    gate = cli(tool, "gate", artifacts, LOCK, CORPUS, code=(0 if linux else 1))
    assert gate["test"] == ("passed" if linux else "not_run")
    return artifacts, linux


def negatives(tool, prover, node, work, artifacts):
    elf = artifacts / "png-idat.elf"
    wasm = artifacts / "png-idat.wasm"
    results = {}

    def verify(mutant, original, status, name):
        outcome = cli(tool, "verify", mutant, sidecar(original, ".layout.json"), LOCK, prover,
                      work / f"{name}.proof.json", code=1, timeout=30)
        assert outcome["proof"] == status, outcome
        results[name] = outcome["diagnostic"]
        return outcome

    # Changing the ASCII type constant refutes the validity flag with a replayable witness.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("ba49000000"), bytes.fromhex("ba4a000000")),
        ("wasm", wasm, bytes.fromhex("41c900"), bytes.fromhex("41ca00")),
    ]:
        mutant = work / f"n01-type.{suffix}"
        change_first(artifact, mutant, before, after)
        outcome = verify(mutant, artifact, "refuted", f"N01-type-{suffix}")
        assert outcome["diagnostic"]["obligation"].endswith("bv-byte-16")
        replay = cli(tool, "replay", mutant, sidecar(artifact, ".layout.json"), LOCK,
                     Path(outcome["detail"]["replay"]))
        assert replay["detail"]["model_replayed"]
        assert replay["detail"]["input"]["input"] == "png_idat"

    # Forcing validity to zero must not expose payload bytes for a valid chunk.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("41bb01000000"), bytes.fromhex("41bb00000000")),
        ("wasm", wasm, bytes.fromhex("41012108"), bytes.fromhex("41002108")),
    ]:
        mutant = work / f"n02-validity-zero.{suffix}"
        change_first(artifact, mutant, before, after)
        outcome = verify(mutant, artifact, "refuted", f"N02-validity-zero-{suffix}")
        replay = cli(tool, "replay", mutant, sidecar(artifact, ".layout.json"), LOCK,
                     Path(outcome["detail"]["replay"]))
        assert replay["detail"]["model_replayed"]
        assert replay["detail"]["input"]["input"] == "png_idat"

    # Moving the final supplied-CRC comparison one byte forward reads at len, outside input 0..len.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("450fb65103"), bytes.fromhex("450fb65104")),
        ("wasm", wasm, bytes.fromhex("200b2d0003"), bytes.fromhex("200b2d0004")),
    ]:
        mutant = work / f"n03-read-past-len.{suffix}"
        change_first(artifact, mutant, before, after)
        verify(mutant, artifact, "refuted", f"N03-read-past-len-{suffix}")

    # The scratch CRC byte must be initialized before the big-endian comparison reads it.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("884703"), bytes.fromhex("884702")),
        ("wasm", wasm, bytes.fromhex("3a0003"), bytes.fromhex("3a0002")),
    ]:
        mutant = work / f"n04-uninitialized-scratch.{suffix}"
        change_first(artifact, mutant, before, after)
        outcome = verify(mutant, artifact, "refuted", f"N04-uninitialized-scratch-{suffix}")
        assert outcome["diagnostic"]["obligation"] == "initialization"

    # Byte 17 and bytes after it are preservation obligations, not output slots.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("884710"), bytes.fromhex("884711")),
        ("wasm", wasm, bytes.fromhex("3a0010"), bytes.fromhex("3a0011")),
    ]:
        mutant = work / f"n05-output17.{suffix}"
        change_first(artifact, mutant, before, after)
        verify(mutant, artifact, "refuted", f"N05-output17-{suffix}")

    # Input-dependent control flow is not a substitute for dataflow selection.
    branched_source = work / "branched.amber"
    text = SOURCE.read_text(encoding="utf-8")
    selected = """      local.get 12
      local.get 11
      i32.load8_u 0
      local.set 5
      local.get 5
      i32.const 0
      local.get 8
      select
      i32.store8 0
"""
    branched = """      local.get 8
      if
        local.get 12
        local.get 11
        i32.load8_u 0
        i32.store8 0
      end
"""
    assert text.count(selected) == 1
    branched_source.write_bytes(text.replace(selected, branched, 1).encode())
    branch_wasm = work / "n06-branch.wasm"
    assert cli(tool, "build", branched_source, "wasm32-core", branch_wasm)["proof"] == "unknown"
    verify(branch_wasm, wasm, "unsupported", "N06-branch-on-validity")

    # Artifact-first audit rejects substitution inside the shared nonlinear bitvector table.
    proof = sidecar(elf, ".proof.json")
    evidence = json.loads(proof.read_bytes())
    assert evidence["bitvectors"][1] != evidence["bitvectors"][2]
    evidence["bitvectors"][1], evidence["bitvectors"][2] = evidence["bitvectors"][2], evidence["bitvectors"][1]
    tampered = work / "n07-bitvector-substitution.proof.json"
    write(tampered, evidence)
    outcome = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, tampered, code=1)
    assert outcome["proof"] != "verified"
    results["N07-bitvector-substitution"] = outcome["diagnostic"]

    # Proofs are artifact/layout/target/model bindings, not reusable witnesses.
    stale = cli(tool, "audit", work / "n01-type.elf", sidecar(elf, ".layout.json"), LOCK, proof, code=1)
    assert "binding" in stale["diagnostic"]["message"]
    results["N08-stale-proof"] = stale["diagnostic"]
    wrong_target = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, sidecar(wasm, ".proof.json"), code=1)
    assert "binding" in wrong_target["diagnostic"]["message"]
    results["N08-wrong-target-proof"] = wrong_target["diagnostic"]

    write(work / "negative-results.json", results)


def main():
    parser = argparse.ArgumentParser()
    for name in ("tool", "prover", "node", "out"):
        parser.add_argument(f"--{name}", required=True, type=Path)
    args = parser.parse_args()
    tool, prover, node, work = (path.resolve() for path in (args.tool, args.prover, args.node, args.out))
    work.mkdir(parents=True, exist_ok=True)
    artifacts, linux = positive(tool, prover, node, work)
    negatives(tool, prover, node, work, artifacts)
    print("png idat ELF/Wasm proofs, audits, model tests, Wasm engine, gate and mutations passed")
    print("Linux ELF execution " + ("passed" if linux else "not_run"))


if __name__ == "__main__":
    main()
