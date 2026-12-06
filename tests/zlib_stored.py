import argparse
import json
import platform
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, change, checksum, cli, execute, sidecar, write

EXAMPLES = ROOT / "examples"
LOCK = EXAMPLES / "zlib-stored-contract-set.json"
CORPUS = EXAMPLES / "zlib-stored-corpus.json"
SOURCE = EXAMPLES / "zlib-stored.amber"
CAP = 64


def zlib_row(rng, length, mutate=None):
    n = length - 11
    source = list(rng.randbytes(CAP))
    prior = list(rng.randbytes(CAP))
    payload = list(rng.randbytes(n))
    a, b = 1, 0
    for byte in payload:
        a += byte
        b += a
    source[:7] = [0x78, 1, 1, n, 0, 0xFF - n, 0xFF]
    source[7:7 + n] = payload
    source[7 + n:11 + n] = [(b >> 8) & 255, b & 255, (a >> 8) & 255, a & 255]
    if mutate is not None:
        if mutate == "adler":
            source[10 + n] ^= 1
        else:
            source[mutate] ^= 1
    return {
        "input": "zlib_stored", "len": length, "src": 1024, "dst": 2048,
        "source": source, "prior_output": prior,
    }


def zlib2_row(rng, length, mutate=None):
    n = length - 24
    source = list(rng.randbytes(CAP))
    prior = list(rng.randbytes(CAP))
    payload = list(rng.randbytes(8 + n))
    a, b = 1, 0
    for byte in payload:
        a += byte
        b += a
    source[:7] = [0x78, 1, 0, 8, 0, 0xF7, 0xFF]
    source[7:15] = payload[:8]
    source[15:20] = [1, n, 0, 0xFF - n, 0xFF]
    source[20:20 + n] = payload[8:]
    source[20 + n:24 + n] = [(b >> 8) & 255, b & 255, (a >> 8) & 255, a & 255]
    if mutate is not None:
        if mutate == "adler":
            source[23 + n] ^= 1
        else:
            source[mutate] ^= 1
    return {
        "input": "zlib2", "len": length, "src": 1024, "dst": 2048,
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
        rows.append(zlib_row(rng, length))
    for _ in range(corpus["random_cases"]):
        rows.append(zlib_row(rng, rng.randrange(11, 28)))
    # CMF, FLG, final-block byte, LEN, NLEN, and Adler byte negative oracle cases.
    for length, mutation in [(12, 0), (13, 1), (14, 2), (15, 3), (16, 5), (17, "adler")]:
        rows.append(zlib_row(rng, length, mutation))
    for length in corpus["zlib2_lengths"]:
        rows.append(zlib2_row(rng, length))
    for _ in range(corpus["zlib2_random_cases"]):
        rows.append(zlib2_row(rng, rng.randrange(24, 33)))
    # Exercise both block-boundary header fields, the zlib header, and the
    # checksummed trailer as ordinary invalid-message oracle cases.
    for length, mutation in zip((24, 25, 26, 27, 28, 29, 30, 31), corpus["zlib2_invalid_offsets"], strict=True):
        rows.append(zlib2_row(rng, length, mutation))
    assert len(rows) == corpus["case_count"]
    return rows


def oracle(row):
    if row["input"] == "add":
        return {"value": str((int(row["a"]) + int(row["b"])) % (1 << 64))}
    if row["input"] == "copy":
        return {"output": row["source"][:row["len"]] + row["prior_output"][row["len"]:]}
    if row["input"] == "zlib2":
        n = row["len"] - 24
        source = row["source"]
        payload = source[7:15] + source[20:20 + n]
        a, b = 1, 0
        for byte in payload:
            a += byte
            b += a
        valid = (
            source[:7] == [0x78, 1, 0, 8, 0, 0xF7, 0xFF]
            and source[15:20] == [1, n, 0, 0xFF - n, 0xFF]
            and source[20 + n:24 + n] == [(b >> 8) & 255, b & 255, (a >> 8) & 255, a & 255]
        )
        prefix = payload + [0] * (16 - len(payload)) if valid else [0] * 16
        return {"output": prefix + [1 if valid else 0] + row["prior_output"][17:]}
    n = row["len"] - 11
    source = row["source"]
    a, b = 1, 0
    for byte in source[7:7 + n]:
        a += byte
        b += a
    valid = (
        source[0] == 0x78 and source[1] == 1 and source[2] == 1 and source[3] == n
        and source[4] == 0 and source[5] == 0xFF - n and source[6] == 0xFF
        and source[7 + n:11 + n] == [(b >> 8) & 255, b & 255, (a >> 8) & 255, a & 255]
    )
    prefix = source[7:7 + n] + [0] * (16 - n) if valid else [0] * 16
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


def change_last(source, destination, before, after):
    data = source.read_bytes()
    assert len(before) == len(after) and before in data
    at = data.rfind(before)
    destination.write_bytes(data[:at] + after + data[at + len(before):])


def positive(tool, prover, node, work):
    artifacts = work / "artifacts"
    artifacts.mkdir(exist_ok=True)
    rows = cases()
    expected = [oracle(row) for row in rows]
    inputs = work / "runtime-inputs.json"
    write(inputs, {"cases": rows})
    linux = sys.platform.startswith("linux") and platform.machine() in ("x86_64", "AMD64")
    details = []
    for target, artifact in [("x86-64-linux", artifacts / "zlib-stored.elf"), ("wasm32-core", artifacts / "zlib-stored.wasm")]:
        assert cli(tool, "build", SOURCE, target, artifact)["proof"] == "unknown"
        layout = sidecar(artifact, ".layout.json")
        proof = sidecar(artifact, ".proof.json")
        verify = cli(tool, "verify", artifact, layout, LOCK, prover, proof)
        assert verify["proof"] == "verified"
        want_obligations = 3746 if target == "x86-64-linux" else 3745
        assert verify["detail"]["obligations"] == want_obligations
        audit = cli(tool, "audit", artifact, layout, LOCK, proof)
        assert audit["proof"] == "verified" and audit["detail"]["obligations"] == want_obligations
        evidence = json.loads(proof.read_bytes())
        assert len(evidence["bitvectors"]) == 318
        assert evidence["bitvectors"][0] == {"width": 8, "nodes": [[0, 0]]}
        zlib_steps = [row for row in evidence["obligations"] if row["entry"] == "zlib_stored_span"]
        assert len(zlib_steps) == 17 * 64
        valid_step = next(row for row in zlib_steps if row["obligation"] == "zlib_stored_span.length-27.bv-byte-16")
        valid_dag = evidence["bitvectors"][valid_step["rule"]["bitvector"]]
        assert valid_dag["width"] == 8 and len(valid_dag["nodes"]) == 159
        assert sorted({node[0] for node in valid_dag["nodes"]}) == [1, 2, 3, 4, 5, 6, 9, 10]
        assert zlib_steps[0]["obligation"] == "zlib_stored_span.length-11.bv-byte-0"
        assert zlib_steps[-1]["obligation"] == "zlib_stored_span.length-27.bv-byte-63"
        zlib2_steps = [row for row in evidence["obligations"] if row["entry"] == "zlib2_span"]
        assert len(zlib2_steps) == 9 * 64
        assert zlib2_steps[0]["obligation"] == "zlib2_span.length-24.bv-byte-0"
        assert zlib2_steps[-1]["obligation"] == "zlib2_span.length-32.bv-byte-63"
        valid2_step = next(row for row in zlib2_steps if row["obligation"] == "zlib2_span.length-32.bv-byte-16")
        valid2_dag = evidence["bitvectors"][valid2_step["rule"]["bitvector"]]
        assert valid2_dag["width"] == 8 and len(valid2_dag["nodes"]) == 189
        assert sorted({node[0] for node in valid2_dag["nodes"]}) == [1, 2, 3, 4, 5, 6, 9, 10]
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
    elf = artifacts / "zlib-stored.elf"
    wasm = artifacts / "zlib-stored.wasm"
    results = {}

    def verify(mutant, original, status, name):
        outcome = cli(tool, "verify", mutant, sidecar(original, ".layout.json"), LOCK, prover,
                      work / f"{name}.proof.json", code=1)
        assert outcome["proof"] == status, outcome
        results[name] = outcome["diagnostic"]
        return outcome

    # A changed CMF equality refutes the validity flag with a replayable,
    # well-formed stored-block witness on both targets.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("ba78000000"), bytes.fromhex("ba79000000")),
        ("wasm", wasm, bytes.fromhex("41f800"), bytes.fromhex("41f900")),
    ]:
        mutant = work / f"n01-cmf.{suffix}"
        change_first(artifact, mutant, before, after)
        outcome = verify(mutant, artifact, "refuted", f"N01-cmf-{suffix}")
        assert outcome["diagnostic"]["obligation"].endswith("bv-byte-16")
        replay = cli(tool, "replay", mutant, sidecar(artifact, ".layout.json"), LOCK,
                     Path(outcome["detail"]["replay"]))
        assert replay["detail"]["model_replayed"]
        assert replay["detail"]["input"]["input"] == "zlib_stored"

    # Forcing the validity accumulator to zero overwrite-proofs the conditional
    # payload bytes and flag: valid input must not be emitted for a bad block.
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

    # One byte past the end of the checksummed input is outside len and is a
    # region-access violation, not a proof obligation about attacker data.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("450fb65103"), bytes.fromhex("450fb65104")),
        ("wasm", wasm, bytes.fromhex("200b2d0003"), bytes.fromhex("200b2d0004")),
    ]:
        mutant = work / f"n03-read-past-len.{suffix}"
        change_first(artifact, mutant, before, after)
        verify(mutant, artifact, "refuted", f"N03-read-past-len-{suffix}")

    # The only approved output writes are bytes 0..16. Moving the validity flag
    # to byte 17 is a memory-region violation before any equality solver step.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("884710"), bytes.fromhex("884711")),
        ("wasm", wasm, bytes.fromhex("3a0010"), bytes.fromhex("3a0011")),
    ]:
        mutant = work / f"n04-output17.{suffix}"
        change_first(artifact, mutant, before, after)
        verify(mutant, artifact, "refuted", f"N04-output17-{suffix}")

    # The same semantic mutations are checked inside the second implementation.
    # Function order in the closed profile is fixed, so the final matching
    # instruction encoding belongs to zlib2_span.
    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("ba78000000"), bytes.fromhex("ba79000000")),
        ("wasm", wasm, bytes.fromhex("41f800"), bytes.fromhex("41f900")),
    ]:
        mutant = work / f"n08-zlib2-cmf.{suffix}"
        change_last(artifact, mutant, before, after)
        outcome = verify(mutant, artifact, "refuted", f"N08-zlib2-cmf-{suffix}")
        assert outcome["diagnostic"]["entry"] == "zlib2_span"
        assert ".bv-byte-" in outcome["diagnostic"]["obligation"]
        replay = cli(tool, "replay", mutant, sidecar(artifact, ".layout.json"), LOCK,
                     Path(outcome["detail"]["replay"]))
        assert replay["detail"]["model_replayed"]
        assert replay["detail"]["input"]["input"] == "zlib2"

    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("41bb01000000"), bytes.fromhex("41bb00000000")),
        ("wasm", wasm, bytes.fromhex("41012108"), bytes.fromhex("41002108")),
    ]:
        mutant = work / f"n09-zlib2-validity-zero.{suffix}"
        change_last(artifact, mutant, before, after)
        outcome = verify(mutant, artifact, "refuted", f"N09-zlib2-validity-zero-{suffix}")
        assert outcome["diagnostic"]["entry"] == "zlib2_span"
        replay = cli(tool, "replay", mutant, sidecar(artifact, ".layout.json"), LOCK,
                     Path(outcome["detail"]["replay"]))
        assert replay["detail"]["model_replayed"]
        assert replay["detail"]["input"]["input"] == "zlib2"

    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("450fb65103"), bytes.fromhex("450fb65104")),
        ("wasm", wasm, bytes.fromhex("200b2d0003"), bytes.fromhex("200b2d0004")),
    ]:
        mutant = work / f"n10-zlib2-read-past-len.{suffix}"
        change_last(artifact, mutant, before, after)
        outcome = verify(mutant, artifact, "refuted", f"N10-zlib2-read-past-len-{suffix}")
        assert outcome["diagnostic"]["entry"] == "zlib2_span"

    for suffix, artifact, before, after in [
        ("elf", elf, bytes.fromhex("884710"), bytes.fromhex("884711")),
        ("wasm", wasm, bytes.fromhex("3a0010"), bytes.fromhex("3a0011")),
    ]:
        mutant = work / f"n11-zlib2-output17.{suffix}"
        change_last(artifact, mutant, before, after)
        outcome = verify(mutant, artifact, "refuted", f"N11-zlib2-output17-{suffix}")
        assert outcome["diagnostic"]["entry"] == "zlib2_span"

    # Replacing dataflow selection by input-dependent control flow is rejected
    # as unsupported rather than being verified with a partially valid input.
    branched_source = work / "branched.amber"
    text = SOURCE.read_text()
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
    assert text.count(selected) >= 1
    branched_source.write_text(text.replace(selected, branched, 1), encoding="utf-8")
    branch_wasm = work / "n04-branch.wasm"
    assert cli(tool, "build", branched_source, "wasm32-core", branch_wasm)["proof"] == "unknown"
    verify(branch_wasm, wasm, "unsupported", "N05-branch-on-validity")

    # The same input-dependent control-flow exploit is rejected on x86-64.
    # In particular, a 32-bit input-dependent test must invalidate scalar ZF;
    # it must not reuse ZF from the preceding concrete zero test.
    native_branch_source = work / "branched-native.amber"
    tail = """  cmovnz r11d, ecx
  mov r9, rsi
  inc r9
  inc r9
  inc r9
  inc r9
  inc r9
  inc r9
  inc r9
  mov r10, rdi
"""
    exploit_tail = """  cmovnz r11d, ecx
  mov ecx, 0
  test rcx, rcx
  test r11d, r11d
  jnz malicious
  mov r9, rsi
  inc r9
  inc r9
  inc r9
  inc r9
  inc r9
  inc r9
  inc r9
  mov r10, rdi
"""
    assert text.count(tail) >= 1
    native_text = text.replace(tail, exploit_tail, 1)
    end = """  mov byte [rdi+16], al
  ret
}

implementation x86-64-linux zlib2_span"""
    assert native_text.count(end) == 1
    native_text = native_text.replace(end, """  mov byte [rdi+16], al
malicious:
  ret
}

implementation x86-64-linux zlib2_span""")
    native_branch_source.write_text(native_text, encoding="utf-8")
    branch_elf = work / "n05-branch.elf"
    assert cli(tool, "build", native_branch_source, "x86-64-linux", branch_elf)["proof"] == "unknown"
    verify(branch_elf, elf, "unsupported", "N05-native-branch-on-validity")

    # Artifact-first audit rejects substitution inside the shared canonical
    # nonlinear bitvector table even when every obligation identifier is intact.
    proof = sidecar(elf, ".proof.json")
    evidence = json.loads(proof.read_bytes())
    assert evidence["bitvectors"][1] != evidence["bitvectors"][2]
    evidence["bitvectors"][1], evidence["bitvectors"][2] = evidence["bitvectors"][2], evidence["bitvectors"][1]
    tampered = work / "n05-bitvector-substitution.proof.json"
    write(tampered, evidence)
    outcome = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, tampered, code=1)
    assert outcome["proof"] != "verified"
    results["N06-bitvector-substitution"] = outcome["diagnostic"]

    # Proofs are artifact/layout/target/model bindings, not reusable witnesses.
    stale = cli(tool, "audit", work / "n01-cmf.elf", sidecar(elf, ".layout.json"), LOCK, proof, code=1)
    assert "binding" in stale["diagnostic"]["message"]
    results["N07-stale-proof"] = stale["diagnostic"]
    wrong_target = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, sidecar(wasm, ".proof.json"), code=1)
    assert "binding" in wrong_target["diagnostic"]["message"]
    results["N07-wrong-target-proof"] = wrong_target["diagnostic"]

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
    print("zlib stored-block ELF/Wasm proofs, audits, model tests, Wasm engine, gate and mutations passed")
    print("Linux ELF execution " + ("passed" if linux else "not_run"))


if __name__ == "__main__":
    main()
