import argparse
import json
from pathlib import Path
import platform
import random
import shutil
import sys

# The embeddable Windows Python omits the script directory in isolated mode.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, change, checksum, cli, execute, sidecar, write


EXAMPLES = ROOT / "examples"
LOCK = EXAMPLES / "p3-sub-contract-set.json"
CORPUS = EXAMPLES / "p3-sub-corpus.json"
SOURCE = EXAMPLES / "p3-sub.amber"
CAP = 64


def cases():
    corpus = json.loads(CORPUS.read_bytes())
    rng = random.Random(corpus["seed"])
    lengths = sorted(set(corpus["lengths"] + [3, 63]))
    for a, b in [(0, 0), (255, 2), ((1 << 64) - 1, 1)]:
        yield {"input": "add", "a": str(a), "b": str(b)}
    for n in (0, CAP):
        yield {
            "input": "copy",
            "len": n,
            "src": 101,
            "dst": 203,
            "source": list(rng.randbytes(CAP)),
            "prior_output": list(rng.randbytes(CAP)),
        }
    for n in lengths:
        yield {
            "input": "sub",
            "len": n,
            "src": 101,
            "dst": 203,
            "source": list(rng.randbytes(CAP)),
            "prior_output": list(rng.randbytes(CAP)),
        }
    for _ in range(corpus["random_cases"]):
        yield {
            "input": "sub",
            "len": rng.randrange(CAP + 1),
            "src": 101,
            "dst": 203,
            "source": list(rng.randbytes(CAP)),
            "prior_output": list(rng.randbytes(CAP)),
        }


def oracle(row):
    if row["input"] == "add":
        return {"value": str((int(row["a"]) + int(row["b"])) % (1 << 64))}
    if row["input"] == "copy":
        return {"output": row["source"][: row["len"]] + row["prior_output"][row["len"]:]}
    total = 0
    prefix = []
    for byte in row["source"][: row["len"]]:
        total = (total + byte) % 256
        prefix.append(total)
    return {"output": prefix + row["prior_output"][row["len"]:]}


def public_input(row):
    return {key: value for key, value in row.items() if key not in ("src", "dst")}


def check_closed_form_evidence(proof):
    evidence = json.loads(proof.read_bytes())
    assert evidence["schema"] == "amber-machine-proof-v5"
    assert evidence["evidence_format"] == "amber-machine-evidence-v5"
    steps = {step["obligation"]: step for step in evidence["obligations"]}

    two = steps["sub_span.length-2.byte-1"]["rule"]["atom"]
    assert two["terms"] == [
        [{"region": "input", "index": 0}, 1],
        [{"region": "input", "index": 1}, 1],
    ]

    full = steps["sub_span.length-64.byte-63"]["rule"]["atom"]
    terms = full["terms"]
    assert full["width"] == 8 and full["constant"] == 0
    assert len(terms) == CAP
    assert terms == [[{"region": "input", "index": index}, 1] for index in range(CAP)]

    untouched = steps["sub_span.length-0.byte-0"]["rule"]["atom"]
    assert untouched["terms"] == [[{"region": "output", "index": 0}, 1]]


def positive(tool, prover, node, work):
    artifacts = work / "artifacts"
    artifacts.mkdir(exist_ok=True)
    proofless = work / "audit-only"
    proofless.mkdir(exist_ok=True)
    auditor = proofless / tool.name
    shutil.copy2(tool, auditor)

    assert checksum(CORPUS) == json.loads(LOCK.read_bytes())["test_corpus"]
    cli(tool, "check", SOURCE)
    rows = list(cases())
    expected = [oracle(row) for row in rows]
    inputs = work / "runtime-inputs.json"
    write(inputs, {"cases": rows})
    linux = sys.platform.startswith("linux") and platform.machine() in ("x86_64", "AMD64")
    details = []

    for target, artifact in [
        ("x86-64-linux", artifacts / "p3-sub.elf"),
        ("wasm32-core", artifacts / "p3-sub.wasm"),
    ]:
        build = cli(tool, "build", SOURCE, target, artifact)
        assert build["proof"] == "unknown"
        layout = sidecar(artifact, ".layout.json")
        proof = sidecar(artifact, ".proof.json")
        verify = cli(tool, "verify", artifact, layout, LOCK, prover, proof)
        assert verify["proof"] == "verified" and verify["test"] == "not_run"
        binding = verify["detail"]["binding"]
        assert binding["stage"] == "p3_sub"
        assert binding["guarantees"]["contracts"] == {
            "add": "add.u64.v1",
            "copy": "copy.bytes64.v1",
            "sub_span": "sub.span.v1",
        }
        assert binding["profile"]["machine"] == (
            "amd64-p3-sub-v1" if target == "x86-64-linux" else "wasm-core-p3-sub-v1"
        )
        check_closed_form_evidence(proof)

        audit = cli(auditor, "audit", artifact, layout, LOCK, proof)
        assert audit["proof"] == "verified"
        assert audit["detail"]["obligations"] == (6242 if target == "x86-64-linux" else 6241)

        for row, answer in zip(rows, expected, strict=True):
            case = work / "model-input.json"
            data = public_input(row)
            if data["input"] == "add":
                data["a"] = int(data["a"])
                data["b"] = int(data["b"])
            write(case, data)
            assert cli(tool, "model", artifact, layout, LOCK, case)["detail"] == answer

        engine = "not_run"
        if target == "wasm32-core":
            engine_rows = json.loads(execute([node, ROOT / "tests/wasm-runner.mjs", artifact, inputs]))
            assert engine_rows == expected
            engine = "passed"
        elif linux:
            engine_rows = json.loads(
                execute([sys.executable, ROOT / "tests/linux-runner.py", artifact, layout, inputs])
            )
            assert engine_rows == expected
            execute([artifact], expected=1)
            engine = "passed"

        details.append({
            "target": target,
            "build": build["detail"],
            "verify": verify["detail"],
            "audit": audit["detail"],
            "proof_size": proof.stat().st_size,
            "model_cases": len(rows),
            "engine": engine,
        })
        print(f"{target}: {audit['detail']['obligations']} obligations, {len(rows)} model cases, engine {engine}")

    write(work / "measurements-and-status.json", details)
    return artifacts, linux


def negatives(tool, prover, node, work, artifacts, linux):
    elf = artifacts / "p3-sub.elf"
    wasm = artifacts / "p3-sub.wasm"
    results = {}

    def verify(mutant, original, status, *extra, lock=LOCK):
        proof = work / f"{mutant.name}.proof.json"
        outcome = cli(
            tool,
            "verify",
            mutant,
            sidecar(original, ".layout.json"),
            lock,
            prover,
            proof,
            *extra,
            code=1,
        )
        assert outcome["proof"] == status, outcome
        return outcome, proof

    # Removing the accumulating x86 add makes output[i] depend only on input[i].
    # The first distinguishing obligation is the two-input affine atom for byte 1.
    native_arithmetic = work / "sub-no-accumulate.elf"
    change(elf, native_arithmetic, b"\x02\x02", b"\x90\x90")
    failure, _ = verify(native_arithmetic, elf, "refuted")
    assert failure["diagnostic"]["obligation"] == "sub_span.length-2.byte-1"
    assert failure["diagnostic"]["length"] == 2
    replay_record = Path(failure["detail"]["replay"])
    replay = cli(tool, "replay", native_arithmetic, sidecar(elf, ".layout.json"), LOCK, replay_record)
    assert replay["detail"]["model_replayed"]
    witness = replay["detail"]["input"]
    assert witness["input"] == "sub" and witness["len"] == 2
    assert witness["source"][0] == 1 and witness["source"][1] == 0
    results["N01-native-arithmetic"] = failure["diagnostic"]

    # The same affine obligation refutes a Wasm subtraction mutation.
    wasm_arithmetic = work / "sub-wasm-subtract.wasm"
    change(wasm, wasm_arithmetic, bytes.fromhex("2d00006a3a"), bytes.fromhex("2d00006b3a"))
    failure, _ = verify(wasm_arithmetic, wasm, "refuted")
    assert failure["diagnostic"]["obligation"] == "sub_span.length-2.byte-1"
    replay = cli(tool, "replay", wasm_arithmetic, sidecar(wasm, ".layout.json"), LOCK, Path(failure["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    results["N01-wasm-arithmetic"] = failure["diagnostic"]

    # Moving the previous-output pointer after the output increment makes the
    # first loop iteration read the not-yet-written current output byte.
    native_uninitialized = work / "sub-uninitialized-output.elf"
    change(
        elf,
        native_uninitialized,
        bytes.fromhex("4889fa48ffc648ffc7"),
        bytes.fromhex("48ffc648ffc74889fa"),
    )
    failure, _ = verify(native_uninitialized, elf, "refuted")
    assert failure["diagnostic"]["obligation"] == "initialization"
    assert failure["diagnostic"]["length"] == 2
    assert "read before initialization" in failure["diagnostic"]["message"]
    replay = cli(
        tool,
        "replay",
        native_uninitialized,
        sidecar(elf, ".layout.json"),
        LOCK,
        Path(failure["detail"]["replay"]),
    )
    assert replay["detail"]["model_replayed"]
    results["N02-initialization"] = failure["diagnostic"]

    # Inverting the length-zero branch enters the span loop with an empty approved prefix.
    native_boundary = work / "sub-boundary.elf"
    change(
        elf,
        native_boundary,
        bytes.fromhex("4885d2742b4889d1"),
        bytes.fromhex("4885d2752b4889d1"),
    )
    failure, _ = verify(native_boundary, elf, "refuted")
    assert failure["diagnostic"]["obligation"] == "region-access"
    assert failure["diagnostic"]["length"] == 0
    results["N02-boundary"] = failure["diagnostic"]

    # A forged coefficient in the closed-form 64-atom byte evidence is not a valid proof.
    tampered = work / "sub-tampered.proof.json"
    evidence = json.loads(sidecar(elf, ".proof.json").read_bytes())
    step = next(s for s in evidence["obligations"] if s["obligation"] == "sub_span.length-64.byte-63")
    assert len(step["rule"]["atom"]["terms"]) == CAP
    step["rule"]["atom"]["terms"][0][1] = 2
    write(tampered, evidence)
    outcome = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, tampered, code=1)
    assert "invalid proof step" in outcome["diagnostic"]["message"]
    results["N03-proof-tampering"] = outcome["diagnostic"]

    # Neither a proof for a mutated artifact nor a proof for the other target is reusable.
    stale = cli(
        tool,
        "audit",
        native_arithmetic,
        sidecar(elf, ".layout.json"),
        LOCK,
        sidecar(elf, ".proof.json"),
        code=1,
    )
    assert "binding" in stale["diagnostic"]["message"]
    results["N04-stale-proof"] = stale["diagnostic"]
    wrong_target = cli(
        tool,
        "audit",
        elf,
        sidecar(elf, ".layout.json"),
        LOCK,
        sidecar(wasm, ".proof.json"),
        code=1,
    )
    assert "binding" in wrong_target["diagnostic"]["message"]
    results["N04-wrong-target-proof"] = wrong_target["diagnostic"]

    write(work / "negative-results.json", results)


def main():
    parser = argparse.ArgumentParser()
    for name in ("tool", "prover", "node", "out"):
        parser.add_argument(f"--{name}", required=True, type=Path)
    args = parser.parse_args()
    tool, prover, node, work = (path.resolve() for path in (args.tool, args.prover, args.node, args.out))
    work.mkdir(parents=True, exist_ok=True)
    artifacts, linux = positive(tool, prover, node, work)
    negatives(tool, prover, node, work, artifacts, linux)
    print("P3 Sub ELF and Wasm proofs, independent audits, model tests, Wasm engine and mutations passed")
    print("Linux ELF execution " + ("passed" if linux else "not_run"))


if __name__ == "__main__":
    main()
