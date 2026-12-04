import argparse
import json
from pathlib import Path
import platform
import random
import shutil
import sys
import zlib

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
    sub4_lengths = sorted(set(corpus["sub4_lengths"]))
    crc32_lengths = sorted(set(corpus["crc32_lengths"]))

    def buffers():
        return {
            "src": 101,
            "dst": 203,
            "source": list(rng.randbytes(CAP)),
            "prior_output": list(rng.randbytes(CAP)),
        }

    for a, b in [(0, 0), (255, 2), ((1 << 64) - 1, 1)]:
        yield {"input": "add", "a": str(a), "b": str(b)}
    for n in (0, CAP):
        yield {"input": "copy", "len": n, **buffers()}
    for n in lengths:
        yield {"input": "sub", "len": n, **buffers()}
    for _ in range(corpus["random_cases"]):
        yield {"input": "sub", "len": rng.randrange(CAP + 1), **buffers()}
    assert sub4_lengths == [0, 4, 8, 16, 64]
    assert all(n % 4 == 0 for n in sub4_lengths)
    for n in sub4_lengths:
        yield {"input": "sub4", "len": n, **buffers()}
    for _ in range(corpus["sub4_random_cases"]):
        yield {"input": "sub4", "len": 4 * rng.randrange(CAP // 4 + 1), **buffers()}
    assert crc32_lengths == [0, 1, 2, 16, 64]
    for n in crc32_lengths:
        yield {"input": "crc32", "len": n, **buffers()}
    for _ in range(corpus["crc32_random_cases"]):
        yield {"input": "crc32", "len": rng.randrange(CAP + 1), **buffers()}


def oracle(row):
    if row["input"] == "add":
        return {"value": str((int(row["a"]) + int(row["b"])) % (1 << 64))}
    if row["input"] == "crc32":
        crc = zlib.crc32(bytes(row["source"][: row["len"]])) & 0xffffffff
        return {"output": list(crc.to_bytes(4, "little")) + row["prior_output"][4:]}
    if row["input"] == "copy":
        return {"output": row["source"][: row["len"]] + row["prior_output"][row["len"]:]}
    if row["input"] == "sub4":
        lanes = [0, 0, 0, 0]
        prefix = []
        for index, byte in enumerate(row["source"][: row["len"]]):
            lane = index % 4
            lanes[lane] = (lanes[lane] + byte) % 256
            prefix.append(lanes[lane])
        return {"output": prefix + row["prior_output"][row["len"]:]}
    total = 0
    prefix = []
    for byte in row["source"][: row["len"]]:
        total = (total + byte) % 256
        prefix.append(total)
    return {"output": prefix + row["prior_output"][row["len"]:]}


def public_input(row):
    return {key: value for key, value in row.items() if key not in ("src", "dst")}


def write_compact(file, value):
    file.write_text(json.dumps(value, separators=(",", ":")) + chr(10), encoding="utf-8")


def change_occurrence(source, destination, before, after, index):
    data = source.read_bytes()
    assert len(before) == len(after)
    positions = []
    start = 0
    while True:
        try:
            positions.append(data.index(before, start))
            start = positions[-1] + 1
        except ValueError:
            break
    assert len(positions) > index, (before, positions, index)
    at = positions[index]
    destination.write_bytes(data[:at] + after + data[at + len(before):])


def check_closed_form_evidence(proof):
    evidence = json.loads(proof.read_bytes())
    assert evidence["schema"] == "amber-machine-proof-v6"
    assert evidence["evidence_format"] == "amber-machine-evidence-v6"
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

    sub4_lengths = sorted({
        step["length"] for step in evidence["obligations"] if step["entry"] == "sub4_span"
    })
    assert sub4_lengths == list(range(0, CAP + 1, 4))
    assert not any(key.startswith("sub4_span.length-2.") for key in steps)

    first_group = steps["sub4_span.length-4.byte-3"]["rule"]["atom"]
    assert first_group["terms"] == [[{"region": "input", "index": 3}, 1]]

    recurrence = steps["sub4_span.length-8.byte-4"]["rule"]["atom"]
    assert recurrence["terms"] == [
        [{"region": "input", "index": 0}, 1],
        [{"region": "input", "index": 4}, 1],
    ]

    lane3 = steps["sub4_span.length-64.byte-63"]["rule"]["atom"]
    terms = lane3["terms"]
    assert lane3["width"] == 8 and lane3["constant"] == 0
    assert len(terms) == 16
    assert terms == [[{"region": "input", "index": index}, 1] for index in range(3, CAP, 4)]

    untouched4 = steps["sub4_span.length-0.byte-0"]["rule"]["atom"]
    assert untouched4["terms"] == [[{"region": "output", "index": 0}, 1]]

    crc_empty = steps["crc32_span.length-0.bit-byte-0"]["rule"]
    assert crc_empty["rule"] == "same_bit_byte" and crc_empty["width"] == 8
    assert all(lane == {"constant": False, "xor": []} for lane in crc_empty["bits"]["lanes"])

    crc_late = steps["crc32_span.length-64.bit-byte-3"]["rule"]["bits"]
    assert crc_late["width"] == 8 and len(crc_late["lanes"]) == 8
    counts = [len(lane["xor"]) for lane in crc_late["lanes"]]
    assert sum(counts) == 2015 and min(counts) >= 239
    assert all(atom[0] == "input" and atom[1] < CAP for lane in crc_late["lanes"] for atom in lane["xor"])

    crc_suffix = steps["crc32_span.length-0.byte-4"]["rule"]["atom"]
    assert crc_suffix["terms"] == [[{"region": "output", "index": 4}, 1]]


def positive(tool, prover, node, work):
    artifacts = work / "artifacts"
    artifacts.mkdir(exist_ok=True)
    proofless = work / "audit-only"
    proofless.mkdir(exist_ok=True)
    auditor = proofless / tool.name
    shutil.copy2(tool, auditor)

    policy = json.loads(LOCK.read_bytes())
    assert checksum(CORPUS) == policy["test_corpus"]
    assert policy["sub4_len_multiple"] == 4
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
            "sub4_span": "sub4.span.v1",
            "crc32_span": "crc32.span.v1",
        }
        assert binding["profile"]["machine"] == (
            "amd64-p3-sub-v3" if target == "x86-64-linux" else "wasm-core-p3-sub-v3"
        )
        check_closed_form_evidence(proof)

        audit = cli(auditor, "audit", artifact, layout, LOCK, proof)
        assert audit["proof"] == "verified"
        assert audit["detail"]["obligations"] == (11490 if target == "x86-64-linux" else 11489)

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
    change_occurrence(elf, native_arithmetic, b"\x02\x02", b"\x90\x90", 0)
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
    change_occurrence(
        wasm,
        wasm_arithmetic,
        bytes.fromhex("2d00006a3a"),
        bytes.fromhex("2d00006b3a"),
        0,
    )
    failure, _ = verify(wasm_arithmetic, wasm, "refuted")
    assert failure["diagnostic"]["obligation"] == "sub_span.length-2.byte-1"
    replay = cli(tool, "replay", wasm_arithmetic, sidecar(wasm, ".layout.json"), LOCK, Path(failure["detail"]["replay"]))
    assert replay["detail"]["model_replayed"]
    results["N01-wasm-arithmetic"] = failure["diagnostic"]

    # The bpp=4 loop has the same accumulating byte instruction in a later
    # occurrence. Removing it leaves the peeled first group correct but makes
    # output[4] at len 8 depend only on input[4], not input[0] + input[4].
    native4_arithmetic = work / "sub4-no-accumulate.elf"
    change_occurrence(elf, native4_arithmetic, b"\x02\x02", b"\x90\x90", 1)
    failure, _ = verify(native4_arithmetic, elf, "refuted")
    assert failure["diagnostic"]["obligation"] == "sub4_span.length-8.byte-4"
    assert failure["diagnostic"]["entry"] == "sub4_span"
    assert failure["diagnostic"]["length"] == 8
    replay = cli(
        tool,
        "replay",
        native4_arithmetic,
        sidecar(elf, ".layout.json"),
        LOCK,
        Path(failure["detail"]["replay"]),
    )
    assert replay["detail"]["model_replayed"]
    witness = replay["detail"]["input"]
    assert witness["input"] == "sub4" and witness["len"] == 8
    assert witness["source"][0] == 1 and witness["source"][4] == 0
    results["N01-native-sub4-arithmetic"] = failure["diagnostic"]

    wasm4_arithmetic = work / "sub4-wasm-subtract.wasm"
    change_occurrence(
        wasm,
        wasm4_arithmetic,
        bytes.fromhex("2d00006a3a"),
        bytes.fromhex("2d00006b3a"),
        1,
    )
    failure, _ = verify(wasm4_arithmetic, wasm, "refuted")
    assert failure["diagnostic"]["obligation"] == "sub4_span.length-8.byte-4"
    replay = cli(
        tool,
        "replay",
        wasm4_arithmetic,
        sidecar(wasm, ".layout.json"),
        LOCK,
        Path(failure["detail"]["replay"]),
    )
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "sub4"
    results["N01-wasm-sub4-arithmetic"] = failure["diagnostic"]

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

    # In bpp=4, moving the left-output pointer assignment after the four-byte
    # peel makes it point at output+4. len 4 still returns before the loop, but
    # len 8 reads the current uninitialized output byte on the first iteration.
    native4_uninitialized = work / "sub4-uninitialized-output.elf"
    peel = bytes.fromhex("0fb606880748ffc648ffc7") * 4
    change(
        elf,
        native4_uninitialized,
        bytes.fromhex("4889d14889fa") + peel,
        bytes.fromhex("4889d1") + peel + bytes.fromhex("4889fa"),
    )
    failure, _ = verify(native4_uninitialized, elf, "refuted")
    assert failure["diagnostic"]["obligation"] == "initialization"
    assert failure["diagnostic"]["entry"] == "sub4_span"
    assert failure["diagnostic"]["length"] == 8
    assert "read before initialization" in failure["diagnostic"]["message"]
    replay = cli(
        tool,
        "replay",
        native4_uninitialized,
        sidecar(elf, ".layout.json"),
        LOCK,
        Path(failure["detail"]["replay"]),
    )
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"] == {
        "input": "sub4",
        "len": 8,
        "source": [0] * CAP,
        "prior_output": [0] * CAP,
    }
    results["N02-sub4-initialization"] = failure["diagnostic"]

    # The corresponding Wasm mutant reads output[i] rather than output[i-4].
    wasm4_uninitialized = work / "sub4-wasm-uninitialized.wasm"
    change_occurrence(
        wasm,
        wasm4_uninitialized,
        bytes.fromhex("4104"),
        bytes.fromhex("4100"),
        1,
    )
    failure, _ = verify(wasm4_uninitialized, wasm, "refuted")
    assert failure["diagnostic"]["obligation"] == "initialization"
    assert failure["diagnostic"]["entry"] == "sub4_span"
    assert failure["diagnostic"]["length"] == 8
    results["N02-wasm-sub4-initialization"] = failure["diagnostic"]

    # CRC32 bitwise mutations are semantic refutations or explicit nonlinear
    # unsupported diagnostics, never silent proofs. The one-hot input-bit
    # counterexample is replayed through the same concrete model input shape.
    wasm_crc_shift = work / "crc32-wasm-shift.wasm"
    change_occurrence(wasm, wasm_crc_shift, bytes.fromhex("410176"), bytes.fromhex("410276"), 0)
    failure, _ = verify(wasm_crc_shift, wasm, "refuted")
    assert failure["diagnostic"]["obligation"].startswith("crc32_span.length-")
    assert failure["diagnostic"]["entry"] == "crc32_span"
    replay = cli(
        tool,
        "replay",
        wasm_crc_shift,
        sidecar(wasm, ".layout.json"),
        LOCK,
        Path(failure["detail"]["replay"]),
    )
    assert replay["detail"]["model_replayed"]
    witness = replay["detail"]["input"]
    assert witness["input"] == "crc32"
    assert sum(byte != 0 for byte in witness["source"]) <= 1
    assert all(byte in (0, 1, 2, 4, 8, 16, 32, 64, 128) for byte in witness["source"])
    results["N01-wasm-crc32-shift"] = failure["diagnostic"]

    native_crc_mask = work / "crc32-native-mask.elf"
    change_occurrence(
        elf,
        native_crc_mask,
        bytes.fromhex("81e12083b8ed"),
        bytes.fromhex("81e12183b8ed"),
        0,
    )
    failure, _ = verify(native_crc_mask, elf, "refuted")
    assert failure["diagnostic"]["obligation"].startswith("crc32_span.length-")
    replay = cli(
        tool,
        "replay",
        native_crc_mask,
        sidecar(elf, ".layout.json"),
        LOCK,
        Path(failure["detail"]["replay"]),
    )
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "crc32"
    results["N01-native-crc32-mask"] = failure["diagnostic"]

    wasm_crc_and = work / "crc32-wasm-nonlinear-and.wasm"
    change_occurrence(wasm, wasm_crc_and, bytes.fromhex("2d000073"), bytes.fromhex("2d000071"), 0)
    failure, _ = verify(wasm_crc_and, wasm, "unsupported")
    assert failure["diagnostic"]["entry"] == "crc32_span"
    assert "nonlinear" in failure["diagnostic"]["message"]
    results["N06-wasm-crc32-nonlinear-and"] = failure["diagnostic"]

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

    # Non-multiple lengths are outside the approved bpp=4 model input domain;
    # they are rejected rather than executed or treated as vacuously verified.
    invalid_model = work / "sub4-invalid-length.model.json"
    write(
        invalid_model,
        {
            "input": "sub4",
            "len": 2,
            "source": [0] * CAP,
            "prior_output": [0] * CAP,
        },
    )
    outcome = cli(
        tool,
        "model",
        wasm,
        sidecar(wasm, ".layout.json"),
        LOCK,
        invalid_model,
        code=1,
    )
    assert "multiple of 4" in outcome["diagnostic"]["message"]
    results["N05-invalid-length-model"] = outcome["diagnostic"]

    # Retargeting a valid length-4 proof step to invalid length 2 does not create
    # a proof for the excluded length domain.
    invalid_domain = work / "sub4-invalid-length.proof.json"
    evidence = json.loads(sidecar(elf, ".proof.json").read_bytes())
    step = next(s for s in evidence["obligations"] if s["obligation"] == "sub4_span.length-4.byte-3")
    step["obligation"] = "sub4_span.length-2.byte-3"
    step["length"] = 2
    write_compact(invalid_domain, evidence)
    outcome = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, invalid_domain, code=1)
    assert "invalid proof step" in outcome["diagnostic"]["message"]
    results["N05-invalid-length-proof"] = outcome["diagnostic"]

    # A forged coefficient in the closed-form 64-atom byte evidence is not a valid proof.
    tampered = work / "sub-tampered.proof.json"
    evidence = json.loads(sidecar(elf, ".proof.json").read_bytes())
    step = next(s for s in evidence["obligations"] if s["obligation"] == "sub_span.length-64.byte-63")
    assert len(step["rule"]["atom"]["terms"]) == CAP
    step["rule"]["atom"]["terms"][0][1] = 2
    write_compact(tampered, evidence)
    outcome = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, tampered, code=1)
    assert "invalid proof step" in outcome["diagnostic"]["message"]
    results["N03-proof-tampering"] = outcome["diagnostic"]

    # A forged constant or atom in width-tagged GF(2) CRC evidence is rejected.
    tampered_bits = work / "crc32-tampered-bits.proof.json"
    evidence = json.loads(sidecar(wasm, ".proof.json").read_bytes())
    step = next(s for s in evidence["obligations"] if s["obligation"] == "crc32_span.length-64.bit-byte-3")
    assert step["rule"]["rule"] == "same_bit_byte" and step["rule"]["width"] == 8
    lane = step["rule"]["bits"]["lanes"][0]
    if lane["xor"]:
        lane["xor"][0][2] ^= 1
    else:
        lane["constant"] = not lane["constant"]
    write_compact(tampered_bits, evidence)
    outcome = cli(tool, "audit", wasm, sidecar(wasm, ".layout.json"), LOCK, tampered_bits, code=1)
    assert "invalid proof step" in outcome["diagnostic"]["message"]
    results["N03-crc32-bit-proof-tampering"] = outcome["diagnostic"]

    # The bpp=4 lane-closed form is narrower than a full prefix sum: byte 63 at
    # len 64 has only the 16 atoms input[3,7,...,63]. Forging one coefficient is
    # rejected even though the obligation is a multi-atom affine expression.
    tampered4 = work / "sub4-tampered.proof.json"
    evidence = json.loads(sidecar(elf, ".proof.json").read_bytes())
    step = next(s for s in evidence["obligations"] if s["obligation"] == "sub4_span.length-64.byte-63")
    terms = step["rule"]["atom"]["terms"]
    assert len(terms) == 16
    assert [term[0]["index"] for term in terms] == list(range(3, CAP, 4))
    terms[0][1] = 2
    write_compact(tampered4, evidence)
    outcome = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, tampered4, code=1)
    assert "invalid proof step" in outcome["diagnostic"]["message"]
    results["N03-sub4-proof-tampering"] = outcome["diagnostic"]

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
