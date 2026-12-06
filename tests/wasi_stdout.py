import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "examples/wasi-stdout-contract-set.json"
CORPUS = ROOT / "examples/wasi-stdout-corpus.json"
SOURCE = ROOT / "examples/wasi-stdout.amber"
RUNNER = ROOT / "tests/wasi-runner.mjs"
ENV = {**os.environ, "PATH": ""}

EXPECTED_REQUEST = {"event": "wasi_fd_write", "fd": 1, "iovs": 0, "iovs_len": 2, "nwritten": 16}
EXPECTED_PREMISES = [
    "wasi-preview1-fd_write-scalar-abi-i32-i32-i32-i32-to-i32",
    "wasi-preview1-fd_write-errno-result-zero-extended-valid-tag-0-to-76",
    "wasi-one-page-memory-image-data0-34-ciovec0-buf24-len6-ciovec1-buf30-len5-nwritten16-zero20-23-payload24-amber-wasi-newline-zero35-65535-le",
    "no-external-memory-mutation-before-_start",
    "host-memory-writes-at-most-u32le-nwritten-cell-16-for-this-call",
    "fd_write-returns-once-without-guest-reentrancy",
]
PROFILE = {
    "machine": "wasm-core-wasi-2iov-errno-guard-v1",
    "abi": "wasi-preview1-fd-write-2iov-errno-guard-v1",
    "loader": "wasm-module-wasi-2iov-errno-guard-v1",
}
CONTRACT = "wasi.stdout-fd-write-2iov-errno-guard.v1"


def expected_outcome(errno, events=None):
    return {
        "host_events": [EXPECTED_REQUEST] if events is None else events,
        "termination": "return" if errno == 0 else "trap",
    }


def input_case(errno):
    return {"input": "wasi_stdout", "errno": errno}


def obligation_id(errno):
    return f"wasi_start.errno-{errno}.fd-write-errno-guard"


def write(file, value):
    file.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def checksum(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def execute(command, expected=0, timeout=20, env=ENV):
    outcome = subprocess.run([str(arg) for arg in command], env=env, capture_output=True, timeout=timeout)
    assert outcome.returncode == expected, (command, outcome.returncode, outcome.stdout, outcome.stderr)
    return outcome.stdout


def cli(tool, *arguments, code=0):
    return json.loads(execute([tool, *arguments], expected=code))


def sidecar(file, suffix):
    return Path(str(file) + suffix)


def receipt(path, layout, target, tag, runner, environment, count):
    write(sidecar(path, f".{tag}.json"), {
        "schema": "amber-machine-test-v3",
        "model_release": json.loads(sidecar(path, ".proof.json").read_bytes())["binding"]["model_release"],
        "artifact": checksum(path),
        "layout": checksum(layout),
        "target": target,
        "expected_contract_set": checksum(LOCK),
        "runner": runner,
        "environment": environment,
        "corpus": checksum(CORPUS),
        "test": "passed",
        "cases": count,
    })


def uleb(value):
    out = bytearray()
    while True:
        byte = value & 0x7f
        value >>= 7
        if value:
            out.append(byte | 0x80)
        else:
            out.append(byte)
            return bytes(out)


def read_uleb(data, offset):
    value = 0
    shift = 0
    while True:
        byte = data[offset]
        offset += 1
        value |= (byte & 0x7f) << shift
        if not byte & 0x80:
            return value, offset
        shift += 7


def sections(data):
    assert data[:8] == b"\0asm\x01\0\0\0"
    output = []
    offset = 8
    while offset < len(data):
        section_id = data[offset]
        size, at = read_uleb(data, offset + 1)
        end = at + size
        output.append((section_id, data[at:end]))
        offset = end
    assert offset == len(data)
    return output


def assemble(parts):
    data = bytearray(b"\0asm\x01\0\0\0")
    for section_id, payload in parts:
        data.extend((section_id,))
        data.extend(uleb(len(payload)))
        data.extend(payload)
    return bytes(data)


def without_import_section(data):
    return assemble((section_id, payload) for section_id, payload in sections(data) if section_id != 2)


def with_extra_import(data):
    parts = []
    for section_id, payload in sections(data):
        if section_id == 2:
            assert payload[0] == 1
            module = b"wasi_snapshot_preview1"
            field = b"args_get"
            entry = uleb(len(module)) + module + uleb(len(field)) + field + b"\x00\x01"
            payload = b"\x02" + payload[1:] + entry
        parts.append((section_id, payload))
    return assemble(parts)


def with_memory_growth(data):
    parts = []
    for section_id, payload in sections(data):
        if section_id == 5:
            assert payload == b"\x01\x01\x01\x01"
            payload = b"\x01\x01\x01\x02"
        if section_id == 10:
            assert payload[0] == 1
            size, at = read_uleb(payload, 1)
            assert at + size == len(payload)
            body = payload[at:]
            assert body.endswith(b"\x0b")
            body = body[:-1] + b"\x41\x01\x40\x00\x1a\x0b"
            payload = b"\x01" + uleb(len(body)) + body
        parts.append((section_id, payload))
    return assemble(parts)


def positive(tool, prover, node, work):
    artifact = work / "wasi-stdout.wasm"
    checked = cli(tool, "check", SOURCE)
    assert checked["proof"] == "unknown" and checked["detail"]["checked"] is True
    built = cli(tool, "build", SOURCE, "wasm32-core", artifact)
    assert built["proof"] == "unknown" and built["detail"]["size"] == artifact.stat().st_size
    layout = sidecar(artifact, ".layout.json")
    proof = sidecar(artifact, ".proof.json")
    verified = cli(tool, "verify", artifact, layout, LOCK, prover, proof)
    assert verified["proof"] == "verified" and verified["test"] == "not_run"
    assert verified["detail"]["obligations"] == 77
    binding = verified["detail"]["binding"]
    guarantees = binding["guarantees"]
    assert binding["stage"] == "wasi_stdout" and binding["target"] == "wasm32-core"
    assert binding["profile"] == PROFILE
    assert guarantees["scope"] == "whole_program"
    assert guarantees["contracts"] == {"wasi_start": CONTRACT}
    assert guarantees["external"] == ["wasi_preview1.fd_write.stdout"]
    assert guarantees["premises"] == EXPECTED_PREMISES
    assert guarantees["max_buffer"] == 0 and guarantees["representation"] is None

    record = json.loads(proof.read_bytes())
    assert record["schema"] == "amber-machine-proof-v19"
    assert record["evidence_format"] == "amber-machine-evidence-v19"
    assert record["bitvectors"] == []
    assert len(record["obligations"]) == 77
    steps = record["obligations"]
    assert [step["rule"]["errno"] for step in steps] == list(range(77))
    assert [step["obligation"] for step in steps] == [obligation_id(errno) for errno in range(77)]
    for errno, step in enumerate(steps):
        assert step["rule"] == {
            "rule": "checked_wasi_errno_case",
            "errno": errno,
            "outcome": expected_outcome(errno),
        }

    audited = cli(tool, "audit", artifact, layout, LOCK, proof)
    assert audited["proof"] == "verified" and audited["detail"]["obligations"] == 77

    for errno in range(77):
        case = work / f"input-{errno}.json"
        write(case, input_case(errno))
        model = cli(tool, "model", artifact, layout, LOCK, case)
        assert model["detail"] == {
            "errno": errno,
            "host_events": [EXPECTED_REQUEST],
            "termination": "return" if errno == 0 else "trap",
            "nwritten": "unobserved",
        }
    bad_case = work / "input-77.json"
    write(bad_case, input_case(77))
    rejected = cli(tool, "model", artifact, layout, LOCK, bad_case, code=1)
    assert rejected["proof"] == "error" and "errno" in rejected["diagnostic"]["message"]

    engine = json.loads(execute([node, RUNNER, artifact]))
    assert engine["schema"] == "amber-wasi-stdout-engine-v3" and engine["test"] == "passed"
    assert engine["events"] == [{
        "module": "wasi_snapshot_preview1",
        "field": "fd_write",
        "fd": 1,
        "iovs": 0,
        "iovs_len": 2,
        "nwritten": 16,
        "iovecs": [{"buf": 24, "buf_len": 6}, {"buf": 30, "buf_len": 5}],
        "payload_hex": b"amber-wasi\n".hex(),
        "nwritten_before_hex": "00000000",
        "nwritten_after_hex": "0b000000",
    }]
    assert engine["errno"] == 0 and engine["termination"] == "return"
    assert engine["output_delivery"] == "not_claimed"
    assert engine["memory_mutation_footprint"] == [{"offset": 16, "length": 4}]
    assert all(change["offset"] >= 16 and change["offset"] + change["length"] <= 20 for change in engine["memory_mutations"])
    for errno in range(1, 77):
        nonzero = json.loads(execute([node, RUNNER, artifact, str(errno)]))
        assert nonzero["test"] == "passed" and nonzero["errno"] == errno
        assert nonzero["termination"] == "trap" and len(nonzero["events"]) == 1
        assert nonzero["events"][0]["fd"] == 1 and nonzero["events"][0]["nwritten_after_hex"] == "00000000"
        assert nonzero["memory_mutations"] == [] and nonzero["memory_mutation_footprint"] == []

    receipt(artifact, layout, "wasm32-core", "model", "amber-model", platform.platform(), 77)
    node_info = execute([node, "--version"]).decode().strip()
    receipt(artifact, layout, "wasm32-core", "engine", "node-wasi-stdout-errno-guard", node_info, 77)
    gated = cli(tool, "gate", work, LOCK, CORPUS)
    assert gated["proof"] == "verified" and gated["test"] == "passed"
    assert gated["detail"]["wasm32-core"]["obligations"] == 77

    engine_receipt = sidecar(artifact, ".engine.json")
    engine_data = json.loads(engine_receipt.read_text(encoding="utf-8"))
    tampered = dict(engine_data)
    tampered["cases"] = 76
    write(engine_receipt, tampered)
    cli(tool, "gate", work, LOCK, CORPUS, code=1)
    write(engine_receipt, engine_data)
    return artifact, layout, proof


def source_program(work, name, body):
    source = work / f"{name}.amber"
    source.write_text(
        "package amber-wasi-stdout\n"
        f"contract {CONTRACT} = wasi-preview1-fd-write-2iov-errno-guard\n"
        "require_target wasm32-core\n\n"
        f"implementation wasm32-core wasi_start implements {CONTRACT} {{\n"
        + body
        + "  end @ 0b\n}\n",
        encoding="utf-8",
    )
    return source


REQUEST = (
    "  i32.const 1 @ 4101\n"
    "  i32.const 0 @ 4100\n"
    "  i32.const 2 @ 4102\n"
    "  i32.const 16 @ 4110\n"
    "  call_import wasi_snapshot_preview1.fd_write @ 1000\n"
)
GUARD = (
    "  i32.eqz @ 45\n"
    "  i32.eqz @ 45\n"
    "  if @ 0440\n"
    "  unreachable @ 00\n"
    "  end @ 0b\n"
)


def build_source(tool, work, name, body):
    source = source_program(work, name, body)
    mutant = work / f"{name}.wasm"
    cli(tool, "build", source, "wasm32-core", mutant)
    return mutant, sidecar(mutant, ".layout.json")


def check_replay(tool, mutant, layout, replay_path, errno):
    record = json.loads(replay_path.read_bytes())
    assert record["schema"] == "amber-machine-replay-v6"
    assert record["input"] == input_case(errno)
    replay = cli(tool, "replay", mutant, layout, LOCK, replay_path)
    assert replay["proof"] == "refuted" and replay["detail"] == {
        "input": input_case(errno),
        "model_replayed": True,
    }


def negatives(tool, prover, node, work, artifact, layout, proof):
    results = {}
    original = artifact.read_bytes()

    def verify_fail(mutant, mutant_layout, errno, name):
        outcome = cli(tool, "verify", mutant, mutant_layout, LOCK, prover, work / f"{name}.proof.json", code=1)
        assert outcome["proof"] == "refuted", outcome
        diagnostic = outcome["diagnostic"]
        assert diagnostic["obligation"] == obligation_id(errno), diagnostic
        replay_path = Path(outcome["detail"]["replay"])
        check_replay(tool, mutant, mutant_layout, replay_path, errno)
        if name == "drop-style-implementation":
            record = json.loads(replay_path.read_bytes())
            record["input"] = input_case(0 if errno else 1)
            tampered_replay = work / "tampered-errno.replay.json"
            write(tampered_replay, record)
            rejected = cli(tool, "replay", mutant, mutant_layout, LOCK, tampered_replay, code=1)
            assert rejected["proof"] == "error" and "counterexample" in rejected["diagnostic"]["message"]
            results["tampered-replay-errno"] = rejected["diagnostic"]
        results[name] = diagnostic
        return outcome

    # The old drop-only implementation is correct for errno zero but silently
    # returns for a failing host call. The first failing enumerated case is 1.
    for name, body in (
        ("drop-style-implementation", REQUEST + "  drop @ 1a\n"),
        ("unreachable-replaced-with-nop", REQUEST + GUARD.replace("  unreachable @ 00\n", "  nop @ 01\n")),
        ("unreachable-removed", REQUEST + GUARD.replace("  unreachable @ 00\n", "")),
    ):
        mutant, mutant_layout = build_source(tool, work, name, body)
        verify_fail(mutant, mutant_layout, 1, name)
        observed = json.loads(execute([node, RUNNER, mutant, "1"], expected=1))
        assert observed["test"] == "failed" and "expected termination trap" in observed["error"]

    # Losing one eqz inverts the guard: errno zero traps instead of returning.
    inverted_body = REQUEST + GUARD.replace("  i32.eqz @ 45\n  i32.eqz @ 45\n", "  i32.eqz @ 45\n")
    mutant, mutant_layout = build_source(tool, work, "missing-one-eqz-inverted-guard", inverted_body)
    verify_fail(mutant, mutant_layout, 0, "missing-one-eqz-inverted-guard")

    # Arithmetic on errno now has concrete per-case semantics. Adding zero is an
    # identity and remains verifiable rather than being rejected as unspecified.
    arithmetic, arithmetic_layout = build_source(
        tool, work, "errno-arithmetic-identity",
        REQUEST + "  i32.const 0\n  i32.add\n" + GUARD,
    )
    arithmetic_outcome = cli(tool, "verify", arithmetic, arithmetic_layout, LOCK, prover, work / "errno-arithmetic-identity.proof.json")
    assert arithmetic_outcome["proof"] == "verified" and arithmetic_outcome["detail"]["obligations"] == 77
    results["errno-arithmetic-identity"] = {"proof": "verified", "obligations": 77}

    # Spec-valid dead code after unreachable remains part of the artifact and is
    # validated, but execution of the explicit trap is unchanged. The nested dead
    # if starts a fresh validation frame and becomes polymorphic only at its own
    # unreachable instruction.
    dead_code_body = REQUEST + (
        "  i32.eqz @ 45\n"
        "  i32.eqz @ 45\n"
        "  if @ 0440\n"
        "  i32.const 7\n"
        "  unreachable @ 00\n"
        "  i32.add\n"
        "  drop @ 1a\n"
        "  if @ 0440\n"
        "  unreachable @ 00\n"
        "  i32.add\n"
        "  drop @ 1a\n"
        "  end @ 0b\n"
        "  end @ 0b\n"
    )
    dead_code, dead_code_layout = build_source(tool, work, "stack-polymorphic-dead-code", dead_code_body)
    dead_code_outcome = cli(tool, "verify", dead_code, dead_code_layout, LOCK, prover, work / "stack-polymorphic-dead-code.proof.json")
    assert dead_code_outcome["proof"] == "verified" and dead_code_outcome["detail"]["obligations"] == 77
    results["stack-polymorphic-dead-code"] = {"proof": "verified", "obligations": 77}

    # A direct success guard is equivalent: errno zero returns early, while a
    # nonzero errno skips that frame and reaches the explicit trap.
    direct_guard_body = REQUEST + (
        "  i32.eqz @ 45\n"
        "  if @ 0440\n"
        "  return @ 0f\n"
        "  end @ 0b\n"
        "  unreachable @ 00\n"
    )
    direct_guard, direct_guard_layout = build_source(tool, work, "direct-return-guard", direct_guard_body)
    direct_guard_outcome = cli(tool, "verify", direct_guard, direct_guard_layout, LOCK, prover, work / "direct-return-guard.proof.json")
    assert direct_guard_outcome["proof"] == "verified" and direct_guard_outcome["detail"]["obligations"] == 77
    results["direct-return-guard"] = {"proof": "verified", "obligations": 77}

    for variant in (dead_code, direct_guard):
        for errno, termination in ((0, "return"), (1, "trap")):
            observed = json.loads(execute([node, RUNNER, variant, str(errno)]))
            assert observed["test"] == "passed" and observed["termination"] == termination
            if termination == "trap":
                assert observed["trap_message"] == "unreachable"

    # Wrong fixed request scalars violate the ordered host-event part of every outcome.
    pattern = bytes((0x41, 1, 0x41, 0, 0x41, 2, 0x41, 16, 0x10, 0, 0x45, 0x45, 0x04, 0x40, 0x00, 0x0b, 0x0b))
    code = original.index(pattern)
    scalar_offsets = {
        "wrong-fd": (code + 1, 2),
        "wrong-iovec-pointer": (code + 3, 4),
        "wrong-iovec-count": (code + 5, 0),
        "wrong-nwritten-pointer": (code + 7, 0),
    }
    for name, (offset, value) in scalar_offsets.items():
        mutant = work / f"{name}.wasm"
        data = bytearray(original)
        data[offset] = value
        mutant.write_bytes(data)
        verify_fail(mutant, layout, 0, name)
        if name == "wrong-fd":
            observed = json.loads(execute([node, RUNNER, mutant]))
            assert observed["events"][0]["fd"] == 2

    # Missing and duplicated calls violate the exactly-one ordered host event.
    missing, missing_layout = build_source(tool, work, "missing-host-event", "  nop @ 01\n")
    verify_fail(missing, missing_layout, 0, "missing-host-event")
    extra_body = REQUEST + "  drop @ 1a\n" + REQUEST + GUARD
    extra, extra_layout = build_source(tool, work, "extra-host-event", extra_body)
    verify_fail(extra, extra_layout, 0, "extra-host-event")
    extra_event_engine = json.loads(execute([node, RUNNER, extra], expected=1))
    assert extra_event_engine["test"] == "failed" and "exactly one" in extra_event_engine["error"]

    # Linear-memory access remains outside the proof model, even though errno is concrete.
    memory_body = REQUEST + "  i32.load8_u 0\n" + GUARD
    memory_access, memory_layout = build_source(tool, work, "guest-memory-access", memory_body)
    outcome = cli(tool, "verify", memory_access, memory_layout, LOCK, prover, work / "guest-memory-access.proof.json", code=1)
    assert outcome["proof"] == "unsupported" and outcome["diagnostic"]["obligation"] == "address-origin"
    results["guest-memory-access"] = outcome["diagnostic"]

    # The engine still rejects guest writes outside the host nwritten footprint.
    write_body = REQUEST + GUARD + "  i32.const 20\n  i32.const 88\n  i32.store8 0\n"
    guest_write, _ = build_source(tool, work, "guest-memory-write", write_body)
    rejected = json.loads(execute([node, RUNNER, guest_write], expected=1))
    assert rejected["test"] == "failed" and "footprint exceeds" in rejected["error"]
    results["guest-memory-write-footprint"] = {"status": "failed", "message": rejected["error"]}

    # Artifact/profile mutations remain fail-closed.
    payload = work / "payload-mutation.wasm"
    data = original.replace(b"amber-wasi\n", b"xmber-wasi\n")
    assert data != original
    payload.write_bytes(data)
    outcome = cli(tool, "verify", payload, layout, LOCK, prover, work / "payload.proof.json", code=1)
    assert outcome["proof"] == "unsupported" and outcome["diagnostic"]["obligation"] == "artifact-profile"
    results["payload-data-mutation"] = outcome["diagnostic"]

    image = bytes.fromhex("18000000060000001e000000050000000000000000000000" + b"amber-wasi\n".hex())
    image_at = original.index(image)
    for name, offset, value, message in (
        ("runner-payload-out-of-bounds", 4, (65535).to_bytes(4, "little"), "outside linear memory"),
        ("runner-payload-overlaps-nwritten", 0, (16).to_bytes(4, "little"), "overlaps the nwritten cell"),
    ):
        mutant = work / f"{name}.wasm"
        data = bytearray(original)
        data[image_at + offset:image_at + offset + 4] = value
        mutant.write_bytes(data)
        rejected = json.loads(execute([node, RUNNER, mutant], expected=1))
        assert rejected["test"] == "failed" and message in rejected["error"]
        results[name] = {"status": "failed", "message": rejected["error"]}

    missing_import = work / "missing-import.wasm"
    missing_import.write_bytes(without_import_section(original))
    outcome = cli(tool, "verify", missing_import, layout, LOCK, prover, work / "missing-import.proof.json", code=1)
    assert outcome["proof"] == "unsupported" and outcome["diagnostic"]["obligation"] == "artifact-profile"
    results["missing-import"] = outcome["diagnostic"]

    extra_import = work / "extra-import.wasm"
    extra_import.write_bytes(with_extra_import(original))
    outcome = cli(tool, "verify", extra_import, layout, LOCK, prover, work / "extra-import.proof.json", code=1)
    assert outcome["proof"] == "unsupported" and outcome["diagnostic"]["obligation"] == "artifact-profile"
    results["extra-import"] = outcome["diagnostic"]
    rejected = json.loads(execute([node, RUNNER, extra_import], expected=1))
    assert rejected["test"] == "failed" and "singleton" in rejected["error"]

    wrong_export = work / "wrong-export.wasm"
    data = original.replace(b"_start", b"xstart")
    assert data != original
    wrong_export.write_bytes(data)
    outcome = cli(tool, "verify", wrong_export, layout, LOCK, prover, work / "wrong-export.proof.json", code=1)
    assert outcome["proof"] == "unsupported" and outcome["diagnostic"]["obligation"] == "artifact-profile"
    results["wrong-export"] = outcome["diagnostic"]

    # Copying a valid errno-zero step over another errno case is not evidence.
    tampered = work / "tampered-cross-errno.proof.json"
    evidence = json.loads(proof.read_bytes())
    copied = dict(evidence["obligations"][0])
    target = evidence["obligations"][1]
    for key in ("obligation", "entry", "offset", "length", "depends_on"):
        if key in target:
            copied[key] = target[key]
        else:
            copied.pop(key, None)
    evidence["obligations"][1] = copied
    write(tampered, evidence)
    error = cli(tool, "audit", artifact, layout, LOCK, tampered, code=1)["diagnostic"]
    assert "invalid proof step" in error["message"]
    results["tampered-proof-copied-across-errno-cases"] = error

    # The controlled host oracle is the closed Preview1 errno domain.
    for bad in ("77", "65536"):
        rejected = json.loads(execute([node, RUNNER, artifact, bad], expected=1))
        assert rejected["test"] == "failed" and "0..=76" in rejected["error"]
    results["out-of-range-controlled-errno"] = {"status": "failed", "values": [77, 65536]}

    grown = work / "memory-growth.wasm"
    grown.write_bytes(with_memory_growth(artifact.read_bytes()))
    rejected = json.loads(execute([node, RUNNER, grown, "0"], expected=1))
    assert rejected["test"] == "failed" and "linear memory size changed" in rejected["error"]
    results["memory-growth-runner-oracle"] = {"status": "failed"}

    policy = json.loads(LOCK.read_bytes())
    for key in ("machine", "abi", "loader"):
        modified = work / f"wrong-{key}-contract-set.json"
        old = policy["targets"]["wasm32-core"][key]
        policy["targets"]["wasm32-core"][key] = "invented"
        write(modified, policy)
        outcome = cli(tool, "verify", artifact, layout, modified, prover, work / "policy.proof.json", code=1)
        assert outcome["proof"] == "unsupported"
        results[f"wrong-{key}-profile"] = outcome["diagnostic"]
        policy["targets"]["wasm32-core"][key] = old

    write(work / "negative-results.json", results)


def main():
    parser = argparse.ArgumentParser()
    for flag in ("tool", "prover", "node", "out"):
        parser.add_argument(f"--{flag}", required=True, type=Path)
    args = parser.parse_args()
    work = args.out.resolve()
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)
    artifact, layout, proof = positive(args.tool.resolve(), args.prover.resolve(), args.node.resolve(), work)
    negatives(args.tool.resolve(), args.prover.resolve(), args.node.resolve(), work, artifact, layout, proof)
    print("WASI stdout fd_write errno-guard proof, offline audit, release gate, model, Node engine, and mutation negatives passed")
    print("Linux execution not_run: this stage intentionally has no native target")


if __name__ == "__main__":
    main()
