import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "examples/wasi-stdout-contract-set.json"
CORPUS = ROOT / "examples/wasi-stdout-corpus.json"
SOURCE = ROOT / "examples/wasi-stdout.amber"
RUNNER = ROOT / "tests/wasi-runner.mjs"
ENV = {**os.environ, "PATH": ""}

EXPECTED_REQUEST = {"event": "wasi_fd_write", "fd": 1, "iovs": 0, "iovs_len": 1, "nwritten": 8}
EXPECTED_PREMISES = [
    "wasi-preview1-fd_write-scalar-abi-i32-i32-i32-i32-to-i32",
    "wasi-one-page-memory-image-data0-26-ciovec0-buf16-len11-nwritten8-zero12-15-payload16-amber-wasi-newline-zero27-65535-le",
    "no-external-memory-mutation-before-_start",
    "host-writes-at-most-u32le-nwritten-cell-8-for-this-call",
]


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
    binding = verified["detail"]["binding"]
    guarantees = binding["guarantees"]
    assert binding["stage"] == "wasi_stdout" and binding["target"] == "wasm32-core"
    assert binding["profile"] == {
        "machine": "wasm-core-wasi-stdout-fixed-v1",
        "abi": "wasi-preview1-fd-write-fixed-request-v1",
        "loader": "wasm-module-wasi-stdout-fixed-v1",
    }
    assert guarantees["scope"] == "whole_program"
    assert guarantees["contracts"] == {"wasi_start": "wasi.stdout-fixed-request.v1"}
    assert guarantees["external"] == ["wasi_preview1.fd_write.stdout"]
    assert guarantees["premises"] == EXPECTED_PREMISES
    assert guarantees["max_buffer"] == 0 and guarantees["representation"] is None

    record = json.loads(proof.read_bytes())
    assert record["schema"] == "amber-machine-proof-v10"
    assert record["evidence_format"] == "amber-machine-evidence-v10"
    assert record["bitvectors"] == []
    assert len(record["obligations"]) == 1
    step = record["obligations"][0]
    assert step["obligation"] == "wasi_start.stdout-fixed-request"
    assert step["rule"] == {"rule": "checked_host_event", "request": EXPECTED_REQUEST}

    audited = cli(tool, "audit", artifact, layout, LOCK, proof)
    assert audited["proof"] == "verified" and audited["detail"]["obligations"] == 1

    case = work / "input.json"
    write(case, {"input": "wasi_stdout"})
    model = cli(tool, "model", artifact, layout, LOCK, case)
    assert model["detail"] == {
        "errno": "unobserved",
        "host_events": [EXPECTED_REQUEST],
        "nwritten": "unobserved",
    }

    engine = json.loads(execute([node, RUNNER, artifact]))
    assert engine["schema"] == "amber-wasi-stdout-engine-v1" and engine["test"] == "passed"
    assert engine["events"] == [{
        "module": "wasi_snapshot_preview1",
        "field": "fd_write",
        "fd": 1,
        "iovs": 0,
        "iovs_len": 1,
        "nwritten": 8,
        "iovecs": [{"buf": 16, "buf_len": 11}],
        "payload_hex": b"amber-wasi\n".hex(),
        "nwritten_before_hex": "00000000",
        "nwritten_after_hex": "0b000000",
    }]
    assert engine["errno"] == 0 and engine["output_delivery"] == "not_claimed"
    assert engine["memory_mutation_footprint"] == [{"offset": 8, "length": 4}]
    assert all(change["offset"] >= 8 and change["offset"] + change["length"] <= 12 for change in engine["memory_mutations"])
    nonzero = json.loads(execute([node, RUNNER, artifact, "28"]))
    assert nonzero["test"] == "passed" and nonzero["errno"] == 28 and nonzero["events"] == engine["events"]
    return artifact, layout, proof


def source_variant(work, name, replacement):
    source = work / f"{name}.amber"
    text = SOURCE.read_text(encoding="utf-8").replace("  drop @ 1a\n", replacement)
    assert text != SOURCE.read_text(encoding="utf-8")
    source.write_text(text, encoding="utf-8")
    return source


def negatives(tool, prover, node, work, artifact, layout, proof):
    results = {}
    original = artifact.read_bytes()
    pattern = bytes((0x41, 1, 0x41, 0, 0x41, 1, 0x41, 8, 0x10, 0, 0x1a, 0x0b))
    code = original.index(pattern)
    scalar_offsets = {
        "wrong-fd": (code + 1, 2),
        "wrong-iovec-pointer": (code + 3, 4),
        "wrong-iovec-count": (code + 5, 0),
        "wrong-nwritten-pointer": (code + 7, 0),
    }

    def verify(mutant, status, *extra):
        outcome = cli(tool, "verify", mutant, layout, LOCK, prover, work / "mutant.proof.json", *extra, code=1)
        assert outcome["proof"] == status, outcome
        return outcome

    for name, (offset, value) in scalar_offsets.items():
        mutant = work / f"{name}.wasm"
        data = bytearray(original)
        data[offset] = value
        mutant.write_bytes(data)
        outcome = verify(mutant, "refuted")
        diagnostic = outcome["diagnostic"]
        assert diagnostic["obligation"] == "wasi_start.stdout-fixed-request"
        replay_path = Path(outcome["detail"]["replay"])
        replay_record = json.loads(replay_path.read_bytes())
        assert replay_record["schema"] == "amber-machine-replay-v5"
        assert replay_record["input"] == {"input": "wasi_stdout"}
        replay = cli(tool, "replay", mutant, layout, LOCK, replay_path)
        assert replay["proof"] == "refuted" and replay["detail"] == {
            "input": {"input": "wasi_stdout"},
            "model_replayed": True,
        }
        if name == "wrong-fd":
            observed = json.loads(execute([node, RUNNER, mutant]))
            assert observed["events"][0]["fd"] == 2
        results[name] = diagnostic

    request_block = (
        "  i32.const 1 @ 4101\n"
        "  i32.const 0 @ 4100\n"
        "  i32.const 1 @ 4101\n"
        "  i32.const 8 @ 4108\n"
        "  call_import wasi_snapshot_preview1.fd_write @ 1000\n"
        "  drop @ 1a\n"
    )
    original_source = SOURCE.read_text(encoding="utf-8")
    for name, replacement in (
        ("missing-host-event", ""),
        ("extra-host-event", request_block + request_block),
    ):
        source = work / f"{name}.amber"
        source.write_text(original_source.replace(request_block, replacement), encoding="utf-8")
        mutant = work / f"{name}.wasm"
        cli(tool, "build", source, "wasm32-core", mutant)
        outcome = cli(tool, "verify", mutant, sidecar(mutant, ".layout.json"), LOCK, prover,
                      work / f"{name}.proof.json", code=1)
        assert outcome["proof"] == "refuted" and outcome["diagnostic"]["obligation"] == "host-event-sequence"
        results[name] = outcome["diagnostic"]
    extra_event_engine = json.loads(execute([node, RUNNER, work / "extra-host-event.wasm"], expected=1))
    assert extra_event_engine["test"] == "failed" and "exactly one" in extra_event_engine["error"]

    payload = work / "payload-mutation.wasm"
    data = original.replace(b"amber-wasi\n", b"xmber-wasi\n")
    assert data != original
    payload.write_bytes(data)
    error = verify(payload, "unsupported")["diagnostic"]
    assert error["obligation"] == "artifact-profile"
    results["payload-data-mutation"] = error

    image = bytes.fromhex(
        "100000000b0000000000000000000000" + b"amber-wasi\n".hex()
    )
    image_at = original.index(image)
    for name, offset, value, message in (
        ("runner-payload-out-of-bounds", 4, (65535).to_bytes(4, "little"), "outside linear memory"),
        ("runner-payload-overlaps-nwritten", 0, (8).to_bytes(4, "little"), "overlaps the nwritten cell"),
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
    error = verify(missing_import, "unsupported")["diagnostic"]
    assert error["obligation"] == "artifact-profile"
    results["missing-import"] = error

    extra_import = work / "extra-import.wasm"
    extra_import.write_bytes(with_extra_import(original))
    error = verify(extra_import, "unsupported")["diagnostic"]
    assert error["obligation"] == "artifact-profile"
    results["extra-import"] = error
    rejected = json.loads(execute([node, RUNNER, extra_import], expected=1))
    assert rejected["test"] == "failed" and "singleton" in rejected["error"]

    wrong_export = work / "wrong-export.wasm"
    data = original.replace(b"_start", b"xstart")
    assert data != original
    wrong_export.write_bytes(data)
    error = verify(wrong_export, "unsupported")["diagnostic"]
    assert error["obligation"] == "artifact-profile"
    results["wrong-export"] = error

    variants = {
        "errno-arithmetic": ("  i32.const 0\n  i32.add\n  drop\n", "machine-state"),
        "errno-control": ("  if\n  end\n", "machine-state"),
        "errno-memory": ("  i32.load8_u 0\n  drop\n", "address-origin"),
    }
    for name, (replacement, obligation) in variants.items():
        source = source_variant(work, name, replacement)
        mutant = work / f"{name}.wasm"
        cli(tool, "build", source, "wasm32-core", mutant)
        mutant_layout = sidecar(mutant, ".layout.json")
        outcome = cli(tool, "verify", mutant, mutant_layout, LOCK, prover, work / f"{name}.proof.json", code=1)
        assert outcome["proof"] == "unsupported" and outcome["diagnostic"]["obligation"] == obligation
        results[name] = outcome["diagnostic"]

    shape_variants = {
        "missing-drop": "",
        "type-mismatch-extra-drop": "  drop\n  drop\n",
    }
    for name, replacement in shape_variants.items():
        source = source_variant(work, name, replacement)
        mutant = work / f"{name}.wasm"
        cli(tool, "build", source, "wasm32-core", mutant)
        mutant_layout = sidecar(mutant, ".layout.json")
        outcome = cli(tool, "verify", mutant, mutant_layout, LOCK, prover, work / f"{name}.proof.json", code=1)
        assert outcome["proof"] == "unsupported" and outcome["diagnostic"]["obligation"] == "artifact-profile"
        results[name] = outcome["diagnostic"]

    guest_memory = source_variant(work, "guest-memory-access", "  drop\n  i32.const 0\n  i32.load8_u 0\n  drop\n")
    guest_wasm = work / "guest-memory-access.wasm"
    cli(tool, "build", guest_memory, "wasm32-core", guest_wasm)
    outcome = cli(tool, "verify", guest_wasm, sidecar(guest_wasm, ".layout.json"), LOCK, prover,
                  work / "guest-memory-access.proof.json", code=1)
    assert outcome["proof"] == "unsupported" and outcome["diagnostic"]["obligation"] == "address-origin"
    results["guest-memory-access"] = outcome["diagnostic"]

    guest_write = source_variant(work, "guest-memory-write", "  drop\n  i32.const 16\n  i32.const 88\n  i32.store8 0\n")
    guest_write_wasm = work / "guest-memory-write.wasm"
    cli(tool, "build", guest_write, "wasm32-core", guest_write_wasm)
    rejected = json.loads(execute([node, RUNNER, guest_write_wasm], expected=1))
    assert rejected["test"] == "failed" and "footprint exceeds" in rejected["error"]
    results["guest-memory-write-footprint"] = {"status": "failed", "message": rejected["error"]}

    tampered = work / "tampered-host-event.proof.json"
    evidence = json.loads(proof.read_bytes())
    evidence["obligations"][0]["rule"]["request"]["fd"] = 2
    write(tampered, evidence)
    error = cli(tool, "audit", artifact, layout, LOCK, tampered, code=1)["diagnostic"]
    assert "invalid proof step" in error["message"]
    results["tampered-host-event-proof"] = error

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
    print("WASI stdout fixed-request proof, offline audit, model, Node engine, and mutation negatives passed")
    print("Linux execution not_run: this stage intentionally has no native target")


if __name__ == "__main__":
    main()
