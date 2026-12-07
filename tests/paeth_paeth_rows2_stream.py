"""Acceptance harness for the migrated paeth-paeth-rows2-stream custom package: the
first built-in algorithm moved onto the user-defined package machinery.
Builds both targets from examples/paeth-paeth-rows2-stream.amber, verifies the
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
SOURCE = EXAMPLES / "paeth-paeth-rows2-stream.amber"
LOCK = EXAMPLES / "paeth-paeth-rows2-stream-contract-set.json"
CORPUS = EXAMPLES / "paeth-paeth-rows2-stream-corpus.json"


def oracle(data, stream_len):
    """Spec semantics in independent Python: validate the PNG signature and
    IHDR envelope (width is length-derived), both big-endian CRC32 checksums,
    the zlib stored envelope, the non-modular Adler-style trailer, and the
    scanline parity; reconstruct the sub-filtered first row and up-filtered second row zero-padded to sixteen
    bytes with the validity flag, or all zeros when invalid."""
    scanline_len = stream_len - 56
    width = (scanline_len - 2) // 2
    def crc32_of(pos, count):
        crc = 0xFFFFFFFF
        for at in range(pos, pos + count):
            crc ^= data[at]
            for _ in range(8):
                low = crc & 1
                mask = (-low) & 0xFFFFFFFF
                crc = ((crc >> 1) ^ (mask & 0xEDB88320)) & 0xFFFFFFFF
        return crc ^ 0xFFFFFFFF
    ihdr_crc = crc32_of(12, 17)
    idat_crc = crc32_of(37, 15 + scanline_len)
    valid = 1 if scanline_len % 2 == 0 else 0
    fixed = [
        (0, 0x89), (1, 0x50), (2, 0x4e), (3, 0x47), (4, 0x0d), (5, 0x0a), (6, 0x1a), (7, 0x0a),
        (8, 0), (9, 0), (10, 0), (11, 13), (12, 0x49), (13, 0x48), (14, 0x44), (15, 0x52),
        (16, 0), (17, 0), (18, 0), (19, width), (20, 0), (21, 0), (22, 0), (23, 2),
        (24, 8), (25, 0), (26, 0), (27, 0), (28, 0),
    ]
    for index, expected in fixed:
        if index < len(data) and data[index] != expected:
            valid = 0
    for b in range(4):
        if data[29 + b] != (ihdr_crc >> (24 - 8 * b)) & 0xFF:
            valid = 0
    for index, expected in [(33, 0), (34, 0), (35, 0), (36, 11 + scanline_len),
                            (37, 0x49), (38, 0x44), (39, 0x41), (40, 0x54)]:
        if data[index] != expected:
            valid = 0
    for b in range(4):
        if data[stream_len - 4 + b] != (idat_crc >> (24 - 8 * b)) & 0xFF:
            valid = 0
    for index, expected in [(41, 0x78), (42, 0x01), (43, 0x01), (44, scanline_len),
                            (45, 0), (46, 0xFF - scanline_len), (47, 0xFF), (48, 4)]:
        if data[index] != expected:
            valid = 0
    if data[49 + width] != 4:
        valid = 0
    a = 1
    b_acc = 0
    for index in range(scanline_len):
        a = (a + data[48 + index]) & 0xFFFFFFFF
        b_acc = (b_acc + a) & 0xFFFFFFFF
    trailer = [(b_acc >> 8) & 0xFF, b_acc & 0xFF, (a >> 8) & 0xFF, a & 0xFF]
    for b in range(4):
        if data[stream_len - 8 + b] != trailer[b]:
            valid = 0
    row = []
    prior = 0
    row0 = []
    for index in range(width):
        if index == 0:
            pixel = data[49 + index]
        else:
            pixel = (data[49 + index] + prior) & 0xFF
        prior = pixel
        row0.append(pixel)
        row.append((pixel if valid else 0) & 0xFF)
    left = 0
    for index in range(width):
        if index == 0:
            predictor = row0[0]
        else:
            a = left
            b = row0[index]
            c = row0[index - 1]
            pa = abs(b - c)
            pb = abs(a - c)
            pc = abs(a + b - 2 * c)
            if pa <= pb and pa <= pc:
                predictor = a
            elif pb <= pc:
                predictor = b
            else:
                predictor = c
        pixel = (data[50 + width + index] + predictor) & 0xFF
        left = pixel
        row.append((pixel if valid else 0) & 0xFF)
    while len(row) < 16:
        row.append(0)
    row.append(valid & 0xFF)
    return bytes(row)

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
    for target, name in [("x86-64-linux", "paeth-paeth-rows2.elf"), ("wasm32-core", "paeth-paeth-rows2.wasm")]:
        artifact = out / name
        report = cli(args.tool, "build", str(SOURCE), target, str(artifact), timeout=60)
        assert report["proof"] == "unknown", f"{target} build failed: {report}"
        artifacts[target] = artifact

    for target, artifact in artifacts.items():
        layout = out / f"{artifact.name}.layout.json"
        proof = Path(str(artifact) + ".proof.json")
        report = cli(
            args.tool, "verify", str(artifact), str(layout), str(LOCK),
            args.prover, str(proof), timeout=600,
        )
        assert report["proof"] == "verified", f"{target} not verified: {json.dumps(report)[:400]}"
        print(f"{target}: verified ({report['detail']['obligations']} obligations)")

    corpus = json.loads(CORPUS.read_bytes())
    cases = [
        {"len": case["len"], "data": list(bytes.fromhex(case["source"]))}
        for case in corpus["custom"]["paeth_paeth_rows2_stream"]["cases"]
    ]

    layout = out / "paeth-paeth-rows2.wasm.layout.json"
    model_outputs = []
    native_outputs = []
    elf_layout = out / (artifacts["x86-64-linux"].name + ".layout.json")
    for case in cases:
        source = list(case["data"]) + [0] * (64 - len(case["data"]))
        model_input = out / "model-input.json"
        model_input.write_text(json.dumps({
            "input": "custom", "entry": "paeth_paeth_rows2_stream", "len": case["len"],
            "source": source, "prior_output": [0x93] * 64,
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
            "input": "custom", "entry": "paeth_paeth_rows2_stream", "len": case["len"],
            "src": 1024, "dst": 0, "source": source,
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
        want = oracle(case["data"], case["len"])
        if result["output"][:17] != list(want) or not all(
            byte == 0x93 for byte in result["output"][17:]
        ):
            failures += 1
            print(f"oracle case {i}: got {result['output'][:17]} want {want}")
        if result["output"] != model_outputs[i]:
            failures += 1
            print(f"model case {i}: engine != model")
    assert failures == 0, f"{failures} execution cases disagree"
    print(f"wasm execution: {len(results)}/{len(results)} cases match model and oracle")

    node_info = subprocess.run(
        [args.node, "--version"], capture_output=True, text=True, check=True,
    ).stdout.strip()
    wasm_layout = out / "paeth-paeth-rows2.wasm.layout.json"
    receipt(artifacts["wasm32-core"], wasm_layout, LOCK, CORPUS,
            "wasm32-core", "model", "amber-model", platform.platform(), len(cases), out)
    receipt(artifacts["wasm32-core"], wasm_layout, LOCK, CORPUS,
            "wasm32-core", "engine", "node-webassembly", node_info, len(cases), out)
    elf_layout = out / "paeth-paeth-rows2.elf.layout.json"
    receipt(artifacts["x86-64-linux"], elf_layout, LOCK, CORPUS,
            "x86-64-linux", "model", "amber-model", platform.platform(), len(cases), out)
    print("execution receipts written")

    linux = platform.system() == "Linux"
    if linux:
        rows = []
        for i, case in enumerate(cases):
            rows.append({
                "input": "custom", "entry": "paeth_paeth_rows2_stream", "len": case["len"],
                "source": list(case["data"]), "prior_output": [0x93] * 64,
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
                print(f"linux case {i}: hardware != model")
        assert bad == 0, f"{bad} linux executions disagree with the model"
        receipt(artifacts["x86-64-linux"], elf_layout, LOCK, CORPUS,
                "x86-64-linux", "engine", "linux-x86-64", platform.platform(), len(cases), out)
        print(f"linux execution: {len(engine_rows)}/{len(engine_rows)} cases match the model")

    gate = cli(
        args.tool, "gate", str(out), str(LOCK), str(CORPUS),
        code=(0 if linux else 1), timeout=900,
    )
    assert gate["test"] == ("passed" if linux else "not_run"), gate
    print(f"release gate: {gate['test']}")

    # A semantic mutation inside the declared forms must refute, and the
    # mutant must genuinely misbehave in the real engine: corrupting the
    # IDAT type constant 73 in the validation makes valid streams reject.
    data = bytearray((out / "paeth-paeth-rows2.wasm").read_bytes())
    at = data.find(bytes([0x41, 0xC9, 0x00]))  # i32.const 73 (signed LEB128)
    assert at >= 0, "type immediate not found in wasm artifact"
    data[at + 1] = 0xCA
    mutant = out / "paeth-paeth-rows2-stream-type74.wasm"
    mutant.write_bytes(data)
    mutant_run = subprocess.run(
        [args.node, str(ROOT / "tests" / "wasm-runner.mjs"), str(mutant), str(out / "wasm-inputs.json")],
        capture_output=True, text=True, check=False,
    )
    assert mutant_run.returncode != 0, \
        "mutant memory effects match the model in the real engine?!"
    assert "TypeError" not in mutant_run.stderr, \
        f"mutant run failed on an input-format accident, not the memory comparison: {mutant_run.stderr[:200]}"
    proof = out / "proof-hdr121.json"
    report = cli(
        args.tool, "verify", str(mutant), str(out / "paeth-paeth-rows2.wasm.layout.json"),
        str(LOCK), args.prover, str(proof), code=1, timeout=600,
    )
    assert report["proof"] == "refuted", f"mutant not refuted: {json.dumps(report)[:400]}"
    print(f"wasm mutation: refuted at {report['diagnostic']['obligation']} with replay evidence")
    print("paeth-paeth-rows2-stream acceptance: all checks passed")


if __name__ == "__main__":
    main()
