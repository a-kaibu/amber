"""Acceptance harness for the migrated paeth-paeth-rows2-stream custom package.
Pipeline stages are shared in harness_common; what lives here is the
algorithm-specific corpus extraction, the independent oracle
transcription, and the mutation selection.
"""
import json
from pathlib import Path

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT
from harness_common import (
    parse_args, build_targets, verify_targets, run_models, run_wasm_engine,
    write_receipts, run_linux_engine, run_gate, run_mutation_test,
)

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


def mutate(data):
    at = data.find(bytes([0x41, 0xC9, 0x00]))  # i32.const 73 (signed LEB128)
    assert at >= 0, "mutation immediate not found in wasm artifact"
    data[at + 1] = 0xCA


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    artifacts = build_targets(args.tool, SOURCE, out, "amber-paeth-paeth-rows2")
    verify_targets(args.tool, args.prover, LOCK, artifacts, out, timeout=600)

    corpus = json.loads(CORPUS.read_bytes())
    cases = [
        {"len": case["len"], "data": list(bytes.fromhex(case["source"]))}
        for case in corpus["custom"]["paeth_paeth_rows2_stream"]["cases"]
    ]

    model_inputs = []
    for case in cases:
        source = list(case["data"]) + [0] * (64 - len(case["data"]))
        model_inputs.append({
            "input": "custom", "entry": "paeth_paeth_rows2_stream", "len": case["len"],
            "source": source, "prior_output": [0x93] * 64,
        })
    model_outputs = run_models(args.tool, LOCK, artifacts, out, model_inputs)

    runner_cases = []
    for i, case in enumerate(cases):
        source = list(case["data"]) + [0] * (64 - len(case["data"]))
        runner_cases.append({
            "input": "custom", "entry": "paeth_paeth_rows2_stream", "len": case["len"],
            "src": 1024, "dst": 0, "source": source,
            "prior_output": [0x93] * 64, "expected_output": model_outputs[i],
        })
    results = run_wasm_engine(args.node, artifacts["wasm32-core"], runner_cases, out)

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

    write_receipts(args.node, artifacts, LOCK, CORPUS, len(cases), out)

    linux_rows = []
    for i, case in enumerate(cases):
        linux_rows.append({
            "input": "custom", "entry": "paeth_paeth_rows2_stream", "len": case["len"],
            "source": list(case["data"]), "prior_output": [0x93] * 64,
            "src": 65536 if i % 2 else 0, "dst": 0 if i % 2 else 65536,
        })
    run_linux_engine(None, artifacts, linux_rows, model_outputs, LOCK, CORPUS, out)

    run_gate(args.tool, out, LOCK, CORPUS)
    run_mutation_test(
        args.tool, args.prover, args.node, LOCK, artifacts, out,
        "paeth-paeth-rows2-stream-type74.wasm", mutate,
    )
    print("paeth-paeth-rows2-stream acceptance: all checks passed")


if __name__ == "__main__":
    main()
