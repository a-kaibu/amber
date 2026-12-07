"""Acceptance harness for the png-zlib-stream custom package.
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
SOURCE = EXAMPLES / "png-zlib-stream.amber"
LOCK = EXAMPLES / "png-zlib-stream-contract-set.json"
CORPUS = EXAMPLES / "png-zlib-stream-corpus.json"


def oracle(data, stream_len):
    """Spec semantics in independent Python: validate the PNG envelope, the
    big-endian CRC32 over type and payload, the zlib stored envelope, and
    the Adler-style byte-pair trailer; output the payload row zero-padded
    to sixteen bytes with the validity flag, or all zeros when invalid."""
    payload_len = stream_len - 23
    zstream_len = stream_len - 12
    crc = 0xFFFFFFFF
    for pos in range(4, 8 + zstream_len):
        crc ^= data[pos]
        for _ in range(8):
            low = crc & 1
            mask = (-low) & 0xFFFFFFFF
            crc = ((crc >> 1) ^ (mask & 0xEDB88320)) & 0xFFFFFFFF
    crc ^= 0xFFFFFFFF
    valid = 1
    fixed = [0, 0, 0, zstream_len, 0x49, 0x44, 0x41, 0x54]
    for index, expected in enumerate(fixed):
        if data[index] != expected:
            valid = 0
    tail = [(crc >> 24) & 0xFF, (crc >> 16) & 0xFF, (crc >> 8) & 0xFF, crc & 0xFF]
    for offset in range(4):
        if data[8 + zstream_len + offset] != tail[offset]:
            valid = 0
    zfixed = [0x78, 0x01, 0x01, payload_len, 0, 0xFF - payload_len, 0xFF]
    for index, expected in enumerate(zfixed):
        if data[8 + index] != expected:
            valid = 0
    a, b = 1, 0
    for i in range(payload_len):
        a = (a + data[15 + i]) & 0xFFFFFFFF
        b = (b + a) & 0xFFFFFFFF
    ck = [(b >> 8) & 0xFF, b & 0xFF, (a >> 8) & 0xFF, a & 0xFF]
    for offset in range(4):
        if data[15 + payload_len + offset] != ck[offset]:
            valid = 0
    row = []
    for p in range(16):
        byte = data[15 + p] if p < payload_len and valid else 0
        row.append(byte)
    row.append(valid)
    return row


def mutate(data):
    at = data.find(bytes([0x41, 0xC9, 0x00]))  # i32.const 73 (signed LEB128)
    assert at >= 0, "mutation immediate not found in wasm artifact"
    data[at + 1] = 0xCA


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    artifacts = build_targets(args.tool, SOURCE, out, "amber-png-zlib-stream")
    verify_targets(args.tool, args.prover, LOCK, artifacts, out, timeout=600)

    corpus = json.loads(CORPUS.read_bytes())
    cases = [
        {"len": case["len"], "data": list(bytes.fromhex(case["source"]))}
        for case in corpus["custom"]["png_zlib_stream"]["cases"]
    ]

    model_inputs = []
    for case in cases:
        source = list(case["data"]) + [0] * (64 - len(case["data"]))
        model_inputs.append({
            "input": "custom", "entry": "png_zlib_stream", "len": case["len"],
            "source": source, "prior_output": [0x93] * 64,
        })
    model_outputs = run_models(args.tool, LOCK, artifacts, out, model_inputs)

    runner_cases = []
    for i, case in enumerate(cases):
        source = list(case["data"]) + [0] * (64 - len(case["data"]))
        runner_cases.append({
            "input": "custom", "entry": "png_zlib_stream", "len": case["len"],
            "src": 1024, "dst": 0, "source": source,
            "prior_output": [0x93] * 64, "expected_output": model_outputs[i],
        })
    results = run_wasm_engine(args.node, artifacts["wasm32-core"], runner_cases, out)

    failures = 0
    for i, (result, case) in enumerate(zip(results, cases)):
        want = oracle(case["data"], case["len"])
        if result["output"][:17] != want or not all(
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
            "input": "custom", "entry": "png_zlib_stream", "len": case["len"],
            "source": list(case["data"]), "prior_output": [0x93] * 64,
            "src": 65536 if i % 2 else 0, "dst": 0 if i % 2 else 65536,
        })
    run_linux_engine(None, artifacts, linux_rows, model_outputs, LOCK, CORPUS, out)

    run_gate(args.tool, out, LOCK, CORPUS)
    run_mutation_test(
        args.tool, args.prover, args.node, LOCK, artifacts, out,
        "png-zlib-stream-type74.wasm", mutate,
    )
    print("png-zlib-stream acceptance: all checks passed")


if __name__ == "__main__":
    main()
