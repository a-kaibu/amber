import argparse
import json
from pathlib import Path
import platform
import random
import shutil
import struct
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
    crc32_chunk_lengths = sorted(set(corpus["crc32_chunk_lengths"]))
    avg_lengths = sorted(set(corpus["avg_lengths"]))
    paeth_lengths = sorted(set(corpus["paeth_lengths"]))
    avg4_lengths = sorted(set(corpus["avg4_lengths"]))
    paeth4_lengths = sorted(set(corpus["paeth4_lengths"]))

    def buffers():
        return {
            "src": 101,
            "dst": 203,
            "prev": 307,
            "source": list(rng.randbytes(CAP)),
            "previous": list(rng.randbytes(CAP)),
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
    assert crc32_chunk_lengths == [4, 5, 6, 8, 20, 64]
    png_types = [b"IHDR", b"IDAT", b"IEND", b"acTL", b"fcTL", b"fdAT"]
    for n, chunk_type in zip(crc32_chunk_lengths, png_types, strict=True):
        row = buffers()
        row["source"][:4] = chunk_type
        yield {"input": "crc32_chunk", "len": n, **row}
    for _ in range(corpus["crc32_chunk_random_cases"]):
        row = buffers()
        row["source"][:4] = [rng.randrange(ord("A"), ord("Z") + 1) for _ in range(4)]
        yield {"input": "crc32_chunk", "len": 4 + rng.randrange(CAP - 3), **row}
    assert avg_lengths == [0, 1, 2, 3, 16, 64]
    for n in avg_lengths:
        yield {"input": "avg", "len": n, **buffers()}
    for _ in range(corpus["avg_random_cases"]):
        yield {"input": "avg", "len": rng.randrange(CAP + 1), **buffers()}
    # Fixed nonzero previous-row cases make the new input visible even if a
    # random stream is changed or accidentally becomes zero.
    assert corpus["avg_fixed_previous_cases"] == 2
    for n, seed in [(3, 0x91), (CAP, 0x37)]:
        row = buffers()
        row["source"] = [0] * CAP
        row["previous"] = [((index * 29 + seed) % 251) + 1 for index in range(CAP)]
        yield {"input": "avg", "len": n, **row}
    assert paeth_lengths == [0, 1, 2, 3, 4, 16, 64]
    for n in paeth_lengths:
        yield {"input": "paeth", "len": n, **buffers()}
    for _ in range(corpus["paeth_random_cases"]):
        yield {"input": "paeth", "len": rng.randrange(CAP + 1), **buffers()}
    assert corpus["paeth_fixed_branch_cases"] == 1
    row = buffers()
    row["source"] = [100, 157, 216, 0] + row["source"][4:]
    row["previous"] = [0, 1, 100, 140] + row["previous"][4:]
    yield {"input": "paeth", "len": 4, **row}
    assert avg4_lengths == [0, 4, 8, 16, 64]
    for n in avg4_lengths:
        yield {"input": "avg4", "len": n, **buffers()}
    for _ in range(corpus["avg4_random_cases"]):
        yield {"input": "avg4", "len": 4 * rng.randrange(CAP // 4 + 1), **buffers()}
    assert paeth4_lengths == [0, 4, 8, 16, 64]
    for n in paeth4_lengths:
        yield {"input": "paeth4", "len": n, **buffers()}
    for _ in range(corpus["paeth4_random_cases"]):
        yield {"input": "paeth4", "len": 4 * rng.randrange(CAP // 4 + 1), **buffers()}
    for _ in range(corpus["png2_random_cases"]):
        yield {"input": "png2", "len": 16, **buffers()}
    assert corpus["png2_fixed_branch_cases"] == 1
    row = buffers()
    row["source"][0:4] = [0, 1, 99, 40]
    row["source"][16:20] = [100, 157, 216, 0]
    yield {"input": "png2", "len": 16, **row}

    # Across the first recurrence group, lane 0 chooses left, lane 1 chooses
    # up, and lane 2 chooses upper-left. The upper-left bytes live four positions
    # back, so this is also a wrong-lane regression oracle.
    assert corpus["paeth4_fixed_branch_cases"] == 1
    row = buffers()
    row["source"][0] = 100
    row["source"][1] = 255
    row["source"][2] = 216
    row["source"][4] = 157
    row["source"][5] = 0
    row["source"][6] = 0
    row["previous"][0] = 0
    row["previous"][1] = 1
    row["previous"][2] = 100
    row["previous"][4] = 1
    row["previous"][5] = 100
    row["previous"][6] = 140
    yield {"input": "paeth4", "len": 8, **row}


def oracle(row):
    if row["input"] == "add":
        return {"value": str((int(row["a"]) + int(row["b"])) % (1 << 64))}
    if row["input"] in ("crc32", "crc32_chunk"):
        crc = zlib.crc32(bytes(row["source"][: row["len"]])) & 0xffffffff
        return {"output": list(crc.to_bytes(4, "little")) + row["prior_output"][4:]}
    if row["input"] == "copy":
        return {"output": row["source"][: row["len"]] + row["prior_output"][row["len"]:]}
    if row["input"] == "avg":
        left = 0
        prefix = []
        for index, byte in enumerate(row["source"][: row["len"]]):
            left = (byte + (left + row["previous"][index]) // 2) % 256
            prefix.append(left)
        return {"output": prefix + row["prior_output"][row["len"]:]}
    if row["input"] == "paeth":
        left = 0
        prefix = []
        for index, byte in enumerate(row["source"][: row["len"]]):
            a = 0 if index == 0 else left
            b = row["previous"][index]
            c = 0 if index == 0 else row["previous"][index - 1]
            pa = abs(b - c)
            pb = abs(a - c)
            pc = abs(a + b - 2 * c)
            predictor = a if pa <= pb and pa <= pc else (b if pb <= pc else c)
            left = (byte + predictor) % 256
            prefix.append(left)
        return {"output": prefix + row["prior_output"][row["len"]:]}
    if row["input"] == "png2":
        total = 0
        previous = []
        for byte in row["source"][:16]:
            total = (total + byte) % 256
            previous.append(total)
        left = 0
        row1 = []
        for index, byte in enumerate(row["source"][16:32]):
            a = 0 if index == 0 else left
            b = previous[index]
            c = 0 if index == 0 else previous[index - 1]
            pa = abs(b - c); pb = abs(a - c); pc = abs(a + b - 2 * c)
            predictor = a if pa <= pb and pa <= pc else (b if pb <= pc else c)
            left = (byte + predictor) % 256
            row1.append(left)
        return {"output": previous + row1 + row["prior_output"][32:]}
    if row["input"] == "avg4":
        lanes = [0, 0, 0, 0]
        prefix = []
        for index, byte in enumerate(row["source"][: row["len"]]):
            lane = index % 4
            left = 0 if index < 4 else lanes[lane]
            lanes[lane] = (byte + (left + row["previous"][index]) // 2) % 256
            prefix.append(lanes[lane])
        return {"output": prefix + row["prior_output"][row["len"]:]}
    if row["input"] == "paeth4":
        lanes = [0, 0, 0, 0]
        prefix = []
        for index, byte in enumerate(row["source"][: row["len"]]):
            lane = index % 4
            a = 0 if index < 4 else lanes[lane]
            b = row["previous"][index]
            c = 0 if index < 4 else row["previous"][index - 4]
            pa = abs(b - c)
            pb = abs(a - c)
            pc = abs(a + b - 2 * c)
            predictor = a if pa <= pb and pa <= pc else (b if pb <= pc else c)
            lanes[lane] = (byte + predictor) % 256
            prefix.append(lanes[lane])
        return {"output": prefix + row["prior_output"][row["len"]:]}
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
    data = {key: value for key, value in row.items() if key not in ("src", "dst", "prev")}
    if data["input"] not in ("avg", "paeth", "avg4", "paeth4", "up"):
        data.pop("previous", None)
    return data


def write_compact(file, value):
    file.write_text(json.dumps(value, separators=(",", ":")) + chr(10), encoding="utf-8")


P3_OBJECT_LOADER = "elf64-amber-p3sub-relobj-pc32-v1"


def composition_plan(
    path,
    objects,
    workspace,
    schema="amber-object-composition-v2",
    stage="p3_sub",
    object_loader=P3_OBJECT_LOADER,
    output_format="executable",
):
    plan = {
        "schema": schema,
        "stage": stage,
        "target": "x86-64-linux",
        "object_loader": object_loader,
        "output_format": output_format,
        "objects": objects,
    }
    if workspace is not None:
        plan["workspace"] = workspace
    write(path, plan)


def check_object_composition(tool, prover, auditor, work, artifact, lock):
    """Exercise the closed P3 object partition without another proof generation.

    The composed bytes and layout must be exactly the monolithic native build;
    therefore the already generated proof for that build is the correct proof
    for the composed artifact and one independent audit is sufficient.
    """
    artifact_layout = sidecar(artifact, ".layout.json")
    layout_json = json.loads(artifact_layout.read_bytes())
    groups = [
        ("start", ["start"]),
        ("add-copy", ["add", "copy"]),
        ("row-filters", ["sub_span", "sub4_span", "avg_span", "paeth_span"]),
        ("crc32", ["crc32_span"]),
        ("bpp4", ["avg4_span", "paeth4_span"]),
        ("png2", ["png2_span"]),
        ("chunk", ["crc32_chunk_span"]),
    ]
    objects = []
    for tag, roles in groups:
        fragment = work / f"p3-fragment-{tag}.o"
        built = cli(tool, "build-object", SOURCE, ",".join(roles), fragment)
        assert built["detail"]["format"] == P3_OBJECT_LOADER
        assert built["detail"]["roles"] == roles
        assert built["detail"]["artifact"] == checksum(fragment)
        assert not sidecar(fragment, ".layout.json").exists()
        assert not sidecar(fragment, ".proof.json").exists()
        objects.append({"path": fragment.name, "digest": checksum(fragment), "roles": roles})

    forward_plan = work / "p3-composition-forward.json"
    composition_plan(forward_plan, objects, layout_json.get("workspace"))
    composed = work / "p3-sub.composed.elf"
    result = cli(tool, "compose-objects", forward_plan, composed)
    assert result["detail"]["format"] == "executable"
    assert result["detail"]["stage"] == "p3_sub"
    assert result["detail"]["object_loader"] == P3_OBJECT_LOADER
    assert result["detail"]["objects"] == len(objects)
    assert composed.read_bytes() == artifact.read_bytes()
    assert sidecar(composed, ".layout.json").read_bytes() == artifact_layout.read_bytes()
    assert "format" not in json.loads(sidecar(composed, ".layout.json").read_bytes())

    permuted_plan = work / "p3-composition-permuted.json"
    composition_plan(permuted_plan, list(reversed(objects)), layout_json.get("workspace"))
    permuted = work / "p3-sub.permuted.elf"
    cli(tool, "compose-objects", permuted_plan, permuted)
    assert permuted.read_bytes() == composed.read_bytes()
    assert sidecar(permuted, ".layout.json").read_bytes() == sidecar(composed, ".layout.json").read_bytes()

    # The byte and layout equality above makes the existing monolithic proof
    # the same binding; audit it once instead of repeating expensive generation.
    composed_proof = sidecar(composed, ".proof.json")
    shutil.copy2(sidecar(artifact, ".proof.json"), composed_proof)
    audit = cli(auditor, "audit", composed, sidecar(composed, ".layout.json"), lock, composed_proof, timeout=90)
    assert audit["proof"] == "verified"
    assert audit["detail"]["obligations"] == 25956
    assert audit["detail"]["binding"]["artifact"] == checksum(composed)

    wrong_digest = [dict(row) for row in objects]
    wrong_digest[0]["digest"] = ("1" if wrong_digest[0]["digest"][0] == "0" else "0") + wrong_digest[0]["digest"][1:]
    bad_plan = work / "p3-composition-wrong-digest.json"
    composition_plan(bad_plan, wrong_digest, layout_json.get("workspace"))
    failure = cli(tool, "compose-objects", bad_plan, work / "p3-wrong-digest.elf", code=1)
    assert "digest mismatch" in failure["diagnostic"]["message"]

    wrong_roles = [dict(row) for row in objects]
    wrong_roles[0]["roles"] = ["add"]
    bad_plan = work / "p3-composition-wrong-roles.json"
    composition_plan(bad_plan, wrong_roles, layout_json.get("workspace"))
    failure = cli(tool, "compose-objects", bad_plan, work / "p3-wrong-roles.elf", code=1)
    assert "defined roles differ" in failure["diagnostic"]["message"]

    for tag, replacement in [
        ("wrong-schema", {"schema": "amber-object-composition-v1"}),
        ("wrong-stage", {"stage": "p2_stream"}),
        ("wrong-loader", {"object_loader": "elf64-amber-p2stream-relobj-pc32-v1"}),
        ("wrong-output", {"output_format": "static"}),
    ]:
        bad_plan = work / f"p3-composition-{tag}.json"
        composition_plan(bad_plan, objects, layout_json.get("workspace"), **replacement)
        failure = cli(tool, "compose-objects", bad_plan, work / f"p3-{tag}.elf", code=1)
        assert "unsupported object composition" in failure["diagnostic"]["message"]

    # Relocation rows are construction input, not evidence. Swapping the two
    # approved png2 callee symbol indexes keeps a canonical object and passes
    # the coarse final-artifact call-target gate, but reverses the semantic
    # Sub/Paeth sequence. Verification of the composed final bytes must still
    # refute the exact call precondition.
    png2_index = next(i for i, row in enumerate(objects) if row["roles"] == ["png2_span"])
    png2_object = work / objects[png2_index]["path"]
    relocated = bytearray(png2_object.read_bytes())
    section_table = struct.unpack_from("<Q", relocated, 40)[0]
    assert struct.unpack_from("<H", relocated, 60)[0] == 7
    relocation_header = section_table + 4 * 64
    relocation_offset, relocation_size = struct.unpack_from("<QQ", relocated, relocation_header + 24)
    assert relocation_size == 48
    first_info = struct.unpack_from("<Q", relocated, relocation_offset + 8)[0]
    second_info = struct.unpack_from("<Q", relocated, relocation_offset + 24 + 8)[0]
    assert (first_info >> 32, first_info & 0xFFFFFFFF) == (1, 2)
    assert (second_info >> 32, second_info & 0xFFFFFFFF) == (2, 2)
    struct.pack_into("<Q", relocated, relocation_offset + 8, (2 << 32) | 2)
    struct.pack_into("<Q", relocated, relocation_offset + 24 + 8, (1 << 32) | 2)
    swapped_object = work / "p3-fragment-png2-swapped.o"
    swapped_object.write_bytes(relocated)
    swapped_objects = [dict(row) for row in objects]
    swapped_objects[png2_index].update(path=swapped_object.name, digest=checksum(swapped_object))
    swapped_plan = work / "p3-composition-swapped-callees.json"
    composition_plan(swapped_plan, swapped_objects, layout_json.get("workspace"))
    swapped = work / "p3-sub.swapped-callees.elf"
    cli(tool, "compose-objects", swapped_plan, swapped)
    assert swapped.read_bytes() != artifact.read_bytes()
    swapped_proof = work / "p3-sub.swapped-callees.proof.json"
    failure = cli(
        tool,
        "verify",
        swapped,
        sidecar(swapped, ".layout.json"),
        lock,
        prover,
        swapped_proof,
        code=1,
        timeout=90,
    )
    assert failure["proof"] == "refuted"
    assert failure["diagnostic"]["obligation"] == "call-precondition"
    assert failure["diagnostic"]["entry"] == "png2_span"

    print("P3 object composition: byte-identical executable/layout, permutation stability, audit, semantic relocation negative and negative plans passed")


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


def change_in_entry(source, destination, layout_file, role, before, after, index=0):
    data = source.read_bytes()
    start, end = json.loads(layout_file.read_bytes())["entries"][role]
    segment = data[start:end]
    positions = []
    at = 0
    while True:
        try:
            positions.append(segment.index(before, at))
            at = positions[-1] + 1
        except ValueError:
            break
    assert len(positions) > index, (role, before, positions, index)
    at = start + positions[index]
    assert len(before) == len(after)
    destination.write_bytes(data[:at] + after + data[at + len(before):])


def check_closed_form_evidence(proof):
    evidence = json.loads(proof.read_bytes())
    assert evidence["schema"] == "amber-machine-proof-v13"
    assert evidence["evidence_format"] == "amber-machine-evidence-v13"
    table = evidence["bitvectors"]
    assert len(table) == 350
    # Each shared table entry is itself a canonical DAG, no root DAG occurs
    # twice, and references introduce entries in first-use order 0,1,2,....
    encoded_entries = [json.dumps(entry, separators=(",", ":")) for entry in table]
    assert len(set(encoded_entries)) == len(table)
    first_use = []
    for step in evidence["obligations"]:
        rule = step["rule"]
        if rule["rule"] == "same_bv_byte" and rule["bitvector"] not in first_use:
            first_use.append(rule["bitvector"])
    assert first_use == list(range(len(table)))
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

    chunk_lengths = sorted({
        step["length"] for step in evidence["obligations"] if step["entry"] == "crc32_chunk_span"
    })
    assert chunk_lengths == list(range(4, CAP + 1))
    assert len([x for x in evidence["obligations"] if x["entry"] == "crc32_chunk_span"]) == 61 * CAP
    assert not any(
        step["entry"] == "crc32_chunk_span" and step["length"] < 4
        for step in evidence["obligations"]
    )
    chunk_late = steps["crc32_chunk_span.length-64.bit-byte-3"]["rule"]["bits"]
    assert sum(len(lane["xor"]) for lane in chunk_late["lanes"]) == 2015
    for length in (4, 64):
        chunk_suffix = steps[f"crc32_chunk_span.length-{length}.byte-4"]["rule"]["atom"]
        assert chunk_suffix["terms"] == [[{"region": "output", "index": 4}, 1]]

    avg_first = steps["avg_span.length-1.bv-byte-0"]["rule"]
    assert avg_first["rule"] == "same_bv_byte" and avg_first["width"] == 8
    assert avg_first["bitvector"] == 64
    assert table[avg_first["bitvector"]] == {
        "width": 8,
        "nodes": [[2, 0, 0], [3, 0], [2, 1, 0], [3, 2], [5, 3], [4, 1, 4], [6, 5]],
    }
    avg_second_ref = steps["avg_span.length-2.bv-byte-1"]["rule"]["bitvector"]
    avg_second = table[avg_second_ref]
    assert avg_second_ref == 65
    assert avg_second["nodes"] == [
        [2, 0, 1], [3, 0], [2, 1, 1], [3, 2],
        [2, 0, 0], [3, 4], [2, 1, 0], [3, 6],
        [5, 7], [4, 5, 8], [6, 9], [3, 10],
        [4, 3, 11], [5, 12], [4, 1, 13], [6, 14],
    ]
    assert any(node[0] == 2 and node[1] == 1 for node in avg_second["nodes"])
    avg_late_ref = steps["avg_span.length-64.bv-byte-63"]["rule"]["bitvector"]
    avg_late = table[avg_late_ref]
    assert avg_late_ref == 127
    assert avg_late["width"] == 8 and len(avg_late["nodes"]) == 574
    assert len({tuple(node) for node in avg_late["nodes"]}) == len(avg_late["nodes"])
    avg_suffix_ref = steps["avg_span.length-0.bv-byte-0"]["rule"]["bitvector"]
    assert avg_suffix_ref == 0
    assert table[avg_suffix_ref]["nodes"] == [[2, 2, 0]]

    paeth_first_ref = steps["paeth_span.length-1.bv-byte-0"]["rule"]["bitvector"]
    assert paeth_first_ref == 128 and len(table[paeth_first_ref]["nodes"]) == 6
    paeth_second_ref = steps["paeth_span.length-2.bv-byte-1"]["rule"]["bitvector"]
    assert paeth_second_ref == 129 and len(table[paeth_second_ref]["nodes"]) == 35
    paeth_late_ref = steps["paeth_span.length-64.bv-byte-63"]["rule"]["bitvector"]
    assert paeth_late_ref == 191 and len(table[paeth_late_ref]["nodes"]) == 1709
    paeth_late = table[paeth_late_ref]
    assert len({tuple(node) for node in paeth_late["nodes"]}) == len(paeth_late["nodes"])
    assert any(node[0] == 8 or node[0] == 9 for node in paeth_late["nodes"])
    assert any(node[0] == 10 for node in paeth_late["nodes"])

    avg4_edge_ref = steps["avg4_span.length-4.bv-byte-3"]["rule"]["bitvector"]
    assert avg4_edge_ref == 194 and len(table[avg4_edge_ref]["nodes"]) == 7
    avg4_first_ref = steps["avg4_span.length-8.bv-byte-4"]["rule"]["bitvector"]
    assert avg4_first_ref == 195 and len(table[avg4_first_ref]["nodes"]) == 16
    avg4_late_ref = steps["avg4_span.length-64.bv-byte-63"]["rule"]["bitvector"]
    assert avg4_late_ref == 254 and len(table[avg4_late_ref]["nodes"]) == 142
    paeth4_edge_ref = steps["paeth4_span.length-4.bv-byte-3"]["rule"]["bitvector"]
    assert paeth4_edge_ref == 257 and len(table[paeth4_edge_ref]["nodes"]) == 6
    paeth4_first_ref = steps["paeth4_span.length-8.bv-byte-4"]["rule"]["bitvector"]
    assert paeth4_first_ref == 258 and len(table[paeth4_first_ref]["nodes"]) == 35
    paeth4_late_ref = steps["paeth4_span.length-64.bv-byte-63"]["rule"]["bitvector"]
    assert paeth4_late_ref == 317 and len(table[paeth4_late_ref]["nodes"]) == 413
    assert steps["png2_span.length-16.bv-byte-0"]["rule"]["bitvector"] == 318
    assert steps["png2_span.length-16.bv-byte-1"]["rule"]["bitvector"] == 319
    assert steps["png2_span.length-16.bv-byte-17"]["rule"]["bitvector"] == 335
    assert len(table[335]["nodes"]) == 38
    assert steps["png2_span.length-16.bv-byte-31"]["rule"]["bitvector"] == 349
    assert len(table[349]["nodes"]) == 458
    assert steps["png2_span.length-16.bv-byte-32"]["rule"]["bitvector"] == 32
    assert len([x for x in evidence["obligations"] if x["entry"] == "png2_span"]) == 66

    for role in ("avg4_span", "paeth4_span"):
        assert sorted({step["length"] for step in evidence["obligations"] if step["entry"] == role}) == list(range(0, CAP + 1, 4))
        assert not any(step["entry"] == role and step["length"] % 4 for step in evidence["obligations"])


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
    assert policy["crc32_chunk4_type_bytes"] == 4
    cli(tool, "check", SOURCE)
    rows = list(cases())
    assert len(rows) == json.loads(CORPUS.read_bytes())["case_count"]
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
        verify = cli(tool, "verify", artifact, layout, LOCK, prover, proof, timeout=90)
        assert verify["proof"] == "verified" and verify["test"] == "not_run"
        binding = verify["detail"]["binding"]
        assert binding["stage"] == "p3_sub"
        assert binding["guarantees"]["contracts"] == {
            "add": "add.u64.v1",
            "copy": "copy.bytes64.v1",
            "sub_span": "sub.span.v1",
            "sub4_span": "sub4.span.v1",
            "avg_span": "avg.span.v1",
            "paeth_span": "paeth.span.v1",
            "avg4_span": "avg4.span.v1",
            "paeth4_span": "paeth4.span.v1",
            "png2_span": "png2.sub-paeth-width16.v1",
            "crc32_span": "crc32.span.v1",
            "crc32_chunk_span": "crc32.chunk4.span.v1",
        }
        assert binding["profile"]["machine"] == (
            "amd64-p3-sub-v9" if target == "x86-64-linux" else "wasm-core-p3-sub-v9"
        )
        check_closed_form_evidence(proof)
        # The duplicated fixed-boundary GF(2) evidence is large but must leave
        # measurable headroom under the 32 MiB audit/prover wire cap in both
        # directions. The v9 chunk boundary profile is about 15.3 MB.
        max_wire = 32 * 1024 * 1024
        proof_size = proof.stat().st_size
        assert proof_size < max_wire and max_wire - proof_size > 1024 * 1024
        for key in ("proof_request_bytes", "proof_response_bytes"):
            wire_size = verify["detail"][key]
            assert wire_size < max_wire and max_wire - wire_size > 1024 * 1024

        audit = cli(auditor, "audit", artifact, layout, LOCK, proof, timeout=90)
        assert audit["proof"] == "verified"
        assert audit["detail"]["obligations"] == (25956 if target == "x86-64-linux" else 25955)

        for row, answer in zip(rows, expected, strict=True):
            case = work / "model-input.json"
            data = public_input(row)
            if data["input"] == "add":
                data["a"] = int(data["a"])
                data["b"] = int(data["b"])
            write(case, data)
            assert cli(tool, "model", artifact, layout, LOCK, case)["detail"] == answer

        bad_png2 = next(dict(public_input(row)) for row in rows if row["input"] == "png2")
        bad_png2["len"] = 15
        write(case, bad_png2)
        assert cli(tool, "model", artifact, layout, LOCK, case, code=1)["proof"] != "verified"

        bad_chunk = next(dict(public_input(row)) for row in rows if row["input"] == "crc32_chunk")
        bad_chunk["len"] = 3
        write(case, bad_chunk)
        invalid_chunk = cli(tool, "model", artifact, layout, LOCK, case, code=1)
        assert "4..=64" in invalid_chunk["diagnostic"]["message"]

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

    check_object_composition(tool, prover, auditor, work, artifacts / "p3-sub.elf", LOCK)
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
            timeout=90,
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
    replay = cli(tool, "replay", native_arithmetic, sidecar(elf, ".layout.json"), LOCK, replay_record, timeout=90)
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
    replay = cli(tool, "replay", wasm_arithmetic, sidecar(wasm, ".layout.json"), LOCK, Path(failure["detail"]["replay"]), timeout=90)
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
        timeout=90,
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
        timeout=90,
    )
    assert replay["detail"]["model_replayed"]
    assert replay["detail"]["input"]["input"] == "sub4"
    results["N01-wasm-sub4-arithmetic"] = failure["diagnostic"]

    # Moving the previous-output pointer after the output increment makes the
    # first loop iteration read the not-yet-written current output byte.
    native_uninitialized = work / "sub-uninitialized-output.elf"
    change_occurrence(
        elf,
        native_uninitialized,
        bytes.fromhex("4889fa48ffc648ffc7"),
        bytes.fromhex("48ffc648ffc74889fa"),
        0,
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
        timeout=90,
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
        timeout=90,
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
    change_occurrence(wasm, wasm_crc_shift, bytes.fromhex("410176"), bytes.fromhex("410276"), 2)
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
        timeout=90,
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
        timeout=90,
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

    # The fixed type/data boundary is live state, not a separate header hash.
    # Removing the first total-length decrement after a type byte makes even
    # len=4 enter the data loop and read past the approved input prefix.
    native_chunk_decrement = work / "crc32-chunk-native-missing-decrement.elf"
    change_in_entry(
        elf,
        native_chunk_decrement,
        sidecar(elf, ".layout.json"),
        "crc32_chunk_span",
        bytes.fromhex("48ffca"),
        bytes.fromhex("909090"),
        0,
    )
    failure, _ = verify(native_chunk_decrement, elf, "refuted")
    assert failure["diagnostic"]["entry"] == "crc32_chunk_span"
    assert failure["diagnostic"]["obligation"] == "region-access"
    replay = cli(
        tool,
        "replay",
        native_chunk_decrement,
        sidecar(elf, ".layout.json"),
        LOCK,
        Path(failure["detail"]["replay"]),
        timeout=90,
    )
    assert replay["detail"]["model_replayed"]
    witness = replay["detail"]["input"]
    assert witness["input"] == "crc32_chunk" and witness["len"] == 4
    assert len(witness["source"]) == CAP and len(witness["prior_output"]) == CAP
    results["N02-native-crc32-chunk-missing-decrement"] = failure["diagnostic"]

    # The chunk body is the final CRC implementation in both artifacts, so the
    # last polynomial mask/shift occurrences are inside its data-loop byte body.
    # These are non-vacuous semantic mutations first exposed at total length 5.
    native_chunk_mask = work / "crc32-chunk-native-mask.elf"
    change_occurrence(
        elf,
        native_chunk_mask,
        bytes.fromhex("81e12083b8ed"),
        bytes.fromhex("81e12183b8ed"),
        -1,
    )
    failure, _ = verify(native_chunk_mask, elf, "refuted")
    assert failure["diagnostic"]["entry"] == "crc32_chunk_span"
    assert failure["diagnostic"]["obligation"].startswith("crc32_chunk_span.length-")
    replay = cli(
        tool,
        "replay",
        native_chunk_mask,
        sidecar(elf, ".layout.json"),
        LOCK,
        Path(failure["detail"]["replay"]),
        timeout=90,
    )
    assert replay["detail"]["model_replayed"]
    witness = replay["detail"]["input"]
    assert witness["input"] == "crc32_chunk" and 4 <= witness["len"] <= CAP
    results["N01-native-crc32-chunk-mask"] = failure["diagnostic"]

    wasm_chunk_shift = work / "crc32-chunk-wasm-shift.wasm"
    change_occurrence(wasm, wasm_chunk_shift, bytes.fromhex("410176"), bytes.fromhex("410276"), -1)
    failure, _ = verify(wasm_chunk_shift, wasm, "refuted")
    assert failure["diagnostic"]["entry"] == "crc32_chunk_span"
    replay = cli(
        tool,
        "replay",
        wasm_chunk_shift,
        sidecar(wasm, ".layout.json"),
        LOCK,
        Path(failure["detail"]["replay"]),
        timeout=90,
    )
    assert replay["detail"]["model_replayed"]
    witness = replay["detail"]["input"]
    assert witness["input"] == "crc32_chunk" and 4 <= witness["len"] <= CAP
    results["N01-wasm-crc32-chunk-shift"] = failure["diagnostic"]

    # A crc32 replay input is a different shape and cannot masquerade as the
    # fixed-boundary crc32_chunk witness, even at the same total length.
    wrong_shape = work / "crc32-chunk-wrong-shape.replay.json"
    replay_document = json.loads(Path(failure["detail"]["replay"]).read_bytes())
    replay_document["input"]["input"] = "crc32"
    write(wrong_shape, replay_document)
    wrong_replay = cli(
        tool,
        "replay",
        wasm_chunk_shift,
        sidecar(wasm, ".layout.json"),
        LOCK,
        wrong_shape,
        code=1,
    )
    assert "does not match" in wrong_replay["diagnostic"]["message"]
    results["N05-crc32-chunk-replay-shape"] = wrong_replay["diagnostic"]

    invalid_chunk3 = work / "crc32-chunk-invalid-length3.model.json"
    write(
        invalid_chunk3,
        {
            "input": "crc32_chunk",
            "len": 3,
            "source": [0] * CAP,
            "prior_output": [0] * CAP,
        },
    )
    outcome = cli(tool, "model", wasm, sidecar(wasm, ".layout.json"), LOCK, invalid_chunk3, code=1)
    assert "4..=64" in outcome["diagnostic"]["message"]
    results["N05-invalid-length-crc32-chunk"] = outcome["diagnostic"]

    # PNG Average arithmetic, recurrence and shift mutations. Removing the
    # loop input addition leaves only the averaged half; replacing the
    # constant-shift sequence with NOPs adds the unshifted left+previous sum.
    # Both remain executable instruction shapes and must produce replayable
    # counterexamples.
    native_avg_add = work / "avg-native-no-add.elf"
    change_occurrence(elf, native_avg_add, bytes.fromhex("4401c0"), bytes.fromhex("909090"), 2)
    failure, _ = verify(native_avg_add, elf, "refuted")
    assert failure["diagnostic"]["obligation"] == "avg_span.length-2.bv-byte-1"
    assert failure["diagnostic"]["entry"] == "avg_span"
    replay = cli(tool, "replay", native_avg_add, sidecar(elf, ".layout.json"), LOCK, Path(failure["detail"]["replay"]), timeout=90)
    assert replay["detail"]["model_replayed"] and replay["detail"]["input"]["input"] == "avg"
    results["N01-native-avg-add"] = failure["diagnostic"]

    wasm_avg_shift = work / "avg-wasm-no-shift.wasm"
    change_occurrence(wasm, wasm_avg_shift, bytes.fromhex("410176"), bytes.fromhex("010101"), 1)
    failure, _ = verify(wasm_avg_shift, wasm, "refuted")
    assert failure["diagnostic"]["obligation"] == "avg_span.length-2.bv-byte-1"
    replay = cli(tool, "replay", wasm_avg_shift, sidecar(wasm, ".layout.json"), LOCK, Path(failure["detail"]["replay"]), timeout=90)
    assert replay["detail"]["model_replayed"] and replay["detail"]["input"]["input"] == "avg"
    results["N01-wasm-avg-shift"] = failure["diagnostic"]

    # A different constant shift count is still inside the narrow constant-shift
    # semantics and is refuted rather than rejected as a mere encoding error.
    wasm_avg_count = work / "avg-wasm-shift-count.wasm"
    change_occurrence(wasm, wasm_avg_count, bytes.fromhex("410176"), bytes.fromhex("410276"), 1)
    failure, _ = verify(wasm_avg_count, wasm, "refuted")
    assert failure["diagnostic"]["obligation"].startswith("avg_span.length-")
    replay = cli(tool, "replay", wasm_avg_count, sidecar(wasm, ".layout.json"), LOCK, Path(failure["detail"]["replay"]), timeout=90)
    assert replay["detail"]["model_replayed"]
    results["N01-wasm-avg-shift-count"] = failure["diagnostic"]

    # Replacing the previous-row load by the constant zero keeps the same
    # five-byte, type-correct instruction shape but changes the contract only
    # through previous[i]. Input bytes cancel exactly, so the replayed
    # counterexample must contain a nonzero previous-row byte. Occurrence 0 is
    # the byte-0 peel; occurrence 1 is the recurrence loop.
    for occurrence, suffix in [(0, "peel"), (1, "loop")]:
        wasm_avg_no_previous = work / f"avg-wasm-no-previous-{suffix}.wasm"
        change_occurrence(
            wasm,
            wasm_avg_no_previous,
            bytes.fromhex("20022d0000"),
            bytes.fromhex("4100010101"),
            occurrence,
        )
        failure, _ = verify(wasm_avg_no_previous, wasm, "refuted")
        assert failure["diagnostic"]["obligation"].startswith("avg_span.length-")
        assert failure["diagnostic"]["entry"] == "avg_span"
        replay = cli(
            tool,
            "replay",
            wasm_avg_no_previous,
            sidecar(wasm, ".layout.json"),
            LOCK,
            Path(failure["detail"]["replay"]),
        )
        assert replay["detail"]["model_replayed"]
        witness = replay["detail"]["input"]
        assert witness["input"] == "avg"
        assert any(byte != 0 for byte in witness["previous"])
        results[f"N01-wasm-avg-previous-row-{suffix}"] = failure["diagnostic"]

    # PNG Paeth dataflow mutations. Swapping the first absolute-value select's then/else
    # operands preserves a valid instruction shape but chooses the negated value on
    # the wrong sign; replacing the upper-left c load displacement
    # with the current-up b displacement removes genuine upper-left use. Both
    # must be semantic refutations with replayable Paeth witnesses.
    wasm_paeth_sub_order = work / "paeth-wasm-abs-select-order.wasm"
    change_occurrence(
        wasm,
        wasm_paeth_sub_order,
        bytes.fromhex("2005200441808080807820044d1b"),
        bytes.fromhex("2004200541808080807820044d1b"),
        0,
    )
    failure, _ = verify(wasm_paeth_sub_order, wasm, "refuted")
    assert failure["diagnostic"]["obligation"].startswith("paeth_span.length-")
    assert failure["diagnostic"]["entry"] == "paeth_span"
    replay = cli(tool, "replay", wasm_paeth_sub_order, sidecar(wasm, ".layout.json"), LOCK, Path(failure["detail"]["replay"]), timeout=90)
    assert replay["detail"]["model_replayed"] and replay["detail"]["input"]["input"] == "paeth"
    results["N01-wasm-paeth-abs-select-order"] = failure["diagnostic"]

    wasm_paeth_upper_left = work / "paeth-wasm-no-upper-left.wasm"
    change_occurrence(
        wasm,
        wasm_paeth_upper_left,
        bytes.fromhex("20022d000120022d00006b"),
        bytes.fromhex("20022d000120022d00016b"),
        0,
    )
    failure, _ = verify(wasm_paeth_upper_left, wasm, "refuted")
    assert failure["diagnostic"]["obligation"].startswith("paeth_span.length-")
    replay = cli(tool, "replay", wasm_paeth_upper_left, sidecar(wasm, ".layout.json"), LOCK, Path(failure["detail"]["replay"]), timeout=90)
    assert replay["detail"]["model_replayed"]
    witness = replay["detail"]["input"]
    assert witness["input"] == "paeth" and any(byte != 0 for byte in witness["previous"])
    results["N01-wasm-paeth-upper-left"] = failure["diagnostic"]

    # Unsigned comparison direction is deliberately not part of the narrow
    # admitted comparison fragment and fails closed rather than verifying as a
    # reversed tie rule.
    wasm_paeth_direction = work / "paeth-wasm-comparison-direction.wasm"
    change_occurrence(wasm, wasm_paeth_direction, bytes.fromhex("4d"), bytes.fromhex("4f"), 0)
    failure, _ = verify(wasm_paeth_direction, wasm, "unsupported")
    assert failure["diagnostic"]["obligation"] == "artifact-profile"
    results["N06-wasm-paeth-comparison-direction"] = failure["diagnostic"]

    # PNG bpp=4 mutations. Occurrence 1 of the absolute-value select sequence is
    # the first Paeth4 recurrence; occurrence 0 is the bpp=1 implementation.
    wasm_paeth4_select = work / "paeth4-wasm-abs-select-order.wasm"
    change_occurrence(
        wasm,
        wasm_paeth4_select,
        bytes.fromhex("2005200441808080807820044d1b"),
        bytes.fromhex("2004200541808080807820044d1b"),
        1,
    )
    failure, _ = verify(wasm_paeth4_select, wasm, "refuted")
    assert failure["diagnostic"]["obligation"].startswith("paeth4_span.length-")
    replay = cli(tool, "replay", wasm_paeth4_select, sidecar(wasm, ".layout.json"), LOCK, Path(failure["detail"]["replay"]), timeout=90)
    assert replay["detail"]["model_replayed"] and replay["detail"]["input"]["input"] == "paeth4"
    results["N01-wasm-paeth4-select-order"] = failure["diagnostic"]

    # Replacing the first pa subtraction by addition changes abs(b-c) into a
    # type-correct but wrong arithmetic expression.
    wasm_paeth4_sub = work / "paeth4-wasm-sub-to-add.wasm"
    change_occurrence(
        wasm,
        wasm_paeth4_sub,
        bytes.fromhex("20022d000420022d00006b"),
        bytes.fromhex("20022d000420022d00006a"),
        0,
    )
    failure, _ = verify(wasm_paeth4_sub, wasm, "refuted")
    assert failure["diagnostic"]["obligation"].startswith("paeth4_span.length-")
    results["N01-wasm-paeth4-sub-to-add"] = failure["diagnostic"]

    # Making c load previous[i] rather than previous[i-4] removes genuine
    # upper-left use while preserving a type-correct dataflow implementation.
    wasm_paeth4_upper_left = work / "paeth4-wasm-no-upper-left.wasm"
    change_occurrence(
        wasm,
        wasm_paeth4_upper_left,
        bytes.fromhex("20022d000420022d00006b"),
        bytes.fromhex("20022d000420022d00046b"),
        0,
    )
    failure, _ = verify(wasm_paeth4_upper_left, wasm, "refuted")
    assert failure["diagnostic"]["obligation"].startswith("paeth4_span.length-")
    replay = cli(tool, "replay", wasm_paeth4_upper_left, sidecar(wasm, ".layout.json"), LOCK, Path(failure["detail"]["replay"]), timeout=90)
    assert replay["detail"]["model_replayed"] and replay["detail"]["input"]["input"] == "paeth4"
    results["N01-wasm-paeth4-upper-left"] = failure["diagnostic"]

    # In the Paeth4 loop local 0 is output[i-4]. Changing displacement 0 to 3
    # reads output[i-1], exactly the lane-offset confusion this contract rejects.
    wasm_paeth4_lane = work / "paeth4-wasm-wrong-lane.wasm"
    change_occurrence(
        wasm,
        wasm_paeth4_lane,
        bytes.fromhex("20002d000020022d00006b"),
        bytes.fromhex("20002d000320022d00006b"),
        1,
    )
    failure, _ = verify(wasm_paeth4_lane, wasm, "refuted")
    assert failure["diagnostic"]["obligation"].startswith("paeth4_span.length-")
    results["N01-wasm-paeth4-wrong-lane"] = failure["diagnostic"]

    # The native rewind establishes output/previous[i-4]. Removing one decrements
    # leaves a lane shifted by one byte and must be refuted rather than aligned
    # to a different contract.
    native_paeth4_lane = work / "paeth4-native-wrong-lane.elf"
    change_occurrence(elf, native_paeth4_lane, bytes.fromhex("48ffcf"), bytes.fromhex("909090"), 8)
    failure, _ = verify(native_paeth4_lane, elf, "refuted")
    assert failure["diagnostic"]["entry"] == "paeth4_span"
    results["N01-native-paeth4-wrong-lane"] = failure["diagnostic"]

    # Writing the first boundary byte at output[1] leaves output[0]
    # uninitialized; the first len=4 execution must fail before any recurrence
    # or suffix obligation.
    wasm_avg4_uninitialized = work / "avg4-wasm-uninitialized.wasm"
    change_occurrence(
        wasm,
        wasm_avg4_uninitialized,
        bytes.fromhex("200020012d000020022d00004101766a3a0000"),
        bytes.fromhex("200020012d000020022d00004101766a3a0001"),
        0,
    )
    failure, _ = verify(wasm_avg4_uninitialized, wasm, "refuted")
    assert failure["diagnostic"]["obligation"] == "initialization"
    assert failure["diagnostic"]["entry"] == "avg4_span"
    results["N02-wasm-avg4-initialization"] = failure["diagnostic"]

    # Occurrence 2 is the avg4 loop input/store tail. Store displacement 1 writes
    # the next byte rather than output[i], violating prefix initialization and at
    # the final iteration the approved suffix boundary.
    wasm_avg4_suffix = work / "avg4-wasm-suffix-store.wasm"
    change_occurrence(
        wasm,
        wasm_avg4_suffix,
        bytes.fromhex("20012d00006a3a0000"),
        bytes.fromhex("20012d00006a3a0001"),
        2,
    )
    failure, _ = verify(wasm_avg4_suffix, wasm, "refuted")
    assert failure["diagnostic"]["entry"] == "avg4_span"
    results["N02-wasm-avg4-output-suffix"] = failure["diagnostic"]

    # Non-multiple bpp4 lengths are rejected as model inputs for both new roles.
    for input_name in ("avg4", "paeth4"):
        invalid_model4 = work / f"{input_name}-invalid-length.model.json"
        write(
            invalid_model4,
            {
                "input": input_name,
                "len": 5,
                "source": [0] * CAP,
                "previous": [0] * CAP,
                "prior_output": [0] * CAP,
            },
        )
        outcome = cli(tool, "model", wasm, sidecar(wasm, ".layout.json"), LOCK, invalid_model4, code=1)
        assert "multiple of 4" in outcome["diagnostic"]["message"]
        results[f"N05-invalid-length-{input_name}"] = outcome["diagnostic"]

    # Shift direction and signed/non-zero-extended loads are outside the exact
    # admitted fragment. They fail closed during decoding and never verify.
    wasm_avg_direction = work / "avg-wasm-shift-direction.wasm"
    change_occurrence(wasm, wasm_avg_direction, bytes.fromhex("410176"), bytes.fromhex("410174"), 1)
    failure, _ = verify(wasm_avg_direction, wasm, "unsupported")
    results["N06-wasm-avg-shift-direction"] = failure["diagnostic"]

    native_avg_zext = work / "avg-native-signed-load.elf"
    change_occurrence(elf, native_avg_zext, bytes.fromhex("0fb602"), bytes.fromhex("0fbe02"), 0)
    failure, _ = verify(native_avg_zext, elf, "unsupported")
    results["N06-native-avg-zero-extension"] = failure["diagnostic"]

    # The loop keeps output[i-1] in local 0. Changing the left-byte load
    # offset from 0 to 1 makes it read not-yet-written output[i], which trips
    # the explicit initialization recurrence check.
    wasm_avg_uninitialized = work / "avg-wasm-uninitialized.wasm"
    change_occurrence(
        wasm,
        wasm_avg_uninitialized,
        bytes.fromhex("20002d0000"),
        bytes.fromhex("20002d0001"),
        0,
    )
    failure, _ = verify(wasm_avg_uninitialized, wasm, "refuted")
    assert failure["diagnostic"]["obligation"] == "initialization"
    assert failure["diagnostic"]["entry"] == "avg_span"
    assert "read before initialization" in failure["diagnostic"]["message"]
    results["N02-wasm-avg-initialization"] = failure["diagnostic"]

    # Dropping the post-peel counter decrement makes the implementation try an
    # extra output byte. The physical-suffix/region discipline refutes the
    # attempt before any suffix equality can be forged.
    native_avg_suffix = work / "avg-native-suffix.elf"
    change(
        elf,
        native_avg_suffix,
        bytes.fromhex("48ffc974240fb602"),
        bytes.fromhex("90909074240fb602"),
    )
    failure, _ = verify(native_avg_suffix, elf, "unsupported")
    assert failure["diagnostic"]["entry"] == "avg_span"
    results["N02-native-avg-output-suffix"] = failure["diagnostic"]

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

    # A forged atom in a shared nonlinear Average table entry is rejected by
    # structural evidence checking. Index 2 keeps the DAG itself well formed,
    # so the rejection is the proof-step mismatch rather than a parse failure.
    tampered_avg = work / "avg-tampered-bitvector-table.proof.json"
    evidence = json.loads(sidecar(elf, ".proof.json").read_bytes())
    step = next(s for s in evidence["obligations"] if s["obligation"] == "avg_span.length-2.bv-byte-1")
    assert step["rule"]["rule"] == "same_bv_byte"
    reference = step["rule"]["bitvector"]
    assert reference == 65
    assert evidence["bitvectors"][reference]["nodes"][0] == [2, 0, 1]
    evidence["bitvectors"][reference]["nodes"][0] = [2, 0, 2]
    write_compact(tampered_avg, evidence)
    outcome = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, tampered_avg, code=1)
    assert "invalid proof step" in outcome["diagnostic"]["message"]
    results["N03-avg-bitvector-table-tampering"] = outcome["diagnostic"]

    # Retargeting the compact reference at another well-formed table entry is
    # likewise rejected: a reference is resolved to exactly one DAG and never
    # aliases the independently regenerated expected expression.
    tampered_ref = work / "avg-tampered-bitvector-reference.proof.json"
    evidence = json.loads(sidecar(elf, ".proof.json").read_bytes())
    step = next(s for s in evidence["obligations"] if s["obligation"] == "avg_span.length-2.bv-byte-1")
    assert step["rule"]["bitvector"] == 65
    step["rule"]["bitvector"] = 64
    write_compact(tampered_ref, evidence)
    outcome = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, tampered_ref, code=1)
    assert "invalid proof step" in outcome["diagnostic"]["message"]
    results["N03-avg-bitvector-reference-tampering"] = outcome["diagnostic"]

    # Retargeting a Paeth4 recurrence step to the edge-case table entry is a
    # well-formed but false compact-table reference and is rejected.
    tampered_paeth4_ref = work / "paeth4-tampered-bitvector-reference.proof.json"
    evidence = json.loads(sidecar(elf, ".proof.json").read_bytes())
    step = next(s for s in evidence["obligations"] if s["obligation"] == "paeth4_span.length-16.bv-byte-4")
    assert step["rule"]["bitvector"] == 258
    step["rule"]["bitvector"] = 257
    write_compact(tampered_paeth4_ref, evidence)
    outcome = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, tampered_paeth4_ref, code=1)
    assert "invalid proof step" in outcome["diagnostic"]["message"]
    results["N03-paeth4-bitvector-reference-tampering"] = outcome["diagnostic"]

    # A noncanonical DAG inside the shared table is rejected while decoding
    # the proof, before it can participate in any equality rule. This shape is
    # trunc8(zext32(x)), which the canonical constructor always cancels.
    noncanonical_avg = work / "avg-noncanonical-bitvector-table.proof.json"
    evidence = json.loads(sidecar(elf, ".proof.json").read_bytes())
    evidence["bitvectors"][0] = {"width": 8, "nodes": [[2, 2, 0], [3, 0], [6, 1]]}
    write_compact(noncanonical_avg, evidence)
    outcome = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, noncanonical_avg, code=1)
    assert outcome["proof"] in ("error", "unsupported", "unknown")
    assert "truncation" in outcome["diagnostic"]["message"] or "noncanonical" in outcome["diagnostic"]["message"]
    results["N03-avg-bitvector-noncanonical-table"] = outcome["diagnostic"]

    # The immediately stale v7 machine-profile policy is not accepted for the
    # current v9 target-independent artifact shape.
    wrong_profile_lock = work / "wrong-profile-contract-set.json"
    policy = json.loads(LOCK.read_bytes())
    policy["targets"]["x86-64-linux"]["machine"] = "amd64-p3-sub-v8"
    write_compact(wrong_profile_lock, policy)
    wrong_profile = work / "wrong-profile.proof.json"
    outcome = cli(
        tool,
        "verify",
        elf,
        sidecar(elf, ".layout.json"),
        wrong_profile_lock,
        prover,
        wrong_profile,
        code=1,
    )
    assert outcome["proof"] == "unsupported"
    assert "model, ABI, loader" in outcome["diagnostic"]["message"]
    results["N07-wrong-machine-profile"] = outcome["diagnostic"]

    png2_order = work / "png2-wrong-order.elf"
    change_occurrence(elf, png2_order, bytes.fromhex("e827fbffff"), bytes.fromhex("e8f6fbffff"), 0)
    failure, _ = verify(png2_order, elf, "refuted")
    assert failure["diagnostic"]["obligation"] == "call-precondition"
    results["N04-png2-wrong-call-order"] = failure["diagnostic"]

    png2_missing = work / "png2-missing-second-call.elf"
    change_occurrence(elf, png2_missing, bytes.fromhex("e887fbffff"), bytes([0x90]) * 5, 0)
    failure, _ = verify(png2_missing, elf, "refuted")
    assert failure["diagnostic"]["obligation"] == "call-sequence"
    results["N04-png2-missing-second-call"] = failure["diagnostic"]

    png2_wasm_order = work / "png2-wasm-wrong-order.wasm"
    change_occurrence(wasm, png2_wasm_order, bytes.fromhex("1002"), bytes.fromhex("1005"), 0)
    outcome = cli(tool, "verify", png2_wasm_order, sidecar(wasm, ".layout.json"), LOCK, prover, work / "png2-wasm-order.proof.json", code=1)
    assert outcome["proof"] != "verified"
    results["N04-png2-wasm-wrong-call-order"] = outcome["diagnostic"]

    tampered_png2 = work / "png2-tampered-bitvector-reference.proof.json"
    evidence = json.loads(sidecar(elf, ".proof.json").read_bytes())
    step = next(s for s in evidence["obligations"] if s["obligation"] == "png2_span.length-16.bv-byte-17")
    assert step["rule"]["bitvector"] == 335
    evidence["bitvectors"][335], evidence["bitvectors"][336] = evidence["bitvectors"][336], evidence["bitvectors"][335]
    write_compact(tampered_png2, evidence)
    outcome = cli(tool, "audit", elf, sidecar(elf, ".layout.json"), LOCK, tampered_png2, code=1)
    assert "invalid proof step" in outcome["diagnostic"]["message"]
    results["N03-png2-bitvector-reference-tampering"] = outcome["diagnostic"]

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
    print("P3 Sub/Average/Paeth bpp1+bpp4 ELF and Wasm proofs, independent audits, model tests, Wasm engine and mutations passed")
    print("Linux ELF execution " + ("passed" if linux else "not_run"))


if __name__ == "__main__":
    main()
