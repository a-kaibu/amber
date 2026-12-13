"""Acceptance harness for the Core IR proof of concept.

This is the vertical slice of docs/core-ir-design.md: a compiler pipeline
that type-checks a Core IR function, lowers it to x86-64 machine code
inside the audit vocabulary, and submits the result to the UNMODIFIED
artifact-first pipeline.  The point of the experiment is the separation:
the audit never sees the IR, the type checker, or the backend - it
decodes the final bytes and decides acceptance alone.

Pins:
  * coreirgen type-checks and lowers the sum32 example; the emitted
    package builds through the standard byte-annotation revalidation;
  * the backend's own flat machine bytes are byte-identical to the .text
    the independent assembler produces - two derivations of the same
    machine code, compared exactly;
  * the independent bounded audit verifies the generated artifact
    against the generated contract set;
  * the audit is semantic, not shape-based: the same artifact against an
    off-by-one result contract is REFUTED with a replay witness;
  * corruption of a single machine byte in the artifact is never
    verified - the audit fails closed on mutated generation output.
"""
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, cli
from harness_common import parse_args, layout_for

def gen_binary() -> Path:
    release = ROOT / "target" / "release"
    for name in ("coreirgen", "coreirgen.exe"):
        candidate = release / name
        if candidate.exists():
            return candidate
    raise AssertionError("coreirgen not built - cargo build --release --bin coreirgen")


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    # --- Generation: type checking + machine-code lowering, all
    # generation-side.  The driver refuses to emit anything the type
    # checker rejects, so a produced package is statically well-formed.
    source = out / "coreir-sum32.amber"
    result = subprocess.run(
        [str(gen_binary()), str(source)], capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen failed: {result.stderr.strip()}"
    lock = Path(str(source) + ".contract-set.json")
    assert lock.exists(), "coreirgen must emit the contract-set policy draft"

    flat = out / "flat.bin"
    result = subprocess.run(
        [str(gen_binary()), "--bytes", str(flat)], capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --bytes failed: {result.stderr.strip()}"

    # --- The byte-annotation revalidation: building the package makes the
    # independent assembler re-encode every instruction text and compare
    # against the backend's annotations.  A build success is already the
    # first independent check of the generated encodings.
    artifact = out / "sum32.elf"
    report = cli(args.tool, "build", str(source), "x86-64-linux", str(artifact), timeout=60)
    assert report["proof"] == "unknown", f"build failed: {report}"

    # --- The backend's own machine-code generation matches the
    # independent assembler byte for byte: two derivations of one machine
    # encoding, including branch displacement arithmetic.
    layout = json.loads(Path(layout_for(out, artifact)).read_bytes())
    start, end = layout["entries"]["sum32"]
    text = artifact.read_bytes()[start:end]
    assert text == flat.read_bytes(), (
        "backend flat bytes differ from the assembler output: "
        f"{text.hex()} vs {flat.read_bytes().hex()}"
    )

    # --- The independent audit: bounded verification decodes the
    # artifact, regenerates every obligation, and proves the contract -
    # never having seen the IR it came from.
    proof = Path(str(artifact) + ".proof.json")
    report = cli(
        args.tool, "verify", str(artifact), str(layout_for(out, artifact)), str(lock),
        args.prover, str(proof), timeout=300,
    )
    assert report["proof"] == "verified", f"core-ir artifact not verified: {json.dumps(report)[:400]}"
    print(f"x86-64-linux: verified ({report['detail']['obligations']} obligations)")

    # --- Semantic depth: the off-by-one result contract must be REFUTED
    # with a replay witness - the audit proves semantics, not decode shape.
    wrong = json.loads(lock.read_bytes())
    spec = wrong["custom_entries"]["sum32"]["spec"]
    wrong["custom_entries"]["sum32"]["spec"] = spec.replace(
        "result u32 = sum", "result u32 = add32(sum, const32(1))"
    )
    wrong_lock = out / "wrong-contract-set.json"
    wrong_lock.write_bytes((json.dumps(wrong, indent=2) + "\n").encode())
    wrong_proof = out / "wrong-proof.json"
    result = subprocess.run(
        [str(Path(args.tool).resolve()), "verify", str(artifact), str(layout_for(out, artifact)),
         str(wrong_lock), str(Path(args.prover).resolve()), str(wrong_proof)],
        capture_output=True, text=True, timeout=300,
    )
    verdict = json.loads(result.stdout)
    assert verdict["proof"] == "refuted", (
        f"off-by-one contract must be refuted, got {verdict['proof']}: "
        f"{json.dumps(verdict)[:300]}"
    )
    assert "replay" in json.dumps(verdict), "refutation must carry a replay witness"

    # --- Fail-closed mutation: corrupt one machine byte in the artifact
    # body.  Verification of the mutated artifact must never succeed -
    # acceptance tracks the exact bytes, not the generation intent.
    body = bytearray(artifact.read_bytes())
    # turn the loop pointer increment into a decrement: a guaranteed
    # semantic change inside the entry span - the bounded proof is
    # exhaustive over the length range, so any wrong iteration refutes.
    inc_offset = start + text.index(bytes.fromhex("49ffc2")) + 2
    body[inc_offset] ^= 0x08
    mutated = out / "mutated.elf"
    mutated.write_bytes(bytes(body))
    shutil_copy = out / "mutated.elf.layout.json"
    shutil_copy.write_bytes(Path(layout_for(out, artifact)).read_bytes())
    result = subprocess.run(
        [str(Path(args.tool).resolve()), "verify", str(mutated), str(shutil_copy),
         str(lock), str(Path(args.prover).resolve()), str(out / "mutated-proof.json")],
        capture_output=True, text=True, timeout=300,
    )
    verdict = json.loads(result.stdout)
    assert verdict["proof"] != "verified", (
        f"a corrupted artifact must never verify, got {verdict['proof']}"
    )

    # --- The composition artifact: the wrapper calls the byte-sum
    # callee through the Phase 2 contract discipline - memory-contract
    # discharge at the call site, compilation by inlining - and the
    # resulting one-piece machine code faces exactly the same
    # artifact-first audit.  The audit never sees the composition
    # machinery: it decodes bytes and decides alone.
    compose_source = out / "coreir-compose.amber"
    result = subprocess.run(
        [str(gen_binary()), "--compose", str(compose_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --compose failed: {result.stderr.strip()}"
    compose_lock = Path(str(compose_source) + ".contract-set.json")
    assert compose_lock.exists(), "compose mode must emit the contract-set draft"

    compose_artifact = out / "compose.elf"
    report = cli(args.tool, "build", str(compose_source), "x86-64-linux", str(compose_artifact), timeout=60)
    assert report["proof"] == "unknown", f"compose build failed: {report}"

    report = cli(
        args.tool, "verify", str(compose_artifact), str(layout_for(out, compose_artifact)),
        str(compose_lock), args.prover, str(out / "compose-proof.json"), timeout=300,
    )
    assert report["proof"] == "verified", (
        f"composition artifact not verified: {json.dumps(report)[:400]}"
    )
    print(f"composition x86-64-linux: verified ({report['detail']['obligations']} obligations)")

    # --- The write-side artifact: the byte-copy loop - stores validated
    # by the static memory discipline, lowered through the pinned shim
    # path into the ABI-fixed auditable form - facing the same
    # artifact-first audit.  The contract is the fixed-length output
    # equation of the copy2-chunked precedent; the machine code is
    # length-parametric regardless.
    copy_source = out / "coreir-copy.amber"
    result = subprocess.run(
        [str(gen_binary()), "--copy", str(copy_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --copy failed: {result.stderr.strip()}"
    copy_lock = Path(str(copy_source) + ".contract-set.json")
    assert copy_lock.exists(), "copy mode must emit the contract-set draft"

    copy_artifact = out / "copy.elf"
    report = cli(args.tool, "build", str(copy_source), "x86-64-linux", str(copy_artifact), timeout=60)
    assert report["proof"] == "unknown", f"copy build failed: {report}"

    report = cli(
        args.tool, "verify", str(copy_artifact), str(layout_for(out, copy_artifact)),
        str(copy_lock), args.prover, str(out / "copy-proof.json"), timeout=300,
    )
    assert report["proof"] == "verified", (
        f"copy artifact not verified: {json.dumps(report)[:400]}"
    )
    print(f"copy x86-64-linux: verified ({report['detail']['obligations']} obligations)")

    # mutation of the write-side artifact is never verified either:
    # corrupt the store instruction's encoding byte
    clayout = json.loads(Path(layout_for(out, copy_artifact)).read_bytes())
    cstart, cend = clayout["entries"]["copy8"]
    cbody = bytearray(copy_artifact.read_bytes())
    store_at = cstart + bytes(copy_artifact.read_bytes()[cstart:cend]).index(bytes.fromhex("8807"))
    cbody[store_at] ^= 0x07
    cmutated = out / "copy-mutated.elf"
    cmutated.write_bytes(bytes(cbody))
    cmut_layout = out / "copy-mutated.elf.layout.json"
    cmut_layout.write_bytes(Path(layout_for(out, copy_artifact)).read_bytes())
    result = subprocess.run(
        [str(Path(args.tool).resolve()), "verify", str(cmutated), str(cmut_layout),
         str(copy_lock), str(Path(args.prover).resolve()), str(out / "copy-mutated-proof.json")],
        capture_output=True, text=True, timeout=300,
    )
    verdict = json.loads(result.stdout)
    assert verdict["proof"] != "verified", (
        f"a corrupted write-side artifact must never verify, got {verdict['proof']}"
    )

    # --- The write composition artifact: the caller whose body is one
    # call to the byte-copy callee - the write handoff discharged at
    # compile time, inlined, and facing the audit as one piece.
    cc_source = out / "coreir-compose-copy.amber"
    result = subprocess.run(
        [str(gen_binary()), "--compose-copy", str(cc_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --compose-copy failed: {result.stderr.strip()}"
    cc_lock = Path(str(cc_source) + ".contract-set.json")
    assert cc_lock.exists(), "compose-copy mode must emit the contract-set draft"

    cc_artifact = out / "compose-copy.elf"
    report = cli(args.tool, "build", str(cc_source), "x86-64-linux", str(cc_artifact), timeout=60)
    assert report["proof"] == "unknown", f"compose-copy build failed: {report}"

    report = cli(
        args.tool, "verify", str(cc_artifact), str(layout_for(out, cc_artifact)),
        str(cc_lock), args.prover, str(out / "compose-copy-proof.json"), timeout=300,
    )
    assert report["proof"] == "verified", (
        f"write composition artifact not verified: {json.dumps(report)[:400]}"
    )
    print(f"write composition x86-64-linux: verified ({report['detail']['obligations']} obligations)")

    print("core-ir proof-of-concept acceptance: all checks passed")


if __name__ == "__main__":
    main()
