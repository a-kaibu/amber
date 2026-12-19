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
import copy
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, cli
from harness_common import parse_args, layout_for
import certdoc

def gen_binary() -> Path:
    release = ROOT / "target" / "release"
    for name in ("coreirgen", "coreirgen.exe"):
        candidate = release / name
        if candidate.exists():
            return candidate
    raise AssertionError("coreirgen not built - cargo build --release --bin coreirgen")


def certgen_binary(tool) -> Path:
    exe = "amber-certgen.exe" if sys.platform == "win32" else "amber-certgen"
    path = Path(tool).resolve().parent / exe
    assert path.exists(), f"certgen binary missing at {path}"
    return path


def run_certgen(binary, *args):
    return subprocess.run(
        [str(binary), *args], capture_output=True, text=True,
        encoding="utf-8", errors="replace", timeout=120,
    )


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
    inc_offset = start + text.index(bytes.fromhex("48ffc0")) + 2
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

    # --- The inductive capstone: the compiler as the evidence's author.
    # coreirgen derives the loop invariant, the termination measure and
    # the register correspondences in machine vocabulary from the Core IR
    # ghost annotations; certgen validates that evidence through the same
    # audit the checker runs and emits a certificate; the independent
    # audit then verifies the certificate against the final bytes of the
    # SAME artifact the bounded discipline verified above.  The compiler
    # wrote both the machine code and the evidence - the audit trusts
    # neither.
    evidence_input = out / "coreir-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--evidence", str(evidence_input)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --evidence failed: {result.stderr.strip()}"

    # the derivation is deterministic: a second run is byte-identical -
    # the certificate must be reproducible from the same compiler input.
    evidence_again = out / "coreir-evidence-again.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--evidence", str(evidence_again)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, "second evidence derivation failed"
    assert evidence_input.read_bytes() == evidence_again.read_bytes(), (
        "evidence derivation is not deterministic"
    )

    gen = certgen_binary(args.tool)
    ind_cert = out / "coreir-sum32-certificate.cbor"
    ind_contract = out / "coreir-sum32-contract.cbor"
    result = run_certgen(
        gen, "custom", "sum32", str(source),
        str(evidence_input), str(ind_cert), str(ind_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived evidence: {result.stderr.strip()}"
    )
    contract = certdoc.decode_any(ind_contract.read_bytes())
    assert contract["abi"] == [(6, ("var", "n", "Nat")), (7, ("var", "src", "Nat"))], (
        f"input-len bindings must place length in rsi and input base in rdi: {contract['abi']}"
    )
    assert len(contract["regions"]) == 1, "integer-returning entries have no output region"
    results = contract.get("register_results") or []
    assert len(results) == 1 and results[0][0] == 0, (
        f"the result must be a single rax register postcondition: {results}"
    )

    # the independent audit of the certificate against the exact bytes of
    # the artifact verified by the bounded discipline above - one machine
    # code, two independent proof disciplines.
    ind_body = out / "coreir-sum32-body.bin"
    ind_body.write_bytes(text)
    audit = cli(args.tool, "audit-cert", ind_body, ind_contract, ind_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived certificate did not audit: {audit}"
    )
    print("inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- Negative: evidence whose invariant is one byte short must never
    # be certified, whoever wrote it - the generation-time validation is
    # the same audit, so a wrong compiler invariant fails exactly like a
    # wrong hand-written one.
    doc = certdoc.decode_any(evidence_input.read_bytes())
    wrong = copy.deepcopy(doc)
    wrong["evidence"] = copy.deepcopy(doc["evidence"])
    fold = wrong["evidence"]["bvs"][0][1]
    assert fold[0] == "fold", "derived invariant must be fold-shaped"
    short_high = ("natsub", ("natadd", ("var", "src", "Nat"), ("var", "i", "Nat")), ("natlit", 1))
    wrong["evidence"]["bvs"] = [(wrong["evidence"]["bvs"][0][0],
        ("fold", fold[1], fold[2], fold[3], short_high, fold[5], fold[6], fold[7], fold[8]))]
    wrong_file = out / "coreir-wrong-evidence.cbor"
    wrong_file.write_bytes(certdoc.encode_evidence_input(wrong))
    wrong_cert = out / "coreir-wrong-certificate.cbor"
    result = run_certgen(
        gen, "custom", "sum32", str(source),
        str(wrong_file), str(wrong_cert), out / "coreir-wrong-contract.cbor",
    )
    assert result.returncode != 0, "one-byte-short compiler evidence was certified"
    assert not wrong_cert.exists(), "certificate emitted for invalid derived evidence"

    # --- Negative: the strict-shape measure n - i - correct for the
    # rotated hand-written loops - must be REFUSED for this test-at-top
    # machine loop: the head is reached once with the countdown at zero,
    # where n - i sits at zero on both sides of the decrease obligation.
    # This is the load-bearing semantics of the measure choice, not a
    # syntactic detail.
    strict = copy.deepcopy(doc)
    strict["evidence"] = copy.deepcopy(doc["evidence"])
    strict["evidence"]["measure"] = ("natsub", ("var", "n", "Nat"), ("var", "i", "Nat"))
    strict_file = out / "coreir-strict-evidence.cbor"
    strict_file.write_bytes(certdoc.encode_evidence_input(strict))
    strict_cert = out / "coreir-strict-certificate.cbor"
    result = run_certgen(
        gen, "custom", "sum32", str(source),
        str(strict_file), str(strict_cert), out / "coreir-strict-contract.cbor",
    )
    assert result.returncode != 0, (
        "the rotated-loop measure was certified for a test-at-top loop"
    )
    assert not strict_cert.exists(), "certificate emitted for the wrong measure shape"

    # --- Negative: the certificate is bound to the exact bytes - the
    # mutated artifact of the bounded leg must never audit against the
    # compiler-derived certificate either.
    mut_layout = json.loads((out / "mutated.elf.layout.json").read_bytes())
    mstart, mend = mut_layout["entries"]["sum32"]
    mut_body = out / "coreir-mutated-body.bin"
    mut_body.write_bytes((out / "mutated.elf").read_bytes()[mstart:mend])
    audit = cli(args.tool, "audit-cert", mut_body, ind_contract, ind_cert)
    assert audit["proof"] != "verified", (
        f"mutated machine code audited against the derived certificate: {audit}"
    )

    # --- The forward-counter capstone: the same byte-sum contract, but
    # iterated by index < len rather than countdown == 0.  This leg is the
    # end-to-end test of exact unsigned-branch semantics: bounded control
    # flow follows cmp32/CF precisely, while the inductive audit must use
    # the complement inequality on the exit edge and the bounded length
    # domain for the narrow counter's no-overflow correspondence.
    forward_source = out / "coreir-forward.amber"
    result = subprocess.run(
        [str(gen_binary()), "--forward", str(forward_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --forward failed: {result.stderr.strip()}"
    forward_lock = Path(str(forward_source) + ".contract-set.json")
    assert forward_lock.exists(), "forward mode must emit the contract-set draft"

    forward_flat = out / "forward-flat.bin"
    result = subprocess.run(
        [str(gen_binary()), "--forward-bytes", str(forward_flat)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --forward-bytes failed: {result.stderr.strip()}"

    forward_artifact = out / "forward.elf"
    report = cli(
        args.tool, "build", str(forward_source), "x86-64-linux", str(forward_artifact), timeout=60
    )
    assert report["proof"] == "unknown", f"forward build failed: {report}"
    forward_layout_path = layout_for(out, forward_artifact)
    forward_layout = json.loads(Path(forward_layout_path).read_bytes())
    fstart, fend = forward_layout["entries"]["sum32_forward"]
    forward_text = forward_artifact.read_bytes()[fstart:fend]
    assert forward_text == forward_flat.read_bytes(), (
        "forward backend flat bytes differ from the assembler output: "
        f"{forward_text.hex()} vs {forward_flat.read_bytes().hex()}"
    )

    forward_proof = out / "forward-proof.json"
    report = cli(
        args.tool, "verify", str(forward_artifact), str(forward_layout_path),
        str(forward_lock), args.prover, str(forward_proof), timeout=300,
    )
    assert report["proof"] == "verified", (
        f"forward-counter artifact not verified: {json.dumps(report)[:400]}"
    )
    print(f"forward bounded x86-64-linux: verified ({report['detail']['obligations']} obligations)")

    forward_evidence = out / "coreir-forward-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--forward-evidence", str(forward_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --forward-evidence failed: {result.stderr.strip()}"
    )
    forward_cert = out / "coreir-forward-certificate.cbor"
    forward_contract = out / "coreir-forward-contract.cbor"
    forward_body = out / "coreir-forward-body.bin"
    result = run_certgen(
        gen, "custom", "sum32_forward", str(forward_source),
        str(forward_evidence), str(forward_cert), str(forward_contract), str(forward_body),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived forward evidence: {result.stderr.strip()}"
    )
    forward_contract_doc = certdoc.decode_any(forward_contract.read_bytes())
    assert forward_contract_doc.get("length_domain"), (
        "the narrow forward counter must use the spec's explicit bounded length domain"
    )
    assert forward_contract_doc["length_domain"]["max_len"] == 64
    audit = cli(args.tool, "audit-cert", forward_body, forward_contract, forward_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived forward certificate did not audit: {audit}"
    )
    print("forward inductive x86-64-linux: verified (compiler-derived evidence)")

    # Negative polarity: replacing jae (0f 83) with jb (0f 82) inverts the
    # loop-exit sense while remaining inside the exact decode vocabulary.
    # Neither proof discipline may accept the mutated bytes.
    assert forward_text.count(bytes.fromhex("0f83")) == 1, (
        "the forward body must contain exactly one jae near opcode"
    )
    polarity = bytearray(forward_artifact.read_bytes())
    jump_at = fstart + forward_text.index(bytes.fromhex("0f83")) + 1
    polarity[jump_at] = 0x82
    polarity_artifact = out / "forward-polarity.elf"
    polarity_artifact.write_bytes(bytes(polarity))
    polarity_layout = out / "forward-polarity.elf.layout.json"
    polarity_layout.write_bytes(Path(forward_layout_path).read_bytes())
    result = subprocess.run(
        [str(Path(args.tool).resolve()), "verify", str(polarity_artifact), str(polarity_layout),
         str(forward_lock), str(Path(args.prover).resolve()), str(out / "forward-polarity-proof.json")],
        capture_output=True, text=True, timeout=300,
    )
    verdict = json.loads(result.stdout)
    assert verdict["proof"] != "verified", (
        f"an inverted unsigned branch must never verify, got {verdict['proof']}"
    )
    polarity_body = out / "forward-polarity-body.bin"
    polarity_body.write_bytes(polarity_artifact.read_bytes()[fstart:fend])
    audit = cli(args.tool, "audit-cert", polarity_body, forward_contract, forward_cert)
    assert audit["proof"] != "verified", (
        f"inverted unsigned branch audited against the forward certificate: {audit}"
    )

    # The stronger audit-side pin is semantic rather than digest binding:
    # relink a source package whose mnemonic is inverted, then ask certgen
    # to certify the CORRECT compiler-derived evidence against those exact
    # bytes.  Generation must refuse before any certificate exists.
    polarity_source = out / "coreir-forward-polarity.amber"
    source_text = forward_source.read_text(encoding="utf-8")
    assert source_text.count("jae near block3") == 1
    polarity_source.write_text(
        source_text.replace("jae near block3", "jb near block3", 1), encoding="utf-8"
    )
    polarity_cert = out / "coreir-forward-polarity-certificate.cbor"
    result = run_certgen(
        gen, "custom", "sum32_forward", str(polarity_source),
        str(forward_evidence), str(polarity_cert), out / "coreir-forward-polarity-contract.cbor",
    )
    assert result.returncode != 0, "inverted unsigned branch was certified by the inductive audit"
    assert not polarity_cert.exists(), "certificate emitted for inverted unsigned branch"

    # Negative evidence: a fold one byte short must never be certified for
    # the forward loop either.  The forward clock shape is generation
    # metadata only; the audit still checks the invariant mathematics.
    fdoc = certdoc.decode_any(forward_evidence.read_bytes())
    wrong_forward = copy.deepcopy(fdoc)
    wrong_forward["evidence"] = copy.deepcopy(fdoc["evidence"])
    fold = wrong_forward["evidence"]["bvs"][0][1]
    assert fold[0] == "fold", "forward invariant must be fold-shaped"
    short_high = ("natsub", ("natadd", ("var", "src", "Nat"), ("var", "i", "Nat")), ("natlit", 1))
    wrong_forward["evidence"]["bvs"] = [(wrong_forward["evidence"]["bvs"][0][0],
        ("fold", fold[1], fold[2], fold[3], short_high, fold[5], fold[6], fold[7], fold[8]))]
    wrong_forward_file = out / "coreir-forward-wrong-evidence.cbor"
    wrong_forward_file.write_bytes(certdoc.encode_evidence_input(wrong_forward))
    wrong_forward_cert = out / "coreir-forward-wrong-certificate.cbor"
    result = run_certgen(
        gen, "custom", "sum32_forward", str(forward_source),
        str(wrong_forward_file), str(wrong_forward_cert), out / "coreir-forward-wrong-contract.cbor",
    )
    assert result.returncode != 0, "one-byte-short forward evidence was certified"
    assert not wrong_forward_cert.exists(), "certificate emitted for invalid forward evidence"

    # --- The write-side inductive capstone: the copy loop's evidence.
    # The ghost copy annotation - the write region's prefix of length i
    # already holds the read region's prefix - derives the audit's
    # memory fact mechanically; the termination measure and the cursor
    # correspondences come from the same translation as the sum
    # evidence.  The audit validates the whole against the final bytes
    # of the artifact the bounded discipline verified above.
    copy_evidence = out / "coreir-copy-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--copy-evidence", str(copy_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --copy-evidence failed: {result.stderr.strip()}"
    )
    copy_cert = out / "coreir-copy-certificate.cbor"
    copy_contract = out / "coreir-copy-contract.cbor"
    result = run_certgen(
        gen, "custom", "copy8", str(copy_source),
        str(copy_evidence), str(copy_cert), str(copy_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived copy evidence: {result.stderr.strip()}"
    )
    cdoc = certdoc.decode_any(copy_evidence.read_bytes())
    assert len(cdoc["evidence"]["memory"]) == 1, (
        "the copy evidence must carry exactly one memory copy fact"
    )
    copy_ind_body = out / "coreir-copy-body.bin"
    copy_ind_body.write_bytes(copy_artifact.read_bytes()[cstart:cend])
    audit = cli(args.tool, "audit-cert", copy_ind_body, copy_contract, copy_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived copy certificate did not audit: {audit}"
    )
    print("write inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- Negative: a copy fact one byte short must never be certified -
    # the exit edge cannot establish the full copy the contract demands
    # from a prefix that ends one iteration early.
    wrong_copy = copy.deepcopy(cdoc)
    wrong_copy["evidence"] = copy.deepcopy(cdoc["evidence"])
    mfact = wrong_copy["evidence"]["memory"][0]
    wrong_copy["evidence"]["memory"] = [(
        mfact[0], mfact[1],
        ("natsub", ("var", "i", "Nat"), ("natlit", 1)),
    )]
    wrong_copy_file = out / "coreir-copy-wrong-evidence.cbor"
    wrong_copy_file.write_bytes(certdoc.encode_evidence_input(wrong_copy))
    wrong_copy_cert = out / "coreir-copy-wrong-certificate.cbor"
    result = run_certgen(
        gen, "custom", "copy8", str(copy_source),
        str(wrong_copy_file), str(wrong_copy_cert), out / "coreir-copy-wrong-contract.cbor",
    )
    assert result.returncode != 0, "one-byte-short copy evidence was certified"
    assert not wrong_copy_cert.exists(), "certificate emitted for invalid copy evidence"

    # --- Negative: the mutated write-side artifact of the bounded leg
    # must never audit against the derived copy certificate.
    cmut_body = out / "coreir-copy-mutated-body.bin"
    cmut_body.write_bytes((out / "copy-mutated.elf").read_bytes()[cstart:cend])
    audit = cli(args.tool, "audit-cert", cmut_body, copy_contract, copy_cert)
    assert audit["proof"] != "verified", (
        f"mutated copy machine code audited against the derived certificate: {audit}"
    )

    # --- The multi-loop inductive capstone: two sequential independent
    # countdown loops in one function.  The compiler emits one evidence
    # per loop in machine-layout order; the audit's resolver zips them
    # against the decoded natural loops and validates the transition
    # exactly like the hand-written corpus.
    two_source = out / "twoloop.amber"
    result = subprocess.run(
        [str(gen_binary()), "--twoloop", str(two_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --twoloop failed: {result.stderr.strip()}"
    two_evidence = out / "coreir-twoloop-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--twoloop-evidence", str(two_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --twoloop-evidence failed: {result.stderr.strip()}"
    )
    two_cert = out / "coreir-twoloop-certificate.cbor"
    two_contract = out / "coreir-twoloop-contract.cbor"
    result = run_certgen(
        gen, "custom", "twoloop", str(two_source),
        str(two_evidence), str(two_cert), str(two_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived twoloop evidence: {result.stderr.strip()}"
    )
    tdoc = certdoc.decode_any(two_evidence.read_bytes())
    assert len(tdoc["additional_evidence"]) == 1, (
        "the twoloop evidence must carry one primary plus one additional loop evidence"
    )
    two_artifact = out / "twoloop.elf"
    build = cli(args.tool, "build", two_source, "x86-64-linux", two_artifact)
    assert build["test"] in ("passed", "not_run"), f"twoloop build failed: {build}"
    tlayout = json.loads((out / "twoloop.elf.layout.json").read_bytes())
    tstart, tend = tlayout["entries"]["twoloop"]
    two_body = out / "coreir-twoloop-body.bin"
    two_body.write_bytes(two_artifact.read_bytes()[tstart:tend])
    audit = cli(args.tool, "audit-cert", two_body, two_contract, two_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived twoloop certificate did not audit: {audit}"
    )
    print("multi-loop inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- Negative: the live-in pin is LOAD-BEARING, not incidental.
    # Removing register 6 = n from the first loop's evidence starves the
    # transition: the audit validates the second loop's initialization
    # from a state knowing only what the first invariant pins, and the
    # reinitializing copy reads exactly that register.  The derivation
    # emits the pin because the length is live through loop one - drop
    # it and the certificate must never exist.
    unpinned = copy.deepcopy(tdoc)
    unpinned["evidence"] = copy.deepcopy(tdoc["evidence"])
    kept = [(r, v) for (r, v) in unpinned["evidence"]["nats"] if r != 6]
    assert len(kept) + 1 == len(unpinned["evidence"]["nats"]), (
        "the first loop's evidence must pin register 6 - derivation regression"
    )
    unpinned["evidence"]["nats"] = kept
    unpinned_file = out / "coreir-twoloop-unpinned-evidence.cbor"
    unpinned_file.write_bytes(certdoc.encode_evidence_input(unpinned))
    unpinned_cert = out / "coreir-twoloop-unpinned-certificate.cbor"
    result = run_certgen(
        gen, "custom", "twoloop", str(two_source),
        str(unpinned_file), str(unpinned_cert), out / "coreir-twoloop-unpinned-contract.cbor",
    )
    assert result.returncode != 0, "evidence without the transition pin was certified"
    assert not unpinned_cert.exists(), "certificate emitted for unpinned evidence"

    # --- The dependent-loops capstone: two sequential DEPENDENT copy
    # loops - loop one copies the input into the scratch arena, loop two
    # copies the scratch into the output.  Memory-mediated composition:
    # the first loop's copy fact at its FINAL length is part of the
    # second loop's invariant evidence, the audit's region separation
    # keeps it in scope across the second loop's output writes, and the
    # exit obligation - output holds the input - is exactly the byte-
    # equality chain through the intermediate.  One memory threading,
    # no value ever leaves its region.
    dep_source = out / "deptwo.amber"
    result = subprocess.run(
        [str(gen_binary()), "--deptwo", str(dep_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --deptwo failed: {result.stderr.strip()}"
    dep_evidence = out / "coreir-deptwo-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--deptwo-evidence", str(dep_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --deptwo-evidence failed: {result.stderr.strip()}"
    )
    dep_cert = out / "coreir-deptwo-certificate.cbor"
    dep_contract = out / "coreir-deptwo-contract.cbor"
    result = run_certgen(
        gen, "custom", "deptwo", str(dep_source),
        str(dep_evidence), str(dep_cert), str(dep_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived deptwo evidence: {result.stderr.strip()}"
    )
    ddoc = certdoc.decode_any(dep_evidence.read_bytes())
    assert len(ddoc["additional_evidence"]) == 1, (
        "the deptwo evidence must carry one primary plus one additional loop evidence"
    )
    dep_artifact = out / "deptwo.elf"
    build = cli(args.tool, "build", dep_source, "x86-64-linux", dep_artifact)
    assert build["test"] in ("passed", "not_run"), f"deptwo build failed: {build}"
    dlayout = json.loads((out / "deptwo.elf.layout.json").read_bytes())
    dstart, dend = dlayout["entries"]["deptwo"]
    dep_body = out / "coreir-deptwo-body.bin"
    dep_body.write_bytes(dep_artifact.read_bytes()[dstart:dend])
    audit = cli(args.tool, "audit-cert", dep_body, dep_contract, dep_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived deptwo certificate did not audit: {audit}"
    )
    print("dependent-loops inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- The bounded leg: the machine executes the compiled deptwo
    # artifact concretely.  Loop one writes the scratch arena through
    # input-bank pointer arithmetic past len (the reclassification the
    # machine learned for exactly this shape), loop two reads it back,
    # and the second countdown forms by POINTER SUBTRACTION between the
    # two final cursors - the value-mediated shape executing for real.
    # The output must be the input copied through the scratch exactly,
    # with the preserved tail untouched.
    dep_len = 64
    dep_source_bytes = [(i * 7 + 3) & 0xFF for i in range(dep_len)]
    dep_input = out / "deptwo-model-input.json"
    dep_input.write_text(json.dumps({
        "input": "custom", "entry": "deptwo", "len": dep_len,
        "source": dep_source_bytes, "prior_output": [0x93] * 64,
    }), encoding="utf-8")
    dep_model = cli(
        args.tool, "model", str(dep_artifact), str(out / "deptwo.elf.layout.json"),
        str(out / "deptwo.amber.contract-set.json"), str(dep_input), timeout=120,
    )["detail"]
    dep_output = dep_model["output"]
    assert dep_output[:dep_len] == dep_source_bytes, (
        f"deptwo output is not the input copied through scratch: "
        f"{dep_output[:8]} vs {dep_source_bytes[:8]}"
    )
    assert all(b == 0x93 for b in dep_output[dep_len:]), (
        "deptwo disturbed the preserved output tail"
    )
    print("dependent-loops bounded execution x86-64-linux: output matches the scratch-mediated copy")

    # --- Negative: the carried fact is LOAD-BEARING, not incidental.
    # Dropping the first loop's copy fact from the second loop's
    # invariant evidence breaks the chain exactly where the design says
    # it must: the exit obligation then asks the output to hold the
    # input with only the output-scratch leg in scope, and no rule can
    # finish the composition.  The certificate must never exist.
    second = copy.deepcopy(ddoc)
    second["additional_evidence"] = copy.deepcopy(ddoc["additional_evidence"])
    inner = copy.deepcopy(ddoc["additional_evidence"][0])
    assert len(inner["memory"]) == 2, (
        "the second loop's invariant must carry its own copy fact plus the carried first-loop fact"
    )
    inner["memory"] = inner["memory"][:1]
    second["additional_evidence"] = [inner]
    uncarried_file = out / "coreir-deptwo-uncarried-evidence.cbor"
    uncarried_file.write_bytes(certdoc.encode_evidence_input(second))
    uncarried_cert = out / "coreir-deptwo-uncarried-certificate.cbor"
    result = run_certgen(
        gen, "custom", "deptwo", str(dep_source),
        str(uncarried_file), str(uncarried_cert), out / "coreir-deptwo-uncarried-contract.cbor",
    )
    assert result.returncode != 0, "evidence without the carried fact was certified"
    assert not uncarried_cert.exists(), "certificate emitted for uncarried evidence"

    # --- The composition capstone: the certified callee composed into
    # its caller.  Compilation inlines the call; the SAME derivation
    # reads the embedded loop, because the caller passes its own entry
    # parameters straight through - the callee's loop-carried values
    # resolve to the composition's entry parameters exactly.  No new
    # machinery: the multi-loop translation was already the composition
    # translation, because inlining preserves the SSA structure the
    # derivation reads.
    for leg, mode, entry, artifact, layout_entry in [
        ("compose", "--compose-evidence", "sum32", compose_artifact, "sum32"),
        ("compose-copy", "--compose-copy-evidence", "copy_wrapper", cc_artifact, "copy_wrapper"),
    ]:
        ev = out / f"coreir-{leg}-evidence.cbor"
        result = subprocess.run(
            [str(gen_binary()), mode, str(ev)],
            capture_output=True, text=True, timeout=60,
        )
        assert result.returncode == 0, (
            f"coreirgen {mode} failed: {result.stderr.strip()}"
        )
        cert = out / f"coreir-{leg}-certificate.cbor"
        contract = out / f"coreir-{leg}-contract.cbor"
        src = compose_source if leg == "compose" else cc_source
        result = run_certgen(
            gen, "custom", entry, str(src),
            str(ev), str(cert), str(contract),
        )
        assert result.returncode == 0, (
            f"certgen refused the compiler-derived {leg} evidence: {result.stderr.strip()}"
        )
        clayout = json.loads((out / (artifact.name + ".layout.json")).read_bytes())
        cstart, cend = clayout["entries"][layout_entry]
        body = out / f"coreir-{leg}-body.bin"
        body.write_bytes(artifact.read_bytes()[cstart:cend])
        audit = cli(args.tool, "audit-cert", body, contract, cert)
        assert audit["proof"] == "verified", (
            f"compiler-derived {leg} certificate did not audit: {audit}"
        )
        print(f"composition inductive x86-64-linux ({leg}): verified (compiler-derived evidence)")

    # --- Negative: the composition certificate is bound to the exact
    # composed bytes.  Note the identity wrapper inlines to byte-identical
    # machine code with the standalone artifact - the call frame dissolves
    # completely - so the meaningful byte-binding mutation is the bounded
    # leg's mutated artifact: those bytes must never audit against the
    # composition's certificate either.
    comp_cert = out / "coreir-compose-certificate.cbor"
    comp_contract = out / "coreir-compose-contract.cbor"
    audit = cli(args.tool, "audit-cert", mut_body, comp_contract, comp_cert)
    assert audit["proof"] != "verified", (
        f"mutated machine code audited against the composition certificate: {audit}"
    )

    # --- The pointwise-map inductive capstone: the byte-increment
    # loop.  The stored value carries the backend's explicit
    # extraction mask after the width-narrowing add; the audit reads
    # the mask through its exact bitvector algebra (the all-ones
    # identity), and the compiler-derived evidence carries the
    # contract's own map expression at the partial length.
    map_source = out / "coreir-mapinc.amber"
    result = subprocess.run(
        [str(gen_binary()), "--mapinc", str(map_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --mapinc failed: {result.stderr.strip()}"
    map_lock = Path(str(map_source) + ".contract-set.json")
    assert map_lock.exists(), "mapinc mode must emit the contract-set draft"

    map_artifact = out / "mapinc.elf"
    report = cli(args.tool, "build", str(map_source), "x86-64-linux", str(map_artifact), timeout=60)
    assert report["proof"] == "unknown", f"mapinc build failed: {report}"
    report = cli(
        args.tool, "verify", str(map_artifact), str(layout_for(out, map_artifact)),
        str(map_lock), args.prover, str(out / "mapinc-proof.json"), timeout=300,
    )
    assert report["proof"] == "verified", (
        f"mapinc artifact not verified: {json.dumps(report)[:400]}"
    )
    print(f"mapinc x86-64-linux: verified ({report['detail']['obligations']} obligations)")

    # the derived-evidence inductive leg
    map_evidence = out / "coreir-mapinc-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--mapinc-evidence", str(map_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --mapinc-evidence failed: {result.stderr.strip()}"
    )
    map_cert = out / "coreir-mapinc-certificate.cbor"
    map_contract = out / "coreir-mapinc-contract.cbor"
    result = run_certgen(
        gen, "custom", "mapinc", str(map_source),
        str(map_evidence), str(map_cert), str(map_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived mapinc evidence: {result.stderr.strip()}"
    )
    mdoc = certdoc.decode_any(map_evidence.read_bytes())
    assert len(mdoc["evidence"]["maps"]) == 1, (
        "the mapinc evidence must carry exactly one ranged-map fact"
    )
    mlayout = json.loads(Path(layout_for(out, map_artifact)).read_bytes())
    mstart, mend = mlayout["entries"]["mapinc"]
    map_body = out / "coreir-mapinc-body.bin"
    map_body.write_bytes(map_artifact.read_bytes()[mstart:mend])
    audit = cli(args.tool, "audit-cert", map_body, map_contract, map_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived mapinc certificate did not audit: {audit}"
    )
    print("map inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- Negative: a map fact one byte short must never be certified -
    # the exit edge cannot establish the full map the contract demands
    # from a prefix that ends one iteration early.
    wrong_map = copy.deepcopy(mdoc)
    wrong_map["evidence"] = copy.deepcopy(mdoc["evidence"])
    mfact = wrong_map["evidence"]["maps"][0]
    wrong_map["evidence"]["maps"] = [(
        mfact[0],
        ("natsub", ("var", "i", "Nat"), ("natlit", 1)),
        mfact[2], mfact[3],
    )]
    wrong_map_file = out / "coreir-mapinc-wrong-evidence.cbor"
    wrong_map_file.write_bytes(certdoc.encode_evidence_input(wrong_map))
    wrong_map_cert = out / "coreir-mapinc-wrong-certificate.cbor"
    result = run_certgen(
        gen, "custom", "mapinc", str(map_source),
        str(wrong_map_file), str(wrong_map_cert), out / "coreir-mapinc-wrong-contract.cbor",
    )
    assert result.returncode != 0, "one-byte-short map evidence was certified"
    assert not wrong_map_cert.exists(), "certificate emitted for invalid map evidence"

    # --- Negative: the certificate is bound to the exact bytes -
    # corrupt the store instruction's encoding and the mutation must
    # never audit against the derived certificate.
    mmut = bytearray(map_artifact.read_bytes())
    mstore = mstart + bytes(map_artifact.read_bytes()[mstart:mend]).index(bytes.fromhex("8807"))
    mmut[mstore] ^= 0x07
    mmut_body = out / "coreir-mapinc-mutated-body.bin"
    mmut_body.write_bytes(bytes(mmut)[mstart:mend])
    audit = cli(args.tool, "audit-cert", mmut_body, map_contract, map_cert)
    assert audit["proof"] != "verified", (
        f"mutated mapinc machine code audited against the derived certificate: {audit}"
    )

    # --- The two-input map capstone: the PNG up-filter shape.  The
    # loop reads two input streams positionally; the evidence carries
    # the contract's own two-stream map expression, and the audit
    # validates both load streams against their input regions exactly
    # as the hand-written corpus does.  The derivation never reads the
    # expression - the second input stream is no new machinery.
    upf_source = out / "coreir-upfilter.amber"
    result = subprocess.run(
        [str(gen_binary()), "--upfilter", str(upf_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --upfilter failed: {result.stderr.strip()}"
    upf_lock = Path(str(upf_source) + ".contract-set.json")
    upf_artifact = out / "upfilter.elf"
    report = cli(args.tool, "build", str(upf_source), "x86-64-linux", str(upf_artifact), timeout=60)
    assert report["proof"] == "unknown", f"upfilter build failed: {report}"
    report = cli(
        args.tool, "verify", str(upf_artifact), str(layout_for(out, upf_artifact)),
        str(upf_lock), args.prover, str(out / "upfilter-proof.json"), timeout=300,
    )
    assert report["proof"] == "verified", (
        f"upfilter artifact not verified: {json.dumps(report)[:400]}"
    )
    print(f"upfilter x86-64-linux: verified ({report['detail']['obligations']} obligations)")

    upf_evidence = out / "coreir-upfilter-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--upfilter-evidence", str(upf_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --upfilter-evidence failed: {result.stderr.strip()}"
    )
    upf_cert = out / "coreir-upfilter-certificate.cbor"
    upf_contract = out / "coreir-upfilter-contract.cbor"
    result = run_certgen(
        gen, "custom", "upfilter", str(upf_source),
        str(upf_evidence), str(upf_cert), str(upf_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived upfilter evidence: {result.stderr.strip()}"
    )
    udoc = certdoc.decode_any(upf_evidence.read_bytes())
    assert len(udoc["evidence"]["maps"]) == 1, (
        "the upfilter evidence must carry exactly one ranged-map fact"
    )
    ulayout = json.loads(Path(layout_for(out, upf_artifact)).read_bytes())
    ustart, uend = ulayout["entries"]["upfilter"]
    upf_body = out / "coreir-upfilter-body.bin"
    upf_body.write_bytes(upf_artifact.read_bytes()[ustart:uend])
    audit = cli(args.tool, "audit-cert", upf_body, upf_contract, upf_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived upfilter certificate did not audit: {audit}"
    )
    print("two-input map inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- Negative: the two-input certificate is bound to the exact
    # bytes - corrupt the store instruction's encoding and the mutation
    # must never audit against the derived certificate.
    umut = bytearray(upf_artifact.read_bytes())
    ustore = ustart + bytes(upf_artifact.read_bytes()[ustart:uend]).index(bytes.fromhex("8807"))
    umut[ustore] ^= 0x07
    umut_body = out / "coreir-upfilter-mutated-body.bin"
    umut_body.write_bytes(bytes(umut)[ustart:uend])
    audit = cli(args.tool, "audit-cert", umut_body, upf_contract, upf_cert)
    assert audit["proof"] != "verified", (
        f"mutated upfilter machine code audited against the derived certificate: {audit}"
    )

    # --- The data-dependent capstone: the clamp map - output byte k is
    # min(input(k), 200).  This is the first compiled shape whose VALUES
    # depend on input data: the bounded discipline admits no
    # input-dependent control flow, so the dependence rides the cmp+cmov
    # chain the audit validates exactly.  The cap constant materializes
    # twice inside the chain (comparison operand, then the cmov's
    # else-arm), and the spec is written in the machine's own polarity -
    # select-on-ule with the cap as the then-arm - which is the same
    # mathematical function the IR writes as select-on-ult, because the
    # cmovae complement absorption is exact.
    clamp_source = out / "coreir-clamp8.amber"
    result = subprocess.run(
        [str(gen_binary()), "--clamp", str(clamp_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --clamp failed: {result.stderr.strip()}"
    clamp_lock = Path(str(clamp_source) + ".contract-set.json")
    assert clamp_lock.exists(), "clamp mode must emit the contract-set draft"

    clamp_artifact = out / "clamp8.elf"
    report = cli(args.tool, "build", str(clamp_source), "x86-64-linux", str(clamp_artifact), timeout=60)
    assert report["proof"] == "unknown", f"clamp8 build failed: {report}"
    report = cli(
        args.tool, "verify", str(clamp_artifact), str(layout_for(out, clamp_artifact)),
        str(clamp_lock), args.prover, str(out / "clamp8-proof.json"), timeout=300,
    )
    assert report["proof"] == "verified", (
        f"clamp8 artifact not verified: {json.dumps(report)[:400]}"
    )
    print(f"clamp x86-64-linux: verified ({report['detail']['obligations']} obligations)")

    clamp_evidence = out / "coreir-clamp8-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--clamp-evidence", str(clamp_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --clamp-evidence failed: {result.stderr.strip()}"
    )
    clamp_cert = out / "coreir-clamp8-certificate.cbor"
    clamp_contract = out / "coreir-clamp8-contract.cbor"
    result = run_certgen(
        gen, "custom", "clamp8", str(clamp_source),
        str(clamp_evidence), str(clamp_cert), str(clamp_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived clamp8 evidence: {result.stderr.strip()}"
    )
    cldoc = certdoc.decode_any(clamp_evidence.read_bytes())
    assert len(cldoc["evidence"]["maps"]) == 1, (
        "the clamp8 evidence must carry exactly one ranged-map fact"
    )
    cllayout = json.loads(Path(layout_for(out, clamp_artifact)).read_bytes())
    clstart, clend = cllayout["entries"]["clamp8"]
    clamp_body = out / "coreir-clamp8-body.bin"
    clamp_body.write_bytes(clamp_artifact.read_bytes()[clstart:clend])
    audit = cli(args.tool, "audit-cert", clamp_body, clamp_contract, clamp_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived clamp8 certificate did not audit: {audit}"
    )
    print("clamp inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- The execution leg: the concrete instruction model runs the
    # compiled clamp over adversarial byte choices - below, at, and
    # above the cap - and the output must be the pointwise minimum with
    # the cap exactly, the preserved tail untouched.
    clamp_len = 64
    clamp_source_bytes = [(i * 37 + 11) & 0xFF for i in range(clamp_len)]
    # the generator above strides through the byte range, so values
    # below and above 200 both occur; pin the boundary cases explicitly
    clamp_source_bytes[0] = 199
    clamp_source_bytes[1] = 200
    clamp_source_bytes[2] = 201
    clamp_input = out / "clamp8-model-input.json"
    clamp_input.write_text(json.dumps({
        "input": "custom", "entry": "clamp8", "len": clamp_len,
        "source": clamp_source_bytes, "prior_output": [0x93] * 64,
    }), encoding="utf-8")
    clamp_model = cli(
        args.tool, "model", str(clamp_artifact), str(out / "clamp8.elf.layout.json"),
        str(clamp_lock), str(clamp_input), timeout=120,
    )["detail"]
    clamp_output = clamp_model["output"]
    clamp_want = [min(b, 200) for b in clamp_source_bytes]
    assert clamp_output[:clamp_len] == clamp_want, (
        f"clamp output is not the pointwise minimum with the cap: "
        f"{clamp_output[:8]} vs {clamp_want[:8]}"
    )
    assert all(b == 0x93 for b in clamp_output[clamp_len:]), (
        "clamp8 disturbed the preserved output tail"
    )
    print("clamp bounded execution x86-64-linux: output is the pointwise cap minimum")

    # --- The shift capstone: the two-input average map - output byte k
    # is floor((input(k) + previous(k)) / 2), the mathematical heart of
    # the PNG average filter stripped of its serial row dependency.  The
    # halving is the first shift the compiler emits: the spec language's
    # shr32one is the exact width-32 machine shift the audit vocabulary
    # already decides, and the sum of two zero-extended bytes cannot
    # overflow width 32, so the computation is exact end to end.  The
    # evidence machinery is the up filter's own - a new arithmetic
    # operation enters the pipeline without one new piece of evidence.
    avg_source = out / "coreir-avgmap.amber"
    result = subprocess.run(
        [str(gen_binary()), "--avgmap", str(avg_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --avgmap failed: {result.stderr.strip()}"
    avg_lock = Path(str(avg_source) + ".contract-set.json")
    assert avg_lock.exists(), "avgmap mode must emit the contract-set draft"

    avg_artifact = out / "avgmap.elf"
    report = cli(args.tool, "build", str(avg_source), "x86-64-linux", str(avg_artifact), timeout=60)
    assert report["proof"] == "unknown", f"avgmap build failed: {report}"
    report = cli(
        args.tool, "verify", str(avg_artifact), str(layout_for(out, avg_artifact)),
        str(avg_lock), args.prover, str(out / "avgmap-proof.json"), timeout=300,
    )
    assert report["proof"] == "verified", (
        f"avgmap artifact not verified: {json.dumps(report)[:400]}"
    )
    print(f"avgmap x86-64-linux: verified ({report['detail']['obligations']} obligations)")

    avg_evidence = out / "coreir-avgmap-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--avgmap-evidence", str(avg_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --avgmap-evidence failed: {result.stderr.strip()}"
    )
    avg_cert = out / "coreir-avgmap-certificate.cbor"
    avg_contract = out / "coreir-avgmap-contract.cbor"
    result = run_certgen(
        gen, "custom", "avgmap", str(avg_source),
        str(avg_evidence), str(avg_cert), str(avg_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived avgmap evidence: {result.stderr.strip()}"
    )
    avdoc = certdoc.decode_any(avg_evidence.read_bytes())
    assert len(avdoc["evidence"]["maps"]) == 1, (
        "the avgmap evidence must carry exactly one ranged-map fact"
    )
    avlayout = json.loads(Path(layout_for(out, avg_artifact)).read_bytes())
    avstart, avend = avlayout["entries"]["avgmap"]
    avg_body = out / "coreir-avgmap-body.bin"
    avg_body.write_bytes(avg_artifact.read_bytes()[avstart:avend])
    audit = cli(args.tool, "audit-cert", avg_body, avg_contract, avg_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived avgmap certificate did not audit: {audit}"
    )
    print("average-map inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- The execution leg: the concrete instruction model runs the
    # compiled average over byte pairs straddling every rounding case -
    # equal sums, odd sums (the floor must drop the half), the maximal
    # sum - and the output must be the floored half exactly, the
    # preserved tail untouched.
    avg_len = 64
    avg_source_bytes = [(i * 5 + 1) & 0xFF for i in range(avg_len)]
    avg_prev_bytes = [(i * 3 + 2) & 0xFF for i in range(avg_len)]
    # pin the rounding boundary cases explicitly: odd sums floor down
    avg_source_bytes[0] = 255
    avg_prev_bytes[0] = 255     # 510/2 = 255 exactly
    avg_source_bytes[1] = 254
    avg_prev_bytes[1] = 255     # 509/2 = 254 floored
    avg_source_bytes[2] = 0
    avg_prev_bytes[2] = 1       # 1/2 = 0 floored
    avg_input = out / "avgmap-model-input.json"
    avg_input.write_text(json.dumps({
        "input": "custom", "entry": "avgmap", "len": avg_len,
        "source": avg_source_bytes, "previous": avg_prev_bytes,
        "prior_output": [0x93] * 64,
    }), encoding="utf-8")
    avg_model = cli(
        args.tool, "model", str(avg_artifact), str(out / "avgmap.elf.layout.json"),
        str(avg_lock), str(avg_input), timeout=120,
    )["detail"]
    avg_output = avg_model["output"]
    avg_want = [(a + b) // 2 for a, b in zip(avg_source_bytes, avg_prev_bytes)]
    assert avg_output[:avg_len] == avg_want, (
        f"avgmap output is not the floored half-sum: "
        f"{avg_output[:8]} vs {avg_want[:8]}"
    )
    assert all(b == 0x93 for b in avg_output[avg_len:]), (
        "avgmap disturbed the preserved output tail"
    )
    print("average-map bounded execution x86-64-linux: output is the floored half-sum")

    # --- Negative: the halving is load-bearing arithmetic, not
    # decoration.  Shift the spec rather than the machine - present the
    # correct evidence against a contract whose map keeps the unshifted
    # sum - and certgen must refuse before any certificate exists: the
    # machine halves, the contract would demand the sum, and no proof
    # can equate them.
    unshifted_source = out / "coreir-avgmap-unshifted.amber"
    avg_text = avg_source.read_text(encoding="utf-8")
    assert avg_text.count("shr32one(") == 1, "exactly one halving in the avgmap spec"
    unshifted_text = avg_text.replace("shr32one(add32(zext32(input(k)), zext32(previous(k))))",
                                      "add32(zext32(input(k)), zext32(previous(k)))", 1)
    assert unshifted_text != avg_text, "the spec mutation must apply"
    unshifted_source.write_text(unshifted_text, encoding="utf-8")
    unshifted_cert = out / "coreir-avgmap-unshifted-certificate.cbor"
    result = run_certgen(
        gen, "custom", "avgmap", str(unshifted_source),
        str(avg_evidence), str(unshifted_cert), out / "coreir-avgmap-unshifted-contract.cbor",
    )
    assert result.returncode != 0, "an unshifted-sum contract was certified against the halving machine"
    assert not unshifted_cert.exists(), "certificate emitted for the unshifted contract"
    print("average-map negative: the unshifted-sum contract never certifies")

    # --- The sign-sensitive capstone: the absolute-difference map -
    # output byte k is |input(k) - previous(k)|, the pixel-wise frame
    # difference of the video coding primitive and the arithmetic heart
    # of the PNG Paeth predictor stripped to its core.  The compiler
    # emits the sign-test idiom exactly as the hand-written Paeth
    # migrations compute it - forward difference, backward difference,
    # select on the sign through test+cmovs - and the spec writes the
    # same idiom in slice primitives, the sign bit as shr32(fwd, 31),
    # so artifact and contract meet structurally in the congruence
    # closure.  Signedness enters the compiler through exactly one new
    # comparison operation and no new evidence machinery.
    abs_source = out / "coreir-absmap.amber"
    result = subprocess.run(
        [str(gen_binary()), "--absmap", str(abs_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --absmap failed: {result.stderr.strip()}"
    abs_lock = Path(str(abs_source) + ".contract-set.json")
    assert abs_lock.exists(), "absmap mode must emit the contract-set draft"

    abs_artifact = out / "absmap.elf"
    report = cli(args.tool, "build", str(abs_source), "x86-64-linux", str(abs_artifact), timeout=60)
    assert report["proof"] == "unknown", f"absmap build failed: {report}"
    report = cli(
        args.tool, "verify", str(abs_artifact), str(layout_for(out, abs_artifact)),
        str(abs_lock), args.prover, str(out / "absmap-proof.json"), timeout=300,
    )
    assert report["proof"] == "verified", (
        f"absmap artifact not verified: {json.dumps(report)[:400]}"
    )
    print(f"absmap x86-64-linux: verified ({report['detail']['obligations']} obligations)")

    abs_evidence = out / "coreir-absmap-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--absmap-evidence", str(abs_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --absmap-evidence failed: {result.stderr.strip()}"
    )
    abs_cert = out / "coreir-absmap-certificate.cbor"
    abs_contract = out / "coreir-absmap-contract.cbor"
    result = run_certgen(
        gen, "custom", "absmap", str(abs_source),
        str(abs_evidence), str(abs_cert), str(abs_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived absmap evidence: {result.stderr.strip()}"
    )
    abdoc = certdoc.decode_any(abs_evidence.read_bytes())
    assert len(abdoc["evidence"]["maps"]) == 1, (
        "the absmap evidence must carry exactly one ranged-map fact"
    )
    ablayout = json.loads(Path(layout_for(out, abs_artifact)).read_bytes())
    abstart, abend = ablayout["entries"]["absmap"]
    abs_body = out / "coreir-absmap-body.bin"
    abs_body.write_bytes(abs_artifact.read_bytes()[abstart:abend])
    audit = cli(args.tool, "audit-cert", abs_body, abs_contract, abs_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived absmap certificate did not audit: {audit}"
    )
    print("absolute-difference-map inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- The execution leg: the concrete instruction model runs the
    # compiled absolute difference over byte pairs straddling every
    # sign case - positive difference, negative difference (the cmovs
    # must fire), exact equality (the boundary, difference zero), and
    # the maximal swing 255 vs 0 - and the output must be the true
    # absolute difference exactly, the preserved tail untouched.
    abs_len = 64
    abs_source_bytes = [(i * 5 + 1) & 0xFF for i in range(abs_len)]
    abs_prev_bytes = [(i * 3 + 2) & 0xFF for i in range(abs_len)]
    # pin the sign boundary cases explicitly
    abs_source_bytes[0] = 255
    abs_prev_bytes[0] = 0       # maximal positive difference: 255
    abs_source_bytes[1] = 0
    abs_prev_bytes[1] = 255     # maximal negative difference: cmovs must fire, 255
    abs_source_bytes[2] = 77
    abs_prev_bytes[2] = 77      # exact equality: difference zero, no cmov
    abs_source_bytes[3] = 128
    abs_prev_bytes[3] = 127     # one positive
    abs_source_bytes[4] = 127
    abs_prev_bytes[4] = 128     # one negative
    abs_input = out / "absmap-model-input.json"
    abs_input.write_text(json.dumps({
        "input": "custom", "entry": "absmap", "len": abs_len,
        "source": abs_source_bytes, "previous": abs_prev_bytes,
        "prior_output": [0x93] * 64,
    }), encoding="utf-8")
    abs_model = cli(
        args.tool, "model", str(abs_artifact), str(out / "absmap.elf.layout.json"),
        str(abs_lock), str(abs_input), timeout=120,
    )["detail"]
    abs_output = abs_model["output"]
    abs_want = [abs(a - b) for a, b in zip(abs_source_bytes, abs_prev_bytes)]
    assert abs_output[:abs_len] == abs_want, (
        f"absmap output is not the absolute difference: "
        f"{abs_output[:8]} vs {abs_want[:8]}"
    )
    assert all(b == 0x93 for b in abs_output[abs_len:]), (
        "absmap disturbed the preserved output tail"
    )
    print("absolute-difference-map bounded execution x86-64-linux: output is the exact absolute difference")

    # --- Negative, semantic rather than digest binding: relink a
    # source package whose cmov condition is flipped - cmovs becomes
    # cmovnz, a perfectly decodable instruction of the exact vocabulary
    # computing a wrong function (the backward difference is selected
    # whenever the forward difference is NONZERO rather than negative -
    # the output is the negation for almost every input pair) - then
    # ask certgen to certify the correct compiler-derived evidence
    # against those exact bytes.  Generation must refuse before any
    # certificate exists: the audit proves the certificate binds the
    # SELECTION SEMANTICS, not merely the instruction presence.
    flip_source = out / "coreir-absmap-cmovnz.amber"
    abs_text = abs_source.read_text(encoding="utf-8")
    assert abs_text.count("cmovs ") == 1, "exactly one cmovs in the absmap body"
    assert abs_text.count("0f48") == 1, "the cmovs opcode rides exactly one annotation"
    flip_source.write_text(
        abs_text.replace("cmovs ", "cmovnz ", 1).replace("0f48", "0f45", 1),
        encoding="utf-8",
    )
    flip_cert = out / "coreir-absmap-cmovnz-certificate.cbor"
    result = run_certgen(
        gen, "custom", "absmap", str(flip_source),
        str(abs_evidence), str(flip_cert), out / "coreir-absmap-cmovnz-contract.cbor",
    )
    assert result.returncode != 0, "a condition-flipped cmovs chain was certified by the inductive audit"
    assert not flip_cert.exists(), "certificate emitted for the flipped selection"
    print("absmap negative: cmovs-to-cmovnz semantic mutation never certifies")

    # --- Negative, the width discipline itself: relink a source
    # package whose sign-establishing test is the width-64 form -
    # test r8d, r8d becomes test r8, r8, a perfectly decodable
    # instruction computing a DEAD condition (the width-64 sign bit of
    # a zero-extended width-32 value is always zero, so the cmov never
    # fires and the output is the raw forward difference).  This is the
    # exact bug the certificate generation audit caught in the first
    # lowering of this example; the harness pins it permanently: the
    # certificate must bind the WIDTH of the sign test, not merely the
    # presence of a test instruction.  The byte annotation flips with
    # the mnemonic so the mutated artifact assembles cleanly.
    wide_source = out / "coreir-absmap-widetest.amber"
    assert abs_text.count("test r8d, r8d") == 1, "exactly one width-32 sign test in the absmap body"
    assert abs_text.count("4585c0") == 1, "the width-32 test encoding rides exactly one annotation"
    wide_source.write_text(
        abs_text.replace("test r8d, r8d", "test r8, r8", 1).replace("4585c0", "4d85c0", 1),
        encoding="utf-8",
    )
    wide_cert = out / "coreir-absmap-widetest-certificate.cbor"
    result = run_certgen(
        gen, "custom", "absmap", str(wide_source),
        str(abs_evidence), str(wide_cert), out / "coreir-absmap-widetest-contract.cbor",
    )
    assert result.returncode != 0, "a width-64 sign test was certified - the dead condition must refuse"
    assert not wide_cert.exists(), "certificate emitted for the width-64 sign test"
    print("absmap negative: the width-64 sign test never certifies (the dead-condition discipline)")

    # --- Negative, semantic rather than digest binding: relink a
    # source package whose cmov condition is flipped - cmovae becomes
    # cmovnz, a perfectly decodable instruction of the exact vocabulary
    # computing a wrong function (everything clamps to the cap whenever
    # the byte differs from it) - then ask certgen to certify the
    # correct compiler-derived evidence against those exact bytes.
    # Generation must refuse before any certificate exists: the audit
    # proves the certificate binds the SELECTION SEMANTICS, not merely
    # the instruction presence.  The byte annotation flips with the
    # mnemonic so the mutated artifact assembles cleanly - nothing here
    # tests decode rejection.
    polarity_source = out / "coreir-clamp8-cmovnz.amber"
    clamp_text = clamp_source.read_text(encoding="utf-8")
    assert clamp_text.count("cmovae ") == 1, "exactly one cmov in the clamp body"
    assert clamp_text.count("0f43") == 1, "the cmovae opcode rides exactly one annotation"
    polarity_source.write_text(
        clamp_text.replace("cmovae ", "cmovnz ", 1).replace("0f43", "0f45", 1),
        encoding="utf-8",
    )
    polarity_cert = out / "coreir-clamp8-cmovnz-certificate.cbor"
    result = run_certgen(
        gen, "custom", "clamp8", str(polarity_source),
        str(clamp_evidence), str(polarity_cert), out / "coreir-clamp8-cmovnz-contract.cbor",
    )
    assert result.returncode != 0, "a condition-flipped cmov chain was certified by the inductive audit"
    assert not polarity_cert.exists(), "certificate emitted for the flipped selection"
    print("clamp negative: cmovae-to-cmovnz semantic mutation never certifies")

    # --- The recurrence capstone: the scan map - output byte k is the
    # cumulative byte sum of input positions 0..=k, the PNG sub filter
    # at unit stride stripped to its arithmetic heart.  The compiler
    # carries the running width-32 sum in a register exactly as the
    # contract's own fold accumulates it, storing the low byte each
    # iteration; nothing reads the output back.  The spec writes the
    # scan as the stride-one shape of the hand-written sub4 certificate
    # - a named fold whose bound is the map position plus one - and the
    # evidence derivation resolves the accumulator correspondence
    # through the contract's own recurrence, so artifact and contract
    # share one recurrence key with no new evidence machinery anywhere.
    scan_source = out / "coreir-scanmap.amber"
    result = subprocess.run(
        [str(gen_binary()), "--scanmap", str(scan_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --scanmap failed: {result.stderr.strip()}"
    scan_lock = Path(str(scan_source) + ".contract-set.json")
    assert scan_lock.exists(), "scanmap mode must emit the contract-set draft"

    scan_artifact = out / "scanmap.elf"
    report = cli(args.tool, "build", str(scan_source), "x86-64-linux", str(scan_artifact), timeout=60)
    assert report["proof"] == "unknown", f"scanmap build failed: {report}"
    report = cli(
        args.tool, "verify", str(scan_artifact), str(layout_for(out, scan_artifact)),
        str(scan_lock), args.prover, str(out / "scanmap-proof.json"), timeout=300,
    )
    assert report["proof"] == "verified", (
        f"scanmap artifact not verified: {json.dumps(report)[:400]}"
    )
    print(f"scanmap x86-64-linux: verified ({report['detail']['obligations']} obligations)")

    scan_evidence = out / "coreir-scanmap-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--scanmap-evidence", str(scan_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --scanmap-evidence failed: {result.stderr.strip()}"
    )
    scan_cert = out / "coreir-scanmap-certificate.cbor"
    scan_contract = out / "coreir-scanmap-contract.cbor"
    result = run_certgen(
        gen, "custom", "scanmap", str(scan_source),
        str(scan_evidence), str(scan_cert), str(scan_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived scanmap evidence: {result.stderr.strip()}"
    )
    scdoc = certdoc.decode_any(scan_evidence.read_bytes())
    assert len(scdoc["evidence"]["maps"]) == 1, (
        "the scanmap evidence must carry exactly one ranged-map fact"
    )
    sclayout = json.loads(Path(layout_for(out, scan_artifact)).read_bytes())
    scstart, scend = sclayout["entries"]["scanmap"]
    scan_body = out / "coreir-scanmap-body.bin"
    scan_body.write_bytes(scan_artifact.read_bytes()[scstart:scend])
    audit = cli(args.tool, "audit-cert", scan_body, scan_contract, scan_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived scanmap certificate did not audit: {audit}"
    )
    print("scanmap inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- The execution leg: the concrete instruction model runs the
    # compiled scan over input bytes whose cumulative sums wrap the byte
    # width repeatedly - heavy 255 regions accumulate far past one full
    # wrap - and the output must be the exact modular cumulative sum at
    # every position, the preserved tail untouched.
    scan_len = 64
    scan_source_bytes = [(i * 7 + 3) & 0xFF for i in range(scan_len)]
    # pin the wrap boundary cases explicitly: position 0 is the lone
    # first byte, the 255 run wraps the accumulator repeatedly, and the
    # tail bytes re-wrap small sums.
    scan_source_bytes[0] = 200
    scan_source_bytes[1] = 100     # cumulative 300 -> 44, the first wrap
    scan_source_bytes[2] = 255
    scan_source_bytes[3] = 255
    scan_source_bytes[4] = 1
    scan_input = out / "scanmap-model-input.json"
    scan_input.write_text(json.dumps({
        "input": "custom", "entry": "scanmap", "len": scan_len,
        "source": scan_source_bytes, "prior_output": [0x93] * 64,
    }), encoding="utf-8")
    scan_model = cli(
        args.tool, "model", str(scan_artifact), str(out / "scanmap.elf.layout.json"),
        str(scan_lock), str(scan_input), timeout=120,
    )["detail"]
    scan_output = scan_model["output"]
    scan_want = []
    scan_acc = 0
    for b in scan_source_bytes:
        scan_acc = (scan_acc + b) & 0xFF
        scan_want.append(scan_acc)
    assert scan_output[:scan_len] == scan_want, (
        f"scanmap output is not the cumulative byte sum: "
        f"{scan_output[:8]} vs {scan_want[:8]}"
    )
    assert all(b == 0x93 for b in scan_output[scan_len:]), (
        "scanmap disturbed the preserved output tail"
    )
    print("scanmap bounded execution x86-64-linux: output is the cumulative byte sum")

    # --- Negative, the recurrence arithmetic itself: relink a source
    # package whose accumulation adds with the wrong sign - add becomes
    # sub, a perfectly decodable instruction of the exact vocabulary
    # computing a perfectly wrong function (the running difference, not
    # the running sum) - then ask certgen to certify the correct
    # compiler-derived evidence against those exact bytes.  Generation
    # must refuse before any certificate exists: the certificate binds
    # the ACCUMULATION SEMANTICS, not merely the presence of arithmetic.
    # The byte annotation flips with the mnemonic so the mutated
    # artifact assembles cleanly.
    scan_text = scan_source.read_text(encoding="utf-8")
    assert scan_text.count("add r8d, edx") == 1, "exactly one accumulation add in the scanmap body"
    assert scan_text.count("4101d0") == 1, "the accumulation encoding rides exactly one annotation"
    subscan_source = out / "coreir-scanmap-sub.amber"
    subscan_source.write_text(
        scan_text.replace("add r8d, edx", "sub r8d, edx", 1).replace("4101d0", "4129d0", 1),
        encoding="utf-8",
    )
    subscan_cert = out / "coreir-scanmap-sub-certificate.cbor"
    result = run_certgen(
        gen, "custom", "scanmap", str(subscan_source),
        str(scan_evidence), str(subscan_cert), out / "coreir-scanmap-sub-contract.cbor",
    )
    assert result.returncode != 0, "a subtracting recurrence was certified as the cumulative scan"
    assert not subscan_cert.exists(), "certificate emitted for the subtracting recurrence"
    print("scanmap negative: the subtracting recurrence never certifies")

    # --- Negative, the fold bound itself: shift the spec rather than
    # the machine - present the correct evidence against a contract
    # whose scan misses the current byte, the fold bound k+1 becoming k
    # - and certgen must refuse before any certificate exists: at every
    # position the machine accumulates input(k) into output k, the
    # contract would demand the prefix WITHOUT it, and no proof can
    # equate them.  This pins the exact recurrence arithmetic the
    # fold-unfolding congruence certifies.
    offbyone_source = out / "coreir-scanmap-offbyone.amber"
    assert scan_text.count("fold(i, 0, k + 1,") == 1, "exactly one scan fold in the spec"
    offbyone_text = scan_text.replace("fold(i, 0, k + 1,", "fold(i, 0, k,", 1)
    assert offbyone_text != scan_text, "the spec mutation must apply"
    offbyone_source.write_text(offbyone_text, encoding="utf-8")
    offbyone_cert = out / "coreir-scanmap-offbyone-certificate.cbor"
    result = run_certgen(
        gen, "custom", "scanmap", str(offbyone_source),
        str(scan_evidence), str(offbyone_cert), out / "coreir-scanmap-offbyone-contract.cbor",
    )
    assert result.returncode != 0, "an off-by-one scan contract was certified against the true scan"
    assert not offbyone_cert.exists(), "certificate emitted for the off-by-one scan contract"
    print("scanmap negative: the off-by-one scan contract never certifies")

    # --- The memory-carried capstone: the subscan - the scanmap
    # contract computed through output readback instead of a register
    # accumulator, the true PNG sub-filter shape at unit stride.  A
    # straight-line peel copies the first input byte, and the loop reads
    # the output byte one position back through a trailing cursor - the
    # recurrence rides MEMORY, and the audit's write-chain discipline is
    # what proves the loaded byte is the scan the contract describes.
    # The evidence derivation reads the map frontier off the machine's
    # own store cursor - length i+1, the peel's intercept - and carries
    # no accumulator correspondence at all.
    sub_source = out / "coreir-subscan.amber"
    result = subprocess.run(
        [str(gen_binary()), "--subscan", str(sub_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --subscan failed: {result.stderr.strip()}"
    sub_lock = Path(str(sub_source) + ".contract-set.json")
    assert sub_lock.exists(), "subscan mode must emit the contract-set draft"

    # the bounded pointwise audit is not a leg of this shape: unrolling
    # a recurrence positionally means every output depends on the whole
    # prefix through memory, the quadratic shape the memory-mediated
    # deptwo copy already documents as beyond the bounded discipline -
    # the inductive audit is the proof of the recurrence, exactly what
    # the evidence machinery exists for.  The artifact builds for the
    # concrete execution leg.
    sub_artifact = out / "subscan.elf"
    build = cli(args.tool, "build", str(sub_source), "x86-64-linux", str(sub_artifact))
    assert build["test"] in ("passed", "not_run"), f"subscan build failed: {build}"

    sub_evidence = out / "coreir-subscan-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--subscan-evidence", str(sub_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --subscan-evidence failed: {result.stderr.strip()}"
    )
    sub_cert = out / "coreir-subscan-certificate.cbor"
    sub_contract = out / "coreir-subscan-contract.cbor"
    result = run_certgen(
        gen, "custom", "subscan", str(sub_source),
        str(sub_evidence), str(sub_cert), str(sub_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived subscan evidence: {result.stderr.strip()}"
    )
    sudoc = certdoc.decode_any(sub_evidence.read_bytes())
    assert len(sudoc["evidence"]["maps"]) == 1, (
        "the subscan evidence must carry exactly one ranged-map fact"
    )
    assert sudoc["evidence"]["bvs"] == [], (
        "the memory-carried recurrence must carry no accumulator correspondence"
    )
    sulayout = json.loads((out / "subscan.elf.layout.json").read_bytes())
    sustart, suend = sulayout["entries"]["subscan"]
    sub_body = out / "coreir-subscan-body.bin"
    sub_body.write_bytes(sub_artifact.read_bytes()[sustart:suend])
    audit = cli(args.tool, "audit-cert", sub_body, sub_contract, sub_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived subscan certificate did not audit: {audit}"
    )
    print("subscan inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- The execution leg: the concrete instruction model runs the
    # memory-carried scan over the same adversarial bytes as the
    # register-carried one - and the outputs must agree exactly, one
    # contract honored by two implementations.  The readback never
    # observes the prior output fill: every position the loop reads is
    # one the machine itself wrote, the peel first.
    sub_input = out / "subscan-model-input.json"
    sub_input.write_text(json.dumps({
        "input": "custom", "entry": "subscan", "len": scan_len,
        "source": scan_source_bytes, "prior_output": [0x93] * 64,
    }), encoding="utf-8")
    sub_model = cli(
        args.tool, "model", str(sub_artifact), str(out / "subscan.elf.layout.json"),
        str(out / "coreir-subscan.amber.contract-set.json"), str(sub_input), timeout=120,
    )["detail"]
    sub_output = sub_model["output"]
    assert sub_output[:scan_len] == scan_want, (
        f"subscan output is not the cumulative byte sum: "
        f"{sub_output[:8]} vs {scan_want[:8]}"
    )
    assert all(b == 0x93 for b in sub_output[scan_len:]), (
        "subscan disturbed the preserved output tail"
    )
    print("subscan bounded execution x86-64-linux: output is the cumulative byte sum")

    # --- Negative, the recurrence arithmetic itself: the accumulation
    # add becomes sub through the exact decodable vocabulary, the same
    # semantic mutation the register-carried scan refuses - the machine
    # computes the running difference of readback and input, and no
    # proof can equate it with the cumulative sum.
    sub_text = sub_source.read_text(encoding="utf-8")
    assert sub_text.count("add r8d, ecx") == 1, "exactly one accumulation add in the subscan body"
    assert sub_text.count("4101c8") == 1, "the accumulation encoding rides exactly one annotation"
    subsub_source = out / "coreir-subscan-sub.amber"
    subsub_source.write_text(
        sub_text.replace("add r8d, ecx", "sub r8d, ecx", 1).replace("4101c8", "4129c8", 1),
        encoding="utf-8",
    )
    subsub_cert = out / "coreir-subscan-sub-certificate.cbor"
    result = run_certgen(
        gen, "custom", "subscan", str(subsub_source),
        str(sub_evidence), str(subsub_cert), out / "coreir-subscan-sub-contract.cbor",
    )
    assert result.returncode != 0, "a subtracting readback recurrence was certified as the scan"
    assert not subsub_cert.exists(), "certificate emitted for the subtracting readback recurrence"
    print("subscan negative: the subtracting recurrence never certifies")

    # --- Negative, the write frontier itself: the memory-carried
    # readback is sound exactly because position i is ALREADY written
    # when iteration i reads it - the map fact's length i+1 is what
    # covers the readback position.  Understate the length to the
    # pointwise i and the coverage disappears: certgen must refuse the
    # mutated evidence before any certificate exists.  This pins the
    # write-frontier discipline the whole memory-carried shape turns on.
    one = ("natlit", 1)
    ivar = ("var", "i", "Nat")
    sudeeper = certdoc.decode_any(sub_evidence.read_bytes())
    sudeeper["evidence"]["maps"][0] = (
        sudeeper["evidence"]["maps"][0][0], ivar,
        sudeeper["evidence"]["maps"][0][2], sudeeper["evidence"]["maps"][0][3],
    )
    under_evidence = out / "coreir-subscan-understated-evidence.cbor"
    under_evidence.write_bytes(certdoc.encode_evidence_input(sudeeper))
    under_cert = out / "coreir-subscan-understated-certificate.cbor"
    result = run_certgen(
        gen, "custom", "subscan", str(sub_source),
        str(under_evidence), str(under_cert), out / "coreir-subscan-understated-contract.cbor",
    )
    assert result.returncode != 0, (
        "evidence understating the write frontier was certified - "
        "the readback coverage must be load-bearing"
    )
    assert not under_cert.exists(), "certificate emitted for the understated frontier"
    print("subscan negative: the understated write frontier never certifies")

    # --- The strided capstone: the subscan4 - the PNG sub filter at
    # bytes-per-pixel four exactly as the hand-written sub4 certificate
    # carries it.  The peel copies four positions straight-line, the
    # loop trails the write cursor by the stride, and the contract is
    # the lane-decomposed fold verbatim - the position decomposes into
    # lane and step by the division arithmetic, the audit closing the
    # recurrence step exactly as it does for the hand-written machine.
    # Nothing in the derivation machinery is stride-aware: the stride
    # lives in the affine intercepts the solver already carries.
    sub4_source = out / "coreir-subscan4.amber"
    result = subprocess.run(
        [str(gen_binary()), "--subscan4", str(sub4_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --subscan4 failed: {result.stderr.strip()}"
    sub4_lock = Path(str(sub4_source) + ".contract-set.json")
    assert sub4_lock.exists(), "subscan4 mode must emit the contract-set draft"

    sub4_artifact = out / "subscan4.elf"
    build = cli(args.tool, "build", str(sub4_source), "x86-64-linux", str(sub4_artifact))
    assert build["test"] in ("passed", "not_run"), f"subscan4 build failed: {build}"

    sub4_evidence = out / "coreir-subscan4-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--subscan4-evidence", str(sub4_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --subscan4-evidence failed: {result.stderr.strip()}"
    )
    sub4_cert = out / "coreir-subscan4-certificate.cbor"
    sub4_contract = out / "coreir-subscan4-contract.cbor"
    result = run_certgen(
        gen, "custom", "subscan4", str(sub4_source),
        str(sub4_evidence), str(sub4_cert), str(sub4_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived subscan4 evidence: {result.stderr.strip()}"
    )
    s4doc = certdoc.decode_any(sub4_evidence.read_bytes())
    assert len(s4doc["evidence"]["maps"]) == 1, (
        "the subscan4 evidence must carry exactly one ranged-map fact"
    )
    assert s4doc["evidence"]["bvs"] == [], (
        "the strided recurrence must carry no accumulator correspondence"
    )
    s4layout = json.loads((out / "subscan4.elf.layout.json").read_bytes())
    s4start, s4end = s4layout["entries"]["subscan4"]
    sub4_body = out / "coreir-subscan4-body.bin"
    sub4_body.write_bytes(sub4_artifact.read_bytes()[s4start:s4end])
    audit = cli(args.tool, "audit-cert", sub4_body, sub4_contract, sub4_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived subscan4 certificate did not audit: {audit}"
    )
    print("subscan4 inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- The execution leg: the concrete instruction model runs the
    # strided scan over the same adversarial bytes - the output must be
    # the lane-wise cumulative sum: every position carries the modular
    # sum of the input bytes one lane apart down to the peel.
    sub4_input = out / "subscan4-model-input.json"
    sub4_input.write_text(json.dumps({
        "input": "custom", "entry": "subscan4", "len": scan_len,
        "source": scan_source_bytes, "prior_output": [0x93] * 64,
    }), encoding="utf-8")
    sub4_model = cli(
        args.tool, "model", str(sub4_artifact), str(out / "subscan4.elf.layout.json"),
        str(sub4_lock), str(sub4_input), timeout=120,
    )["detail"]
    sub4_output = sub4_model["output"]
    s4want = []
    for k in range(scan_len):
        acc = 0
        j = k
        while j >= 0:
            acc = (acc + scan_source_bytes[j]) & 0xFF
            j -= 4
        s4want.append(acc)
    assert sub4_output[:scan_len] == s4want, (
        f"subscan4 output is not the strided cumulative sum: "
        f"{sub4_output[:8]} vs {s4want[:8]}"
    )
    assert all(b == 0x93 for b in sub4_output[scan_len:]), (
        "subscan4 disturbed the preserved output tail"
    )
    print("subscan4 bounded execution x86-64-linux: output is the strided cumulative byte sum")

    # --- Negative, the recurrence arithmetic: the accumulation add
    # becomes sub through the exact decodable vocabulary, the same
    # semantic mutation the unit-stride scan refuses.
    sub4_text = sub4_source.read_text(encoding="utf-8")
    assert sub4_text.count("add r8d, ecx") == 1, "exactly one accumulation add in the subscan4 body"
    assert sub4_text.count("4101c8") == 1, "the accumulation encoding rides exactly one annotation"
    sub4sub_source = out / "coreir-subscan4-sub.amber"
    sub4sub_source.write_text(
        sub4_text.replace("add r8d, ecx", "sub r8d, ecx", 1).replace("4101c8", "4129c8", 1),
        encoding="utf-8",
    )
    sub4sub_cert = out / "coreir-subscan4-sub-certificate.cbor"
    result = run_certgen(
        gen, "custom", "subscan4", str(sub4sub_source),
        str(sub4_evidence), str(sub4sub_cert), out / "coreir-subscan4-sub-contract.cbor",
    )
    assert result.returncode != 0, "a subtracting strided recurrence was certified as the scan"
    assert not sub4sub_cert.exists(), "certificate emitted for the subtracting strided recurrence"
    print("subscan4 negative: the subtracting recurrence never certifies")

    # --- Negative, the write frontier: understate the length to the
    # bare iteration count and the readback position is uncovered -
    # certgen must refuse before any certificate exists, the same
    # frontier discipline the unit-stride scan pins.
    s4deeper = certdoc.decode_any(sub4_evidence.read_bytes())
    s4deeper["evidence"]["maps"][0] = (
        s4deeper["evidence"]["maps"][0][0], ivar,
        s4deeper["evidence"]["maps"][0][2], s4deeper["evidence"]["maps"][0][3],
    )
    s4under_evidence = out / "coreir-subscan4-understated-evidence.cbor"
    s4under_evidence.write_bytes(certdoc.encode_evidence_input(s4deeper))
    s4under_cert = out / "coreir-subscan4-understated-certificate.cbor"
    result = run_certgen(
        gen, "custom", "subscan4", str(sub4_source),
        str(s4under_evidence), str(s4under_cert), out / "coreir-subscan4-understated-contract.cbor",
    )
    assert result.returncode != 0, (
        "evidence understating the strided write frontier was certified"
    )
    assert not s4under_cert.exists(), "certificate emitted for the understated strided frontier"
    print("subscan4 negative: the understated write frontier never certifies")

    # --- The non-telescoping capstone: the average scan - the
    # arithmetic heart of the PNG average predictor, exactly the
    # hand-written avg migration's certificate shape compiled.  The
    # scan recurrences telescope into input-only sums; the average's
    # fold step mixes the input byte with the accumulator's own halved
    # value - shr32one(and32(acc, 255)) - a genuine nonlinear
    # recurrence.  The machine carries the accumulator in a register,
    # masking before halving exactly as the spec step reads, so nothing
    # in the recurrence path ever truncates and the fold-unfolding
    # congruence closes syntactically.  (The memory-carried shape of
    # the same contract is the avgfilter increment below: the readback
    # byte IS the masked accumulator through the v20 zext-of-trunc
    # canonicalization in the trusted base - what no boundedness lemma
    # could ever join, the bitwise identity joins exactly.)
    avg_source = out / "coreir-avgscan.amber"
    result = subprocess.run(
        [str(gen_binary()), "--avgscan", str(avg_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --avgscan failed: {result.stderr.strip()}"
    avg_lock = Path(str(avg_source) + ".contract-set.json")
    assert avg_lock.exists(), "avgscan mode must emit the contract-set draft"

    avg_artifact = out / "avgscan.elf"
    report = cli(args.tool, "build", str(avg_source), "x86-64-linux", str(avg_artifact), timeout=60)
    assert report["proof"] == "unknown", f"avgscan build failed: {report}"
    report = cli(
        args.tool, "verify", str(avg_artifact), str(layout_for(out, avg_artifact)),
        str(avg_lock), args.prover, str(out / "avgscan-proof.json"), timeout=300,
    )
    assert report["proof"] == "verified", (
        f"avgscan artifact not verified: {json.dumps(report)[:400]}"
    )
    print(f"avgscan x86-64-linux: verified ({report['detail']['obligations']} obligations)")

    avg_evidence = out / "coreir-avgscan-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--avgscan-evidence", str(avg_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --avgscan-evidence failed: {result.stderr.strip()}"
    )
    avg_cert = out / "coreir-avgscan-certificate.cbor"
    avg_contract = out / "coreir-avgscan-contract.cbor"
    result = run_certgen(
        gen, "custom", "avgscan", str(avg_source),
        str(avg_evidence), str(avg_cert), str(avg_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived avgscan evidence: {result.stderr.strip()}"
    )
    avdoc = certdoc.decode_any(avg_evidence.read_bytes())
    assert len(avdoc["evidence"]["maps"]) == 1, (
        "the avgscan evidence must carry exactly one ranged-map fact"
    )
    assert len(avdoc["evidence"]["bvs"]) == 1, (
        "the register-carried recurrence must carry exactly one accumulator correspondence"
    )
    avlayout = json.loads(Path(layout_for(out, avg_artifact)).read_bytes())
    avstart, avend = avlayout["entries"]["avgscan"]
    avg_body = out / "coreir-avgscan-body.bin"
    avg_body.write_bytes(avg_artifact.read_bytes()[avstart:avend])
    audit = cli(args.tool, "audit-cert", avg_body, avg_contract, avg_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived avgscan certificate did not audit: {audit}"
    )
    print("avgscan inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- The execution leg: the concrete instruction model runs the
    # compiled average recurrence over input bytes exercising the mask
    # arithmetic - the accumulator repeatedly exceeds a byte after the
    # add, so the mask before halving is load-bearing at every step -
    # and the output must be the exact recurrence the spec fold
    # describes, the preserved tail untouched.
    avg_len = 64
    avg_source_bytes = [(i * 11 + 7) & 0xFF for i in range(avg_len)]
    # pin the masking boundary cases explicitly: heavy bytes push the
    # sum far past 255 so the mask discards real bits before the halve,
    # and zero runs let the recurrence decay through repeated halving.
    avg_source_bytes[0] = 250
    avg_source_bytes[1] = 250
    avg_source_bytes[2] = 250
    avg_source_bytes[3] = 0
    avg_source_bytes[4] = 0
    avg_source_bytes[5] = 255
    avg_input = out / "avgscan-model-input.json"
    avg_input.write_text(json.dumps({
        "input": "custom", "entry": "avgscan", "len": avg_len,
        "source": avg_source_bytes, "prior_output": [0x93] * 64,
    }), encoding="utf-8")
    avg_model = cli(
        args.tool, "model", str(avg_artifact), str(out / "avgscan.elf.layout.json"),
        str(avg_lock), str(avg_input), timeout=120,
    )["detail"]
    avg_output = avg_model["output"]
    avg_want = []
    avg_acc = 0
    for b in avg_source_bytes:
        avg_acc = b + ((avg_acc & 255) >> 1)
        avg_want.append(avg_acc & 0xFF)
    assert avg_output[:avg_len] == avg_want, (
        f"avgscan output is not the masked-halved recurrence: "
        f"{avg_output[:8]} vs {avg_want[:8]}"
    )
    assert all(b == 0x93 for b in avg_output[avg_len:]), (
        "avgscan disturbed the preserved output tail"
    )
    print("avgscan bounded execution x86-64-linux: output is the masked-halved recurrence")

    # --- Negative, the mask itself: relink a source package whose
    # recurrence mask drops a bit - and edx, 255 becoming and edx, 254,
    # a perfectly decodable instruction of the exact vocabulary
    # computing a perfectly wrong function (the low bit of the
    # accumulator cleared before every halve) - then ask certgen to
    # certify the correct compiler-derived evidence against those exact
    # bytes.  Generation must refuse before any certificate exists: the
    # certificate binds the NONLINEAR recurrence arithmetic, the part
    # of the average that never telescopes.  This is the pin unique to
    # the non-telescoping shape: the scan recurrences have no mask in
    # the recurrence path at all.
    avg_text = avg_source.read_text(encoding="utf-8")
    assert avg_text.count("and edx, 255") == 1, "exactly one recurrence mask in the avgscan body"
    assert avg_text.count("81e2ff000000") == 1, "the recurrence mask encoding rides exactly one annotation"
    maskmut_source = out / "coreir-avgscan-maskmut.amber"
    maskmut_source.write_text(
        avg_text.replace("and edx, 255", "and edx, 254", 1).replace("81e2ff000000", "81e2fe000000", 1),
        encoding="utf-8",
    )
    maskmut_cert = out / "coreir-avgscan-maskmut-certificate.cbor"
    result = run_certgen(
        gen, "custom", "avgscan", str(maskmut_source),
        str(avg_evidence), str(maskmut_cert), out / "coreir-avgscan-maskmut-contract.cbor",
    )
    assert result.returncode != 0, "a bit-dropping mask was certified as the average recurrence"
    assert not maskmut_cert.exists(), "certificate emitted for the bit-dropping mask"
    print("avgscan negative: the bit-dropping mask never certifies")

    # --- Negative, the halving itself: the shift count becomes two -
    # the quartering recurrence, the c1 form canonical for a count
    # outside one - the recurrence arithmetic differing exactly where
    # the average's nonlinearity lives.
    assert avg_text.count("shr edx, 1") == 1, "exactly one halving shift in the avgscan body"
    assert avg_text.count("d1ea") == 1, "the halving encoding rides exactly one annotation"
    shrmut_source = out / "coreir-avgscan-shrmut.amber"
    shrmut_source.write_text(
        avg_text.replace("shr edx, 1", "shr edx, 2", 1).replace("d1ea", "c1ea02", 1),
        encoding="utf-8",
    )
    shrmut_cert = out / "coreir-avgscan-shrmut-certificate.cbor"
    result = run_certgen(
        gen, "custom", "avgscan", str(shrmut_source),
        str(avg_evidence), str(shrmut_cert), out / "coreir-avgscan-shrmut-contract.cbor",
    )
    assert result.returncode != 0, "a quartering recurrence was certified as the average scan"
    assert not shrmut_cert.exists(), "certificate emitted for the quartering recurrence"
    print("avgscan negative: the quartering recurrence never certifies")

    # --- Negative, the fold bound itself: the scan discipline's own
    # mutation, the bound k+1 becoming k - at every position the machine
    # accumulates input(k) into output k, the contract would demand the
    # prefix WITHOUT it, and no proof can equate them.
    avgoff_source = out / "coreir-avgscan-offbyone.amber"
    assert avg_text.count("fold(j, 0, k + 1,") == 1, "exactly one scan fold in the spec"
    avgoff_text = avg_text.replace("fold(j, 0, k + 1,", "fold(j, 0, k,", 1)
    assert avgoff_text != avg_text, "the spec mutation must apply"
    avgoff_source.write_text(avgoff_text, encoding="utf-8")
    avgoff_cert = out / "coreir-avgscan-offbyone-certificate.cbor"
    result = run_certgen(
        gen, "custom", "avgscan", str(avgoff_source),
        str(avg_evidence), str(avgoff_cert), out / "coreir-avgscan-offbyone-contract.cbor",
    )
    assert result.returncode != 0, "an off-by-one scan contract was certified against the true average scan"
    assert not avgoff_cert.exists(), "certificate emitted for the off-by-one scan contract"
    print("avgscan negative: the off-by-one scan contract never certifies")

    # --- The memory-carried nonlinear capstone: the average filter -
    # the true PNG average-predictor shape, the recurrence the whole
    # audit extension turns on.  Same contract as the register-carried
    # avgscan exactly, computed the way the filter actually computes
    # it: the loop reads its own output byte one position back through
    # a trailing cursor, halves it at width 32, adds the input byte,
    # and stores the low byte.  No mask instruction exists anywhere in
    # the recurrence path - the readback byte is a byte already, and
    # the zext-of-trunc the load semantics produces IS the spec's mask
    # through the canonicalization in the trusted base.  The peel is
    # the subscan's: the first position straight-line, the write
    # frontier i+1 covering the readback exactly.  What no hand-written
    # certificate ever closed inductively - positional unrolling was
    # the only answer the rows migrations had - the compiler now
    # certifies: the first memory-carried nonlinear recurrence with a
    # machine-checked inductive proof anywhere in the project.
    avgf_source = out / "coreir-avgfilter.amber"
    result = subprocess.run(
        [str(gen_binary()), "--avgfilter", str(avgf_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --avgfilter failed: {result.stderr.strip()}"
    avgf_lock = Path(str(avgf_source) + ".contract-set.json")
    assert avgf_lock.exists(), "avgfilter mode must emit the contract-set draft"

    # the bounded pointwise audit is no more a leg of this shape than
    # of the subscan's - positional unrolling of a memory-carried
    # recurrence is the quadratic shape beyond the bounded discipline,
    # and the inductive audit is the proof of the recurrence.  The
    # artifact builds for the concrete execution leg.
    avgf_artifact = out / "avgfilter.elf"
    build = cli(args.tool, "build", str(avgf_source), "x86-64-linux", str(avgf_artifact))
    assert build["test"] in ("passed", "not_run"), f"avgfilter build failed: {build}"

    avgf_evidence = out / "coreir-avgfilter-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--avgfilter-evidence", str(avgf_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --avgfilter-evidence failed: {result.stderr.strip()}"
    )
    avgf_cert = out / "coreir-avgfilter-certificate.cbor"
    avgf_contract = out / "coreir-avgfilter-contract.cbor"
    result = run_certgen(
        gen, "custom", "avgfilter", str(avgf_source),
        str(avgf_evidence), str(avgf_cert), str(avgf_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived avgfilter evidence: {result.stderr.strip()}"
    )
    avfdoc = certdoc.decode_any(avgf_evidence.read_bytes())
    assert len(avfdoc["evidence"]["maps"]) == 1, (
        "the avgfilter evidence must carry exactly one ranged-map fact"
    )
    assert avfdoc["evidence"]["bvs"] == [], (
        "the memory-carried recurrence must carry no accumulator correspondence"
    )
    avflayout = json.loads((out / "avgfilter.elf.layout.json").read_bytes())
    avfstart, avfend = avflayout["entries"]["avgfilter"]
    avgf_body = out / "coreir-avgfilter-body.bin"
    avgf_body.write_bytes(avgf_artifact.read_bytes()[avfstart:avfend])
    audit = cli(args.tool, "audit-cert", avgf_body, avgf_contract, avgf_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived avgfilter certificate did not audit: {audit}"
    )
    print("avgfilter inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- The execution leg: the memory-carried recurrence computes
    # exactly the function the register-carried one does - the mask
    # discipline makes the accumulator byte-bounded either way, so the
    # two implementations of one contract must agree byte for byte on
    # the same adversarial input, the boundary cases included.
    avgf_input = out / "avgfilter-model-input.json"
    avgf_input.write_text(json.dumps({
        "input": "custom", "entry": "avgfilter", "len": avg_len,
        "source": avg_source_bytes, "prior_output": [0x93] * 64,
    }), encoding="utf-8")
    avgf_model = cli(
        args.tool, "model", str(avgf_artifact), str(out / "avgfilter.elf.layout.json"),
        str(avgf_lock), str(avgf_input), timeout=120,
    )["detail"]
    avgf_output = avgf_model["output"]
    assert avgf_output[:avg_len] == avg_want, (
        f"avgfilter output is not the masked-halved recurrence: "
        f"{avgf_output[:8]} vs {avg_want[:8]}"
    )
    assert all(b == 0x93 for b in avgf_output[avg_len:]), (
        "avgfilter disturbed the preserved output tail"
    )
    print("avgfilter bounded execution x86-64-linux: output is the masked-halved recurrence")

    # --- Negative, the halving itself: the shift count becomes two -
    # the quartering recurrence readback.  The nonlinearity of the
    # average lives in that shift: with the memory carrying the
    # accumulator, the wrong count is a wrong recurrence at every
    # position, and no congruence can equate it with the halving fold.
    avgf_text = avgf_source.read_text(encoding="utf-8")
    assert avgf_text.count("shr ecx, 1") == 1, "exactly one halving shift in the avgfilter body"
    assert avgf_text.count("d1e9") == 1, "the halving encoding rides exactly one annotation"
    avfshr_source = out / "coreir-avgfilter-shrmut.amber"
    avfshr_source.write_text(
        avgf_text.replace("shr ecx, 1", "shr ecx, 2", 1).replace("d1e9", "c1e902", 1),
        encoding="utf-8",
    )
    avfshr_cert = out / "coreir-avgfilter-shrmut-certificate.cbor"
    result = run_certgen(
        gen, "custom", "avgfilter", str(avfshr_source),
        str(avgf_evidence), str(avfshr_cert), out / "coreir-avgfilter-shrmut-contract.cbor",
    )
    assert result.returncode != 0, "a quartering readback recurrence was certified as the average filter"
    assert not avfshr_cert.exists(), "certificate emitted for the quartering readback recurrence"
    print("avgfilter negative: the quartering recurrence never certifies")

    # --- Negative, the write frontier itself: the readback coverage
    # the memory-carried shape turns on, the same discipline the
    # subscan pins - understated to the pointwise i, position i is no
    # longer proven written when iteration i reads it, and generation
    # must refuse before any certificate exists.  Here the pin is
    # sharper still: the recurrence is nonlinear, so even a single
    # uncovered readback byte poisons every later position through the
    # halved feedback - the coverage is load-bearing for the whole
    # output, not positionally independent.
    avfdeeper = certdoc.decode_any(avgf_evidence.read_bytes())
    avfdeeper["evidence"]["maps"][0] = (
        avfdeeper["evidence"]["maps"][0][0], ivar,
        avfdeeper["evidence"]["maps"][0][2], avfdeeper["evidence"]["maps"][0][3],
    )
    avfunder_evidence = out / "coreir-avgfilter-understated-evidence.cbor"
    avfunder_evidence.write_bytes(certdoc.encode_evidence_input(avfdeeper))
    avfunder_cert = out / "coreir-avgfilter-understated-certificate.cbor"
    result = run_certgen(
        gen, "custom", "avgfilter", str(avgf_source),
        str(avfunder_evidence), str(avfunder_cert), out / "coreir-avgfilter-understated-contract.cbor",
    )
    assert result.returncode != 0, (
        "evidence understating the avgfilter write frontier was certified - "
        "the readback coverage must be load-bearing"
    )
    assert not avfunder_cert.exists(), "certificate emitted for the understated avgfilter frontier"
    print("avgfilter negative: the understated write frontier never certifies")

    # --- Negative, the mask position: the spec design IS the proof -
    # mask before the halve is what makes the readback byte the
    # accumulator through the canonicalization.  A contract masking
    # after the halve instead - shr32one(acc) masked at the end - is a
    # perfectly writable spec of a subtly different function (the
    # halve observes bits the mask would have discarded), and the
    # machine honoring the true idiom can never certify against it.
    avfmask_source = out / "coreir-avgfilter-maskpos.amber"
    assert avgf_text.count("shr32one(and32(acc, 255))") == 1, "exactly one masked halve in the spec"
    avfmask_text = avgf_text.replace(
        "shr32one(and32(acc, 255))", "and32(shr32one(acc), 255)", 1,
    )
    assert avfmask_text != avgf_text, "the mask-position mutation must apply"
    avfmask_source.write_text(avfmask_text, encoding="utf-8")
    avfmask_cert = out / "coreir-avgfilter-maskpos-certificate.cbor"
    result = run_certgen(
        gen, "custom", "avgfilter", str(avfmask_source),
        str(avgf_evidence), str(avfmask_cert), out / "coreir-avgfilter-maskpos-contract.cbor",
    )
    assert result.returncode != 0, "a contract masking after the halve certified against the true idiom"
    assert not avfmask_cert.exists(), "certificate emitted for the after-halve mask contract"
    print("avgfilter negative: the after-halve mask contract never certifies")

    # --- The hierarchical capstone: the matrix copy - an outer loop
    # counting rows down and an inner loop copying each row's two bytes,
    # the first nested machine code the compiler emits.  The evidence
    # derivation discovers the nesting over the IR block graph, solves
    # the inner invariant with the outer frame seeded, and emits both
    # loops' evidence; certgen validates the whole by full audit, and
    # the independent audit certifies the real machine bytes.
    mat_source = out / "coreir-matcopy.amber"
    result = subprocess.run(
        [str(gen_binary()), "--matcopy", str(mat_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --matcopy failed: {result.stderr.strip()}"
    mat_lock = Path(str(mat_source) + ".contract-set.json")
    assert mat_lock.exists(), "matcopy mode must emit the contract-set draft"

    mat_artifact = out / "matcopy.elf"
    report = cli(args.tool, "build", str(mat_source), "x86-64-linux", str(mat_artifact), timeout=60)
    assert report["proof"] == "unknown", f"matcopy build failed: {report}"

    mat_evidence = out / "coreir-matcopy-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--matcopy-evidence", str(mat_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --matcopy-evidence failed: {result.stderr.strip()}"
    )
    mat_evidence_again = out / "coreir-matcopy-evidence-again.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--matcopy-evidence", str(mat_evidence_again)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, "second matcopy evidence derivation failed"
    assert mat_evidence.read_bytes() == mat_evidence_again.read_bytes(), (
        "nested evidence derivation is not deterministic"
    )

    mat_cert = out / "coreir-matcopy-certificate.cbor"
    mat_contract = out / "coreir-matcopy-contract.cbor"
    result = run_certgen(
        gen, "custom", "matcopy", str(mat_source),
        str(mat_evidence), str(mat_cert), str(mat_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived matcopy evidence: {result.stderr.strip()}"
    )
    mdoc = certdoc.decode_any(mat_evidence.read_bytes())
    assert len(mdoc["evidence"]["memory"]) == 1, (
        "the matcopy evidence must carry the outer copy fact"
    )
    assert len(mdoc["additional_evidence"]) == 1, (
        "the matcopy evidence must carry one primary plus one additional loop evidence"
    )
    assert len(mdoc["additional_evidence"][0]["memory"]) == 1, (
        "the inner evidence must carry the row copy fact"
    )
    mlayout = json.loads(Path(layout_for(out, mat_artifact)).read_bytes())
    mstart, mend = mlayout["entries"]["matcopy"]
    mat_body = out / "coreir-matcopy-body.bin"
    mat_body.write_bytes(mat_artifact.read_bytes()[mstart:mend])
    audit = cli(args.tool, "audit-cert", mat_body, mat_contract, mat_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived matcopy certificate did not audit: {audit}"
    )
    print("hierarchical nested inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- Negative: bytes the certificate is not bound to must never
    # audit - the digest binding covers the artifact byte for byte.
    mmut = bytearray(mat_artifact.read_bytes())
    mmut[mstart + 0x20] ^= 0xff
    mmut_body = out / "coreir-matcopy-mutated-body.bin"
    mmut_body.write_bytes(bytes(mmut)[mstart:mend])
    audit = cli(args.tool, "audit-cert", mmut_body, mat_contract, mat_cert)
    assert audit["proof"] != "verified", (
        f"mutated matcopy machine code audited against the derived certificate: {audit}"
    )

    # --- The three-level capstone: the cube copy, planes of rows of
    # bytes.  The middle memory fact is affine coefficient two, the
    # frame correspondences carry two enclosing countdowns, and the
    # audit's final-pass composition threads every crossing - all of it
    # compiler-derived, none of it hand-written.  The far branches of
    # the nest exercise the backend's iterative widening: the outermost
    # back edge encodes as a near jump, the assembler resolving exactly
    # the same mnemonics the backend widened to.
    cube_source = out / "coreir-cubecopy.amber"
    result = subprocess.run(
        [str(gen_binary()), "--cubecopy", str(cube_source)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, f"coreirgen --cubecopy failed: {result.stderr.strip()}"
    cube_lock = Path(str(cube_source) + ".contract-set.json")
    assert cube_lock.exists(), "cubecopy mode must emit the contract-set draft"

    cube_artifact = out / "cubecopy.elf"
    report = cli(args.tool, "build", str(cube_source), "x86-64-linux", str(cube_artifact), timeout=60)
    assert report["proof"] == "unknown", f"cubecopy build failed: {report}"

    cube_evidence = out / "coreir-cubecopy-evidence.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--cubecopy-evidence", str(cube_evidence)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, (
        f"coreirgen --cubecopy-evidence failed: {result.stderr.strip()}"
    )
    cube_evidence_again = out / "coreir-cubecopy-evidence-again.cbor"
    result = subprocess.run(
        [str(gen_binary()), "--cubecopy-evidence", str(cube_evidence_again)],
        capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 0, "second cubecopy evidence derivation failed"
    assert cube_evidence.read_bytes() == cube_evidence_again.read_bytes(), (
        "three-level evidence derivation is not deterministic"
    )

    cube_cert = out / "coreir-cubecopy-certificate.cbor"
    cube_contract = out / "coreir-cubecopy-contract.cbor"
    result = run_certgen(
        gen, "custom", "cubecopy", str(cube_source),
        str(cube_evidence), str(cube_cert), str(cube_contract),
    )
    assert result.returncode == 0, (
        f"certgen refused the compiler-derived cubecopy evidence: {result.stderr.strip()}"
    )
    cdoc = certdoc.decode_any(cube_evidence.read_bytes())
    assert len(cdoc["additional_evidence"]) == 2, (
        "the cubecopy evidence must carry one primary plus two additional loop evidences"
    )
    clayout = json.loads(Path(layout_for(out, cube_artifact)).read_bytes())
    cstart, cend = clayout["entries"]["cubecopy"]
    cube_body = out / "coreir-cubecopy-body.bin"
    cube_body.write_bytes(cube_artifact.read_bytes()[cstart:cend])
    audit = cli(args.tool, "audit-cert", cube_body, cube_contract, cube_cert)
    assert audit["proof"] == "verified", (
        f"compiler-derived cubecopy certificate did not audit: {audit}"
    )
    print("hierarchical three-level inductive x86-64-linux: verified (compiler-derived evidence)")

    # --- Negative: bytes the certificate is not bound to must never
    # audit - the digest binding covers the artifact byte for byte,
    # three levels deep exactly as two.
    cmut = bytearray(cube_artifact.read_bytes())
    cmut[cstart + 0x20] ^= 0xff
    cmut_body = out / "coreir-cubecopy-mutated-body.bin"
    cmut_body.write_bytes(bytes(cmut)[cstart:cend])
    audit = cli(args.tool, "audit-cert", cmut_body, cube_contract, cube_cert)
    assert audit["proof"] != "verified", (
        f"mutated cubecopy machine code audited against the derived certificate: {audit}"
    )

    print("core-ir proof-of-concept acceptance: all checks passed")


if __name__ == "__main__":
    main()
