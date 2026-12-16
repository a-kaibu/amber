"""Regression harness for the generalized certgen entry point (strategic
item: third-party evidence for arbitrary entries).  A third party writes
the loop invariant, measure and correspondences by hand as a CBOR
evidence document; certgen must validate the evidence with the same
audit the checker runs and emit a certificate byte-identical to the
hardcoded generation path — and must refuse to certify evidence that
does not verify.

Guards against:
  * the custom mode drifting from the hardcoded generation paths
    (certificate/contract byte equality with the committed artifacts),
  * generation-time validation being bypassed (corrupted evidence must
    never yield a certificate),
  * the evidence document schema losing a field the audit path needs.
"""
import copy
import json
import sys
import subprocess
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, cli, execute
from harness_common import parse_args, layout_for
import certdoc

EXAMPLES = ROOT / "examples"


def certgen(tool):
    exe = "amber-certgen.exe" if sys.platform == "win32" else "amber-certgen"
    path = Path(tool).resolve().parent / exe
    assert path.exists(), f"certgen binary missing at {path}"
    return path


def run_certgen(binary, *args, cwd=None):
    result = subprocess.run(
        [str(binary), *args], capture_output=True, text=True,
        encoding="utf-8", errors="replace", timeout=120, cwd=cwd,
    )
    return result


def input_from_committed(cert, contract):
    """Assemble the evidence input a third party would write: evidence
    from the committed certificate, goal shape from the committed
    contract — the roundtrip path through the document format."""
    return {
        "evidence": cert["evidence"],
        "additional_evidence": cert.get("additional_evidence", []),
        "bindings": contract["abi"],
        "regions": contract["regions"],
        "postcondition": contract.get("output_bytes"),
        "output_base": contract["output_base"],
        "memory_postcondition": contract.get("output_prefixes") or None,
    }


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    tool = Path(args.tool).resolve()
    gen = certgen(tool)

    # --- Build the real artifact and extract the byte_sum body. ---
    elf = out / "byte-sum.elf"
    report = cli(tool, "build", str(EXAMPLES / "byte-sum.amber"), "x86-64-linux", str(elf), timeout=60)
    assert report["proof"] == "unknown", f"build failed: {report}"
    layout = json.loads(Path(layout_for(out, elf)).read_bytes())
    start, end = layout["entries"]["byte_sum"]
    body = elf.read_bytes()[start:end]
    body_file = out / "byte-sum-body.bin"
    body_file.write_bytes(body)

    # --- Assemble the input document a third party would write: evidence
    # from the committed certificate, goal shape from the committed
    # contract. ---
    committed_cert_bytes = (EXAMPLES / "byte-sum-certificate.cbor").read_bytes()
    committed_contract_bytes = (EXAMPLES / "byte-sum-audit-contract.cbor").read_bytes()
    committed_cert = certdoc.decode_any(committed_cert_bytes)
    committed_contract = certdoc.decode_any(committed_contract_bytes)
    inp = input_from_committed(committed_cert, committed_contract)
    input_file = out / "byte-sum-input.cbor"
    input_file.write_bytes(certdoc.encode_evidence_input(inp))

    cert_file = out / "custom-certificate.cbor"
    contract_file = out / "custom-contract.cbor"
    result = run_certgen(
        gen, "custom", "byte_sum", "examples/byte-sum.amber",
        str(input_file), str(cert_file), str(contract_file),
    )
    assert result.returncode == 0, f"custom certgen failed: {result.stderr.strip()[:400]}"
    produced_cert = cert_file.read_bytes()
    produced_contract = contract_file.read_bytes()
    assert produced_cert == committed_cert_bytes, (
        "custom-mode certificate differs from the hardcoded generation path"
    )
    assert produced_contract == committed_contract_bytes, (
        "custom-mode contract differs from the hardcoded generation path"
    )

    # --- End to end: the independent checker accepts the custom certificate. ---
    audit = cli(tool, "audit-cert", body_file, contract_file, cert_file)
    assert audit["proof"] == "verified", f"custom certificate did not audit: {audit}"

    # --- Negative: evidence whose measure does not decrease must never
    # be certified — generation-time validation is not optional. ---
    bad = copy.deepcopy(inp)
    bad["evidence"] = copy.deepcopy(inp["evidence"])
    bad["evidence"]["measure"] = ("var", "i", "Nat")
    bad_file = out / "bad-input.cbor"
    bad_file.write_bytes(certdoc.encode_evidence_input(bad))
    bad_cert = out / "bad-certificate.cbor"
    result = run_certgen(
        gen, "custom", "byte_sum", "examples/byte-sum.amber",
        str(bad_file), str(bad_cert), out / "bad-contract.cbor",
    )
    assert result.returncode != 0, "corrupted evidence was certified"
    assert "measure" in result.stderr, f"refusal should name the failed obligation: {result.stderr}"
    assert not bad_cert.exists(), "certificate emitted for invalid evidence"

    # --- Outside the build tree, relative paths must work: a user running
    # the distributed binary from their own project directory resolves the
    # source against their working directory, not the compiler build dir. ---
    foreign = out / "foreign-project"
    foreign.mkdir(exist_ok=True)
    (foreign / "kernel.amber").write_bytes((EXAMPLES / "byte-sum.amber").read_bytes())
    (foreign / "input.cbor").write_bytes(input_file.read_bytes())
    foreign_cert = foreign / "certificate.cbor"
    foreign_contract = foreign / "contract.cbor"
    result = run_certgen(
        gen, "custom", "byte_sum", "kernel.amber",
        "input.cbor", "certificate.cbor", "contract.cbor",
        cwd=foreign,
    )
    assert result.returncode == 0, (
        f"relative-path custom generation outside the build tree failed: {result.stderr.strip()}"
    )
    assert foreign_cert.read_bytes() == committed_cert_bytes, (
        "foreign-project certificate differs from the roundtrip artifact"
    )
    assert foreign_contract.read_bytes() == committed_contract_bytes
    audit = cli(tool, "audit-cert", body_file, foreign_contract, foreign_cert)
    assert audit["proof"] == "verified", f"foreign certificate did not audit: {audit}"

    # --- The one-contract path: evidence-only input derives the audit
    # contract from the source spec.  The produced artifacts must be
    # byte-identical to the hand-written roundtrip — the user writes the
    # loop invariant, the system derives everything the spec declares. ---
    derived_input = out / "byte-sum-evidence-only.cbor"
    derived_input.write_bytes(certdoc.encode_evidence_input(
        {"evidence": committed_cert["evidence"], "additional_evidence": committed_cert.get("additional_evidence", [])}
    ))
    derived_cert = out / "derived-certificate.cbor"
    derived_contract = out / "derived-contract.cbor"
    result = run_certgen(
        gen, "custom", "byte_sum", "examples/byte-sum.amber",
        str(derived_input), str(derived_cert), str(derived_contract),
    )
    assert result.returncode == 0, f"spec-derived certgen failed: {result.stderr.strip()}"
    assert derived_cert.read_bytes() == committed_cert_bytes, (
        "spec-derived certificate differs from the committed artifact"
    )
    assert derived_contract.read_bytes() == committed_contract_bytes, (
        "spec-derived contract differs from the committed artifact — "
        "the spec-to-audit translation must reproduce the hand-written shape"
    )
    audit = cli(tool, "audit-cert", body_file, derived_contract, derived_cert)
    assert audit["proof"] == "verified", f"spec-derived certificate did not audit: {audit}"

    # --- Negative: contract fields are all-or-nothing.  Mixing one
    # hand-written field into an evidence-only input is a precise error,
    # never a silent partial derivation. ---
    mixed = {"evidence": committed_cert["evidence"], "output_base": committed_contract["output_base"]}
    mixed_file = out / "mixed-input.cbor"
    mixed_file.write_bytes(certdoc.encode_evidence_input(mixed))
    result = run_certgen(
        gen, "custom", "byte_sum", "examples/byte-sum.amber",
        str(mixed_file), out / "mixed-cert.cbor", out / "mixed-contract.cbor",
    )
    assert result.returncode != 0, "partially hand-written contract was accepted"
    assert "all-or-nothing" in result.stderr, f"mixed-mode refusal should be precise: {result.stderr}"

    # --- Copy shape: the contiguous output[k] = trunc8(input(k))
    # enumeration in copy-disjoint.amber derives memory-prefix facts, so an
    # evidence-only input reproduces the committed copy contract — the
    # symbolic-length loop shape is never expressible as per-byte equations. ---
    copy_cert_committed = (EXAMPLES / "copy-disjoint-certificate.cbor").read_bytes()
    copy_contract_committed = (EXAMPLES / "copy-disjoint-audit-contract.cbor").read_bytes()
    copy_input = out / "copy-evidence-only.cbor"
    copy_input.write_bytes(certdoc.encode_evidence_input(
        {"evidence": certdoc.decode_any(copy_cert_committed)["evidence"]}
    ))
    copy_cert = out / "copy-derived-certificate.cbor"
    copy_contract = out / "copy-derived-contract.cbor"
    result = run_certgen(
        gen, "custom", "copy_disjoint", "examples/copy-disjoint.amber",
        str(copy_input), str(copy_cert), str(copy_contract),
    )
    assert result.returncode == 0, f"copy spec-derived certgen failed: {result.stderr.strip()}"
    assert copy_cert.read_bytes() == copy_cert_committed, (
        "copy spec-derived certificate differs from the committed artifact"
    )
    assert copy_contract.read_bytes() == copy_contract_committed, (
        "copy spec-derived contract differs from the committed artifact — "
        "the copy enumeration must translate to the same memory-prefix facts"
    )
    copy_elf = out / "copy-disjoint.elf"
    cli(tool, "build", str(EXAMPLES / "copy-disjoint.amber"), "x86-64-linux", str(copy_elf), timeout=60)
    copy_layout = json.loads(Path(layout_for(out, copy_elf)).read_bytes())
    cstart, cend = copy_layout["entries"]["copy_disjoint"]
    copy_body = out / "copy-body.bin"
    copy_body.write_bytes(copy_elf.read_bytes()[cstart:cend])
    audit = cli(tool, "audit-cert", copy_body, copy_contract, copy_cert)
    assert audit["proof"] == "verified", f"copy spec-derived certificate did not audit: {audit}"

    # --- Integer-returning entries: an input-len function whose spec
    # declares `result u32` derives bindings, a read-only input region and
    # the register postcondition — with no memory obligations at all.  The
    # user invariant mentions the countdown/cursor registers of the
    # input-len ABI; everything else comes from the spec. ---
    sum_evidence = certdoc.decode_any((EXAMPLES / "sum32-evidence.cbor").read_bytes())
    sum_input = out / "sum32-input.cbor"
    sum_input.write_bytes(certdoc.encode_evidence_input(sum_evidence))
    sum_cert = out / "sum32-certificate.cbor"
    sum_contract = out / "sum32-contract.cbor"
    result = run_certgen(
        gen, "custom", "sum32", "examples/sum32.amber",
        str(sum_input), str(sum_cert), str(sum_contract),
    )
    assert result.returncode == 0, f"sum32 spec-derived certgen failed: {result.stderr.strip()}"
    contract = certdoc.decode_any(sum_contract.read_bytes())
    assert contract["abi"] == [(6, ("var", "n", "Nat")), (7, ("var", "src", "Nat"))], (
        f"input-len bindings must place length in rsi and input base in rdi: {contract['abi']}"
    )
    assert len(contract["regions"]) == 1, "integer-returning entries have no output region"
    results = contract.get("register_results") or []
    assert len(results) == 1 and results[0][0] == 0, (
        f"the result must be a single rax register postcondition: {results}"
    )
    assert not (contract.get("output_bytes") or []), "no per-byte memory obligations"
    assert not (contract.get("output_prefixes") or []), "no memory-prefix obligations"
    sum_elf = out / "sum32.elf"
    cli(tool, "build", str(EXAMPLES / "sum32.amber"), "x86-64-linux", str(sum_elf), timeout=60)
    sum_layout = json.loads(Path(layout_for(out, sum_elf)).read_bytes())
    sstart, send = sum_layout["entries"]["sum32"]
    sum_body = out / "sum32-body.bin"
    sum_body.write_bytes(sum_elf.read_bytes()[sstart:send])
    audit = cli(tool, "audit-cert", sum_body, sum_contract, sum_cert)
    assert audit["proof"] == "verified", f"sum32 certificate did not audit: {audit}"

    # --- Negative: a wrong result invariant must never be certified.  The
    # measure still decreases and the correspondences still hold at the
    # loop head, but the accumulator fold spans one byte too few — at the
    # exit edge the register postcondition cannot follow. ---
    wrong = copy.deepcopy(sum_evidence)
    wrong["evidence"] = copy.deepcopy(sum_evidence["evidence"])
    fold = wrong["evidence"]["bvs"][0][1]
    assert fold[0] == "fold", "sum32 invariant must be fold-shaped"
    # fold high becomes src + i - 1: one byte short at every iteration,
    # so the exit edge cannot establish the contract's src + n fold.
    short_high = ("natsub", ("natadd", ("var", "src", "Nat"), ("var", "i", "Nat")), ("natlit", 1))
    mutated = (
        "fold", fold[1], fold[2], fold[3], short_high, fold[5], fold[6], fold[7], fold[8],
    )
    wrong["evidence"]["bvs"] = [(wrong["evidence"]["bvs"][0][0], mutated)]
    wrong_file = out / "sum32-wrong-input.cbor"
    wrong_file.write_bytes(certdoc.encode_evidence_input(wrong))
    wrong_cert = out / "sum32-wrong-certificate.cbor"
    result = run_certgen(
        gen, "custom", "sum32", "examples/sum32.amber",
        str(wrong_file), str(wrong_cert), out / "sum32-wrong-contract.cbor",
    )
    assert result.returncode != 0, "evidence for the wrong result was certified"
    assert not wrong_cert.exists(), "certificate emitted for invalid result evidence"

    # --- Compositional entries: two integer-returning callees composed in
    # one caller.  The user supplies per-callee loop evidence plus the
    # (unused but structurally required) caller evidence; certgen validates
    # every callee recursively, derives the effects from the produced
    # contracts, and emits the composition certificate.  The independent
    # audit of the whole text must verify it. ---
    comp_input = out / "sumxor-input.cbor"
    comp_input.write_bytes((EXAMPLES / "sumxor-evidence.cbor").read_bytes())
    comp_cert = out / "sumxor-certificate.cbor"
    comp_contract = out / "sumxor-contract.cbor"
    result = run_certgen(
        gen, "custom", "sumxor", "examples/sumxor.amber",
        str(comp_input), str(comp_cert), str(comp_contract),
    )
    assert result.returncode == 0, f"sumxor compositional certgen failed: {result.stderr.strip()}"
    certificate = certdoc.decode_any(comp_cert.read_bytes())
    composition = certificate.get("composition")
    assert composition is not None, "caller certificate must carry the composition bundle"
    assert len(composition["callees"]) == 2, "both callees nested in the composition"
    sum_elf = out / "sumxor.elf"
    cli(tool, "build", str(EXAMPLES / "sumxor.amber"), "x86-64-linux", str(sum_elf), timeout=60)
    sum_layout = json.loads(Path(layout_for(out, sum_elf)).read_bytes())
    entries = sum_layout["entries"]
    start = min(s for s, _ in entries.values())
    end = max(e for _, e in entries.values())
    text = out / "sumxor-text.bin"
    text.write_bytes(sum_elf.read_bytes()[start:end])
    audit = cli(tool, "audit-cert", text, comp_contract, comp_cert)
    assert audit["proof"] == "verified", f"sumxor composition did not audit: {audit}"

    # --- Negative: callee evidence that does not establish the callee's
    # own contract must refuse the whole composition at generation time. ---
    comp_doc = certdoc.decode_any(comp_input.read_bytes())
    bad = copy.deepcopy(comp_doc)
    for idx, (name, evidence) in enumerate(bad["callees"]):
        if name == "xor32":
            evidence = copy.deepcopy(evidence)
            fold = evidence["bvs"][0][1]
            assert fold[0] == "fold", "xor32 invariant must be fold-shaped"
            mutated = (
                "fold", fold[1], fold[2], fold[3],
                ("natsub", ("natadd", ("var", "src", "Nat"), ("var", "i", "Nat")), ("natlit", 1)),
                fold[5], fold[6], fold[7], fold[8],
            )
            evidence["bvs"] = [(evidence["bvs"][0][0], mutated)]
            bad["callees"][idx] = (name, evidence)
    bad_file = out / "sumxor-bad-input.cbor"
    bad_file.write_bytes(certdoc.encode_evidence_input(bad))
    bad_cert = out / "sumxor-bad-certificate.cbor"
    result = run_certgen(
        gen, "custom", "sumxor", "examples/sumxor.amber",
        str(bad_file), str(bad_cert), out / "sumxor-bad-contract.cbor",
    )
    assert result.returncode != 0, "invalid callee evidence was certified"
    assert "xor32" in result.stderr, f"refusal should name the failing callee: {result.stderr}"
    assert not bad_cert.exists(), "certificate emitted for invalid compositional evidence"

    # --- Memory-chain composition: copy input -> scratch, then sum the
    # scratch.  The result fold relocates through the copy prefix, so the
    # caller contract speaks of the original input only.  The scratch
    # arena is a read-write region of the caller contract - strict
    # provenance with arena-decidable disjointness. ---
    chain_input = out / "copysum-input.cbor"
    chain_input.write_bytes((EXAMPLES / "copysum-evidence.cbor").read_bytes())
    chain_cert = out / "copysum-certificate.cbor"
    chain_contract = out / "copysum-contract.cbor"
    result = run_certgen(
        gen, "custom", "copysum", "examples/copysum.amber",
        str(chain_input), str(chain_cert), str(chain_contract),
    )
    assert result.returncode == 0, f"copysum chain certgen failed: {result.stderr.strip()}"
    certificate = certdoc.decode_any(chain_cert.read_bytes())
    composition = certificate.get("composition")
    assert composition is not None, "chain certificate must carry the composition bundle"
    assert len(composition["callees"]) == 2, "copy and sum callees nested in the composition"
    chain_elf = out / "copysum.elf"
    cli(tool, "build", str(EXAMPLES / "copysum.amber"), "x86-64-linux", str(chain_elf), timeout=60)
    chain_layout = json.loads(Path(layout_for(out, chain_elf)).read_bytes())
    entries = chain_layout["entries"]
    start = min(s for s, _ in entries.values())
    end = max(e for _, e in entries.values())
    text = out / "copysum-text.bin"
    text.write_bytes(chain_elf.read_bytes()[start:end])
    audit = cli(tool, "audit-cert", text, chain_contract, chain_cert)
    assert audit["proof"] == "verified", f"copysum chain did not audit: {audit}"

    # --- Bounded execution: the machine runs the chain concretely.  The
    # caller forms the scratch base by input-bank pointer arithmetic past
    # len, the copy callee writes the arena and walks cursors inside it,
    # and the sum callee reads the copied bytes back - all inside inlined
    # callee frames whose own specifications declare no scratch, so the
    # classification must answer from the root entry's memory layout.  The
    # result is the byte sum of the input, copied through the arena. ---
    def normalize_form(text):
        if text.startswith("shr eax, ") and text != "shr eax, 1":
            return "shr eax, imm8"
        if text.startswith("mov byte [rdi+") and text.endswith("], al"):
            return "mov byte [rdi+imm8], al"
        return text

    source_text = (EXAMPLES / "copysum.amber").read_text(encoding="utf-8")
    specs, forms = {}, {}
    lines = iter(source_text.splitlines())
    for line in lines:
        trimmed = line.strip()
        if trimmed.startswith("contract "):
            name = trimmed.split()[1]
            entry = name.split(".")[0]
            body = []
            for inner in lines:
                if inner.strip() == "}":
                    break
                body.append(inner.strip())
            specs[entry] = "\n".join(body)
        elif trimmed.startswith("implementation x86-64-linux "):
            entry = trimmed.split()[2]
            entry_forms = []
            for inner in lines:
                text_line = inner.strip()
                if text_line == "}":
                    break
                if not text_line or text_line.endswith(":"):
                    continue
                normalized = normalize_form(text_line.split(" @ ")[0])
                if normalized not in entry_forms:
                    entry_forms.append(normalized)
            forms[entry] = entry_forms
    contracts = {
        "copysum_copy": "copysum_copy.bytes.v1",
        "copysum_sum": "copysum_sum.words.v1",
        "copysum": "copysum.chain.v1",
    }
    lock_doc = {
        "schema": "amber-machine-contract-set-v1",
        "package": "amber-copysum",
        "targets": {
            "x86-64-linux": {
                "machine": "amd64-custom-v1",
                "abi": "sysv-amd64-linux-entry-v1",
                "loader": "elf64-fixed-rx-v1",
            }
        },
        "stage": "amber-copysum",
        "custom_entries": {
            entry: {
                "contract": contracts[entry],
                "spec": specs[entry],
                "native_forms": forms[entry],
            }
            for entry in contracts
        },
    }
    chain_lock = out / "copysum-contract-set.json"
    chain_lock.write_bytes((json.dumps(lock_doc, indent=2) + "\n").encode())
    chain_len = 23
    chain_bytes = [(i * 5 + 7) & 0xFF for i in range(chain_len)]
    chain_model_input = out / "copysum-model-input.json"
    chain_model_input.write_text(json.dumps({
        "input": "custom", "entry": "copysum", "len": chain_len,
        "source": chain_bytes + [0] * (64 - chain_len),
        "prior_output": [0x93] * 64,
    }), encoding="utf-8")
    chain_model = cli(
        tool, "model", str(chain_elf), str(out / "copysum.elf.layout.json"),
        str(chain_lock), str(chain_model_input), timeout=60,
    )["detail"]
    expected_sum = sum(chain_bytes) & 0xFFFFFFFF
    assert chain_model.get("result") == expected_sum, (
        f"copysum chain execution must sum the input through the scratch arena: "
        f"got {chain_model.get('result')}, want {expected_sum}"
    )
    print("copysum chain bounded execution x86-64-linux: result is the scratch-mediated byte sum")

    # --- Negative: a copy invariant claiming one byte more than the loop
    # establishes must refuse the whole chain at generation time. ---
    chain_doc = certdoc.decode_any(chain_input.read_bytes())
    bad = copy.deepcopy(chain_doc)
    for idx, (name, evidence) in enumerate(bad["callees"]):
        if name == "copysum_copy":
            evidence = copy.deepcopy(evidence)
            dst, src, _len = evidence["memory"][0]
            evidence["memory"] = [(dst, src, ("natadd", ("var", "i", "Nat"), ("natlit", 1)))]
            bad["callees"][idx] = (name, evidence)
    bad_file = out / "copysum-bad-input.cbor"
    bad_file.write_bytes(certdoc.encode_evidence_input(bad))
    bad_cert = out / "copysum-bad-certificate.cbor"
    result = run_certgen(
        gen, "custom", "copysum", "examples/copysum.amber",
        str(bad_file), str(bad_cert), out / "copysum-bad-contract.cbor",
    )
    assert result.returncode != 0, "invalid chain callee evidence was certified"
    assert "copysum_copy" in result.stderr, f"refusal should name the failing callee: {result.stderr}"
    assert not bad_cert.exists(), "certificate emitted for invalid chain evidence"

    # --- Loop-with-call composition: a byte-at-a-time copy loop calling
    # the verified copy helper once per iteration.  The loop invariant is
    # the copied prefix of i bytes; preservation composes the invariant
    # prefix with the callee's fresh one-byte copy exactly adjacently.
    # This is the stage-3 loop shape at the user level. ---
    loop_input = out / "copyloop-input.cbor"
    loop_input.write_bytes((EXAMPLES / "copyloop-evidence.cbor").read_bytes())
    loop_cert = out / "copyloop-certificate.cbor"
    loop_contract = out / "copyloop-contract.cbor"
    result = run_certgen(
        gen, "custom", "copyloop", "examples/copyloop.amber",
        str(loop_input), str(loop_cert), str(loop_contract),
    )
    assert result.returncode == 0, f"copyloop loop-call certgen failed: {result.stderr.strip()}"
    certificate = certdoc.decode_any(loop_cert.read_bytes())
    composition = certificate.get("composition")
    assert composition is not None, "loop certificate must carry the composition bundle"
    assert len(composition["callees"]) == 1, "copy callee nested in the composition"
    loop_elf = out / "copyloop.elf"
    cli(tool, "build", str(EXAMPLES / "copyloop.amber"), "x86-64-linux", str(loop_elf), timeout=60)
    loop_layout = json.loads(Path(layout_for(out, loop_elf)).read_bytes())
    entries = loop_layout["entries"]
    start = min(s for s, _ in entries.values())
    end = max(e for _, e in entries.values())
    text = out / "copyloop-text.bin"
    text.write_bytes(loop_elf.read_bytes()[start:end])
    audit = cli(tool, "audit-cert", text, loop_contract, loop_cert)
    assert audit["proof"] == "verified", f"copyloop loop-call did not audit: {audit}"

    # --- Negative: an invariant claiming one byte more copied than the
    # loop establishes is false at initialization and must refuse the
    # whole composition at generation time. ---
    loop_doc = certdoc.decode_any(loop_input.read_bytes())
    bad = copy.deepcopy(loop_doc)
    bad["evidence"] = copy.deepcopy(loop_doc["evidence"])
    dst, src, _len = bad["evidence"]["memory"][0]
    bad["evidence"]["memory"] = [(dst, src, ("natadd", ("var", "i", "Nat"), ("natlit", 1)))]
    bad_file = out / "copyloop-bad-input.cbor"
    bad_file.write_bytes(certdoc.encode_evidence_input(bad))
    bad_cert = out / "copyloop-bad-certificate.cbor"
    result = run_certgen(
        gen, "custom", "copyloop", "examples/copyloop.amber",
        str(bad_file), str(bad_cert), out / "copyloop-bad-contract.cbor",
    )
    assert result.returncode != 0, "invalid loop invariant was certified"
    assert not bad_cert.exists(), "certificate emitted for invalid loop evidence"

    print("certgen custom acceptance: all checks passed")


if __name__ == "__main__":
    main()
