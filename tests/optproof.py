"""Acceptance harness for finite machine-code minimality evidence.

The positive path is deliberately small but end-to-end: generate deterministic
CBOR, decode it again, audit the correctness LRAT proof and every concrete
lower-cost refutation.  Negative cases mutate the logical document through the
generic deterministic-CBOR codec rather than bit-flipping, so failures test
semantic evidence validation rather than only CBOR canonicality.
"""
import sys
import subprocess
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from harness_common import parse_args
import cborlite


def optproof_binary(tool):
    exe = "optproof.exe" if sys.platform == "win32" else "optproof"
    path = Path(tool).resolve().parent / exe
    assert path.exists(), f"optproof binary missing at {path}"
    return path


def run(binary, *args, timeout=120):
    return subprocess.run(
        [str(binary), *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
    )


def map_set(mapping, key, value):
    return cborlite.cormap([
        (k, value if k == key else existing)
        for k, existing in mapping.pairs
    ])


def map_without(mapping, key):
    return cborlite.cormap([(k, v) for k, v in mapping.pairs if k != key])


def write_doc(path, doc):
    path.write_bytes(cborlite.dumps(doc))


def expect_reject(binary, out, name, doc, needle):
    path = out / f"{name}.cbor"
    write_doc(path, doc)
    result = run(binary, "audit", str(path))
    assert result.returncode != 0, f"{name}: corrupted evidence audited successfully"
    text = (result.stderr or "") + (result.stdout or "")
    assert needle in text, f"{name}: rejected for the wrong reason; expected {needle!r}, got {text!r}"
    detail = text.strip().splitlines()
    print(f"  reject {name}: {(detail[0] if detail else '<no detail>')[:180]}")


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    binary = optproof_binary(args.tool)

    add_a = out / "add64-a.cbor"
    add_b = out / "add64-b.cbor"
    for path in (add_a, add_b):
        result = run(binary, "generate", str(path), "add64")
        assert result.returncode == 0, f"add64 generation failed: {result.stderr}"
    assert add_a.read_bytes() == add_b.read_bytes(), "generation is not byte-deterministic"
    original_bytes = add_a.read_bytes()

    result = run(binary, "audit", str(add_a))
    assert result.returncode == 0, f"add64 audit failed: {result.stderr}"
    assert "lower_cost_programs=118" in result.stdout, result.stdout
    print("  ok add64 positive audit")

    doc = cborlite.loads(original_bytes)
    assert cborlite.dumps(doc) == original_bytes, "generic CBOR roundtrip changed canonical bytes"
    roundtrip = out / "add64-roundtrip.cbor"
    write_doc(roundtrip, doc)
    result = run(binary, "audit", str(roundtrip))
    assert result.returncode == 0, f"roundtripped document rejected: {result.stderr}"
    print("  ok canonical decode/re-encode roundtrip")

    # A missing member of the exhaustive lower-cost set makes minimality
    # unproved; audit must not treat the producer's list as complete.
    refs = list(doc.get(12))
    missing = map_set(doc, 12, refs[1:])
    expect_reject(binary, out, "missing-refutation", missing, "refutation set incomplete")

    # Canonically first is the empty program.  The all-zero state makes its
    # output (initial rax) equal x+y=0, so it is not a counterexample.
    refs = list(doc.get(12))
    first = refs[0]
    assert first.get(1) == [], "canonical first lower-cost program changed"
    zeroed = [[reg, 0] for reg, _value in first.get(2)]
    refs[0] = map_set(first, 2, zeroed)
    false_refutation = map_set(doc, 12, refs)
    expect_reject(binary, out, "false-refutation", false_refutation, "does not distinguish")

    # The artifact bytes are not self-authenticating: they must be the exact
    # encoding of the audited candidate program.
    candidate_bytes = bytearray(doc.get(8))
    candidate_bytes[0] ^= 1
    wrong_bytes = map_set(doc, 8, bytes(candidate_bytes))
    expect_reject(binary, out, "candidate-byte-binding", wrong_bytes, "candidate bytes")

    # Changing the second instruction to sub while keeping the byte string
    # exactly consistent with the new program is a schema-valid semantic
    # mutation.  It must fail at correctness-proof rebinding, not at the
    # byte-consistency check.
    candidate_program = [list(instruction) for instruction in doc.get(7)]
    candidate_program[1][0] = 2  # add -> sub
    consistent_bytes = bytearray(doc.get(8))
    consistent_bytes[4] = 0x29
    changed_candidate = map_set(doc, 7, candidate_program)
    changed_candidate = map_set(changed_candidate, 8, bytes(consistent_bytes))
    expect_reject(binary, out, "candidate-semantics", changed_candidate, "certificate")

    # The archived certificate must refute the formula recomputed from the
    # document, not merely be some well-formed unsat proof.  A changed variable
    # count still parses but no longer matches the recomputed CNF.
    cert_text = doc.get(11)
    lines = cert_text.splitlines()
    header = lines[0].split()
    header[2] = str(int(header[2]) + 1)
    lines[0] = " ".join(header)
    wrong_proof = map_set(doc, 11, "\n".join(lines) + "\n")
    expect_reject(binary, out, "correctness-proof-binding", wrong_proof, "certificate variable count")

    # The embedded certificate is itself canonical evidence text, not an
    # arbitrary whitespace-equivalent serialization accepted by the parser.
    noncanonical_cert_lines = cert_text.splitlines()
    noncanonical_cert_lines[1] += " "
    noncanonical_cert = map_set(doc, 11, "\n".join(noncanonical_cert_lines) + "\n")
    expect_reject(
        binary,
        out,
        "correctness-proof-canonicality",
        noncanonical_cert,
        "canonical serialized form",
    )

    # Schema closure and model/cost versioning are part of the claim being
    # audited, not decorative metadata.
    missing_spec = map_without(doc, 6)
    expect_reject(binary, out, "schema-missing-spec", missing_spec, "expected 12")
    wrong_cost_model = map_set(doc, 10, 99)
    expect_reject(binary, out, "cost-model-version", wrong_cost_model, "unsupported optimality cost model")

    # Minimality is indexed by the exact specification term and operation
    # alphabet.  Rebinding either one must invalidate the evidence even when
    # the candidate bytes are unchanged.
    wrong_spec_root = map_set(doc, 6, doc.get(6) + 1)
    expect_reject(binary, out, "specification-binding", wrong_spec_root, "references missing term node")

    # A schema-valid semantic change is stronger than a dangling root: the
    # zero literal in x-(0-y) becomes one, so the specification now denotes
    # x+y-1 while every table node remains reachable, hash-consed, and
    # well-sorted.  The old correctness certificate must not transfer.
    semantic_terms = [list(node) for node in doc.get(4)]
    zero_literal = next(node for node in semantic_terms if node[0] == 1 and node[2] == 0)
    zero_literal[2] = 1
    semantic_spec = map_set(doc, 4, semantic_terms)
    expect_reject(binary, out, "specification-semantics", semantic_spec, "certificate")

    search = doc.get(9)
    fewer_ops = map_set(search, 1, [op for op in search.get(1) if op != 0])
    wrong_alphabet = map_set(doc, 9, fewer_ops)
    expect_reject(binary, out, "instruction-alphabet", wrong_alphabet, "outside the declared alphabet")

    # Removing sub does not invalidate the candidate itself (it uses only
    # mov/add), but the old refutation programs then fall outside the newly
    # declared implementation space.  A narrower theorem cannot silently
    # reuse evidence generated for the wider one.
    without_sub = map_set(search, 1, [op for op in search.get(1) if op != 2])
    shrunk_space = map_set(doc, 9, without_sub)
    expect_reject(binary, out, "search-space-semantics", shrunk_space, "outside the declared alphabet")

    # The declared immediate set is part of the implementation space in
    # exactly the same sense as the operation alphabet: shrinking it makes
    # every refutation program using the dropped value fall outside the
    # declared space, so the narrower theorem cannot reuse the evidence.
    immediates = search.get(2)
    assert 1 in immediates, "built-in immediate set changed"
    shrunk_immediates = map_set(search, 2, [value for value in immediates if value != 1])
    fewer_immediates = map_set(doc, 9, shrunk_immediates)
    expect_reject(binary, out, "immediate-set-semantics", fewer_immediates, "outside the declared immediates")

    # A schema-valid immediate operand outside the declared set is semantic
    # corruption, not a parse error: validation must reject it against the
    # declared implementation space.
    refs = list(doc.get(12))
    imm_site = None
    for ref_index, refutation in enumerate(refs):
        for instruction_index, instruction in enumerate(refutation.get(1)):
            if instruction[0] in (3, 4, 5):
                imm_site = (ref_index, instruction_index)
                break
        if imm_site is not None:
            break
    assert imm_site is not None, "expected an immediate-form instruction in the refutation set"
    ref_index, instruction_index = imm_site
    mutated_refs = []
    for index, refutation in enumerate(refs):
        if index != ref_index:
            mutated_refs.append(refutation)
            continue
        program = [list(instruction) for instruction in refutation.get(1)]
        program[instruction_index][2] = 7  # not in the declared immediate set
        mutated_refs.append(map_set(refutation, 1, program))
    undeclared_immediate = map_set(doc, 12, mutated_refs)
    expect_reject(binary, out, "immediate-outside-declared-set", undeclared_immediate, "outside the declared immediates")

    # A unary instruction has no third operand: the canonical wire triple
    # carries zero there, and a nonzero value is a rejected second encoding
    # of the same instruction rather than a variant.
    refs = list(doc.get(12))
    unary_site = None
    for ref_index, refutation in enumerate(refs):
        for instruction_index, instruction in enumerate(refutation.get(1)):
            if instruction[0] in (9, 10, 11, 12):
                unary_site = (ref_index, instruction_index)
                break
        if unary_site is not None:
            break
    assert unary_site is not None, "expected a unary instruction in the refutation set"
    ref_index, instruction_index = unary_site
    mutated_refs = []
    for index, refutation in enumerate(refs):
        if index != ref_index:
            mutated_refs.append(refutation)
            continue
        program = [list(instruction) for instruction in refutation.get(1)]
        program[instruction_index][2] = 1  # noncanonical nonzero unary operand field
        mutated_refs.append(map_set(refutation, 1, program))
    noncanonical_unary = map_set(doc, 12, mutated_refs)
    expect_reject(binary, out, "unary-operand-canonicality", noncanonical_unary, "nonzero operand field")

    # A shift count at or above the width is outside the canonical
    # below-64 discipline: hardware masks counts modulo 64, so large counts
    # are either redundant instructions or second abstract forms of one
    # encoding.  Rewrite one shl instruction's count to 128 — a value that
    # is legitimately in the declared immediate set for ALU forms, so only
    # the count discipline itself can be the rejection reason.
    refs = list(doc.get(12))
    shift_site = None
    for ref_index, refutation in enumerate(refs):
        for instruction_index, instruction in enumerate(refutation.get(1)):
            if instruction[0] == 16:
                shift_site = (ref_index, instruction_index)
                break
        if shift_site is not None:
            break
    assert shift_site is not None, "expected a shift instruction in the refutation set"
    ref_index, instruction_index = shift_site
    mutated_refs = []
    for index, refutation in enumerate(refs):
        if index != ref_index:
            mutated_refs.append(refutation)
            continue
        program = [list(instruction) for instruction in refutation.get(1)]
        program[instruction_index][2] = 128  # declared as an ALU immediate, invalid as a count
        mutated_refs.append(map_set(refutation, 1, program))
    bad_count = map_set(doc, 12, mutated_refs)
    expect_reject(binary, out, "shift-count-canonicality", bad_count, "below-64")

    machine = doc.get(5)
    inputs = [list(pair) for pair in machine.get(3)]
    inputs[1][0] = 0  # x is no longer bound to rdi and ordering is invalid
    wrong_machine_inputs = map_set(doc, 5, map_set(machine, 3, inputs))
    expect_reject(binary, out, "input-register-binding", wrong_machine_inputs, "input bindings are not sorted")

    # A schema-valid rebinding is semantic corruption too: x=rax changes the
    # meaning of the specification even though x+y is commutative in its two
    # symbolic operands.  The certificate must be recomputed for that exact
    # physical register contract, not accepted as a proof of some other one.
    rebound_inputs = [[0, 1], [6, 0]]  # x= rax, y=rsi, still sorted
    rebound_machine_inputs = map_set(doc, 5, map_set(machine, 3, rebound_inputs))
    expect_reject(
        binary,
        out,
        "semantic-input-register-rebinding",
        rebound_machine_inputs,
        "recomputed",
    )

    # A duplicate is not canonical evidence for two distinct members of the
    # implementation space.
    refs = list(doc.get(12))
    duplicated = map_set(doc, 12, refs + [refs[-1]])
    expect_reject(binary, out, "duplicate-refutation", duplicated, "strictly canonical program order")

    # The three-instruction variant exercises exhaustive evidence over all
    # zero/one/two-instruction programs in the same finite space.
    double = out / "doubleadd64.cbor"
    result = run(binary, "generate", str(double), "doubleadd64")
    assert result.returncode == 0, f"doubleadd64 generation failed: {result.stderr}"
    result = run(binary, "audit", str(double))
    assert result.returncode == 0, f"doubleadd64 audit failed: {result.stderr}"
    assert "lower_cost_programs=13834" in result.stdout, result.stdout
    print("  ok doubleadd64 positive audit (13834 refutations)")

    # The increment kernel is the model-4 cost-optimality demonstration:
    # the candidate uses the unary inc encoding (one byte shorter than the
    # imm8 add form), and its minimality proof covers every strictly
    # cheaper register/immediate/unary program.
    inc = out / "inc64.cbor"
    result = run(binary, "generate", str(inc), "inc64")
    assert result.returncode == 0, f"inc64 generation failed: {result.stderr}"
    result = run(binary, "audit", str(inc))
    assert result.returncode == 0, f"inc64 audit failed: {result.stderr}"
    assert "candidate_cost=7" in result.stdout, result.stdout
    assert "lower_cost_programs=118" in result.stdout, result.stdout
    print("  ok inc64 positive audit (118 refutations)")

    # The xor kernel is the positive end-to-end exercise of the bitwise
    # register-direct forms added in model 3: the candidate is xor itself,
    # and the specification (x + y) - ((x & y) + (x & y)) forces the
    # correctness certificate through the carry structure rather than a
    # structural identity.
    xor_doc = out / "xor64.cbor"
    result = run(binary, "generate", str(xor_doc), "xor64")
    assert result.returncode == 0, f"xor64 generation failed: {result.stderr}"
    result = run(binary, "audit", str(xor_doc))
    assert result.returncode == 0, f"xor64 audit failed: {result.stderr}"
    assert "lower_cost_programs=118" in result.stdout, result.stdout
    print("  ok xor64 positive audit (118 refutations)")

    # The not kernel exercises the bitwise-complement unary form with the
    # arithmetic specification (2^64 - 1) - x.
    not_doc = out / "not64.cbor"
    result = run(binary, "generate", str(not_doc), "not64")
    assert result.returncode == 0, f"not64 generation failed: {result.stderr}"
    result = run(binary, "audit", str(not_doc))
    assert result.returncode == 0, f"not64 audit failed: {result.stderr}"
    assert "lower_cost_programs=118" in result.stdout, result.stdout
    print("  ok not64 positive audit (118 refutations)")

    # The inc2 kernel is the positive end-to-end exercise of the immediate
    # forms: mov+add-imm is the genuine byte-cost optimum of
    # x+2 (mov+inc+inc costs 10), and its cheaper set contains every
    # register-direct/unary two-instruction program - none of which can
    # produce the constant 2 at all.
    inc2 = out / "inc264.cbor"
    result = run(binary, "generate", str(inc2), "inc264")
    assert result.returncode == 0, f"inc264 generation failed: {result.stderr}"
    result = run(binary, "audit", str(inc2))
    assert result.returncode == 0, f"inc264 audit failed: {result.stderr}"
    assert "candidate_cost=8" in result.stdout, result.stdout
    assert "lower_cost_programs=4474" in result.stdout, result.stdout
    print("  ok inc264 positive audit (4474 refutations)")

    # The orimm kernel is the positive end-to-end exercise of the bitwise
    # immediate forms added in model 5: x|1 written arithmetically as
    # x + 1 - (x & 1), so the correctness certificate reasons through the
    # carry structure of the bit-setting idiom rather than echoing the
    # candidate's primitive or-semantics.
    orimm = out / "orimm64.cbor"
    result = run(binary, "generate", str(orimm), "orimm64")
    assert result.returncode == 0, f"orimm64 generation failed: {result.stderr}"
    result = run(binary, "audit", str(orimm))
    assert result.returncode == 0, f"orimm64 audit failed: {result.stderr}"
    assert "candidate_cost=8" in result.stdout, result.stdout
    assert "lower_cost_programs=4474" in result.stdout, result.stdout
    print("  ok orimm64 positive audit (4474 refutations)")

    # The shl2 kernel is the positive end-to-end exercise of the
    # constant-count shift form added in model 6: x<<2 specified as the
    # pure addition chain (x + x) + (x + x), so the certificate reasons
    # through the bit-level correspondence of shifting and repeated
    # addition.  Its minimality is the strength-reduction texture: the
    # count byte makes mov+shl cost 8 against mov+add+add's 10, while for
    # x*2 the same byte makes the add form win instead.
    shl2 = out / "shl264.cbor"
    result = run(binary, "generate", str(shl2), "shl264")
    assert result.returncode == 0, f"shl264 generation failed: {result.stderr}"
    result = run(binary, "audit", str(shl2))
    assert result.returncode == 0, f"shl264 audit failed: {result.stderr}"
    assert "candidate_cost=8" in result.stdout, result.stdout
    assert "lower_cost_programs=4474" in result.stdout, result.stdout
    print("  ok shl264 positive audit (4474 refutations)")

    print("optproof acceptance: ok")


if __name__ == "__main__":
    main()
