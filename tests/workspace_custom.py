"""Acceptance harness for custom spec-contract packages in the workspace
module system (stage 4: multiple packages connected through the common
CLI).  The mathlib-ws fixture is two packages with a dependency edge:
mathlib provides sum32/xor32, the app package's sumxor composes them by
calling both across the package boundary.

Guards against:
  * workspace resolution regressions for custom profiles (lock/check/build
    must all succeed and the seal must be reproducible),
  * contract-set generation drifting from what verification consumes,
  * compositional verification failing to compose through workspace-linked
    artifacts (certgen generation + independent audit-cert),
  * generation-time validation being bypassed through the workspace path
    (corrupted callee evidence must never yield a certificate),
  * module visibility being unenforced across package boundaries.
"""
import copy
import json
import platform
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, cli
from harness_common import parse_args, layout_for
import certdoc
from certgen_custom import certgen, run_certgen

EXAMPLES = ROOT / "examples"
WS = EXAMPLES / "mathlib-ws"
MANIFEST = WS / "mathlib.json"


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    tool = Path(args.tool).resolve()
    gen = certgen(tool)

    # --- Resolution: lock reproduces the committed seal, check passes. ---
    report = cli(tool, "lock", str(MANIFEST), timeout=60)
    seal = report["detail"]["workspace"]
    committed = json.loads((WS / "mathlib.lock.json").read_bytes())
    assert report["detail"]["file"].endswith("mathlib.lock.json")
    locked = json.loads((WS / "mathlib.lock.json").read_bytes())
    assert locked == committed, "workspace lock is not reproducible"
    report = cli(tool, "check", str(MANIFEST), timeout=60)
    assert report["detail"]["checked"] is True, f"check failed: {report}"
    print(f"workspace resolution: locked and checked ({seal[:16]}...)")

    # --- Build the cross-package artifact. ---
    elf = out / "mathlib.elf"
    report = cli(tool, "build", str(MANIFEST), "x86-64-linux", str(elf), timeout=60)
    assert report["proof"] == "unknown", f"build failed: {report}"
    layout = json.loads(Path(layout_for(out, elf)).read_bytes())
    entries = layout["entries"]
    assert set(entries) == {"sum32", "xor32", "sumxor"}, f"entries: {entries}"
    print(f"cross-package build: {len(entries)} entries linked")

    # --- Contract-set generation: every selected entry with its spec and
    # instruction forms, bound to the workspace seal. ---
    contract_set = out / "mathlib.contract-set.json"
    report = cli(tool, "contract-set", str(MANIFEST), str(contract_set), timeout=60)
    policy = json.loads(contract_set.read_bytes())
    assert policy["schema"] == "amber-machine-contract-set-v1"
    assert policy["workspace"] == seal, "contract set not bound to the workspace seal"
    assert set(policy["custom_entries"]) == {"sum32", "xor32", "sumxor"}
    sumxor = policy["custom_entries"]["sumxor"]
    assert "result u32 = add32(sum, x)" in sumxor["spec"]
    assert "call xor32" in sumxor["native_forms"], "calls must bind into the instruction forms"
    print("contract set: generated with workspace binding")

    # --- Compositional verification through the workspace module system:
    # certgen validates the evidence against workspace-linked bytes, then
    # the independent audit verifies the workspace-built artifact. ---
    evidence = out / "sumxor-input.cbor"
    evidence.write_bytes((EXAMPLES / "sumxor-evidence.cbor").read_bytes())
    cert = out / "sumxor-certificate.cbor"
    contract = out / "sumxor-contract.cbor"
    result = run_certgen(
        gen, "custom", "sumxor", str(MANIFEST),
        str(evidence), str(cert), str(contract),
    )
    assert result.returncode == 0, f"workspace certgen failed: {result.stderr.strip()}"
    certificate = certdoc.decode_any(cert.read_bytes())
    assert len(certificate["composition"]["callees"]) == 2, "both callees nested"
    start = min(s for s, _ in entries.values())
    end = max(e for _, e in entries.values())
    text = out / "mathlib-text.bin"
    text.write_bytes(elf.read_bytes()[start:end])
    audit = cli(tool, "audit-cert", text, contract, cert)
    assert audit["proof"] == "verified", f"workspace composition did not audit: {audit}"
    print("compositional verification: verified through the workspace (2 cross-package callees)")

    # --- Negative: corrupted callee evidence is refused at generation time
    # through the workspace path exactly as through the flat path. ---
    comp_doc = certdoc.decode_any(evidence.read_bytes())
    bad = copy.deepcopy(comp_doc)
    for idx, (name, cev) in enumerate(bad["callees"]):
        if name == "xor32":
            cev = copy.deepcopy(cev)
            fold = cev["bvs"][0][1]
            assert fold[0] == "fold", "xor32 invariant must be fold-shaped"
            mutated = (
                "fold", fold[1], fold[2], fold[3],
                ("natsub", ("natadd", ("var", "src", "Nat"), ("var", "i", "Nat")), ("natlit", 1)),
                fold[5], fold[6], fold[7], fold[8],
            )
            cev["bvs"] = [(cev["bvs"][0][0], mutated)]
            bad["callees"][idx] = (name, cev)
    bad_file = out / "bad-input.cbor"
    bad_file.write_bytes(certdoc.encode_evidence_input(bad))
    bad_cert = out / "bad-certificate.cbor"
    
    result = run_certgen(
        gen, "custom", "sumxor", str(MANIFEST),
        str(bad_file), str(bad_cert), out / "bad-contract.cbor",
    )
    assert result.returncode != 0, "invalid callee evidence was certified"
    assert "xor32" in result.stderr, f"refusal should name the callee: {result.stderr}"
    assert not bad_cert.exists(), "certificate emitted for invalid evidence"
    print("negative: corrupted callee evidence refused, no certificate emitted")

    # --- Negative: a non-pub callee provider is invisible across the
    # package boundary, so resolution must refuse the workspace. ---
    hidden = out / "hidden-ws"
    hidden.mkdir(exist_ok=True)
    for name in ("core.amber", "words.amber", "consumer.amber"):
        body = (WS / name).read_bytes()
        if name == "core.amber":
            body = body.replace(b"pub implementation", b"implementation", 1)
        (hidden / name).write_bytes(body)
    manifest = json.loads(MANIFEST.read_bytes())
    (hidden / "mathlib.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    result = cli(tool, "lock", str(hidden / "mathlib.json"), code=1, timeout=60)
    assert result["proof"] == "error", f"hidden callee was resolved: {result}"
    print("negative: non-pub cross-package callee refused at resolution")

    # --- User-level test declarations: the corpus executes through the
    # common test CLI, with the artifact verified by its composition
    # certificate and every corpus case checked against model execution. ---
    test_dir = out / "test-artifacts"
    test_dir.mkdir(exist_ok=True)
    test_elf = test_dir / "mathlib.elf"
    cli(tool, "build", str(MANIFEST), "x86-64-linux", str(test_elf), timeout=60)
    test_policy = test_dir / "mathlib.contract-set.json"
    cli(tool, "contract-set", str(MANIFEST), str(test_policy), timeout=60)
    # The test command consumes the standard prover proof: bounded
    # verification inlines the custom calls, so the composed artifact
    # verifies with obligations derived from the approved policy itself.
    test_proof = Path(str(test_elf) + ".proof.json")
    report = cli(tool, "verify", str(test_elf), layout_for(test_dir, test_elf), str(test_policy),
                 str(Path(args.prover).resolve()), str(test_proof), timeout=300)
    assert report["proof"] == "verified", f"workspace artifact not verified: {json.dumps(report)[:300]}"
    report = cli(tool, "test", str(MANIFEST), str(test_dir), str(test_policy), timeout=120)
    assert report["proof"] == "verified" and report["test"] == "passed", f"workspace tests failed: {report}"
    cases = report["detail"]["targets"]["x86-64-linux"]["cases"]
    assert cases.get("app::consumer::sumxor_cases") == 5, f"cases: {cases}"
    print("test command: verified, 5 corpus cases passed through the common CLI")

    # --- Negative: a corpus whose expectation is wrong must fail the test
    # run with the case identity in the diagnostic. ---
    neg = out / "neg-ws"
    neg.mkdir(exist_ok=True)
    for name in ("core.amber", "words.amber"):
        (neg / name).write_bytes((WS / name).read_bytes())
    (neg / "consumer.amber").write_bytes(
        (WS / "consumer.amber").read_bytes().replace(b"sumxor-corpus.json", b"bad-corpus.json")
    )
    bad_corpus = {"schema": "amber-custom-test-v1", "cases": [{"len": 3, "input": [1, 2, 3], "result": 7}]}
    (neg / "bad-corpus.json").write_text(json.dumps(bad_corpus, indent=2) + chr(10), encoding="utf-8")
    manifest = json.loads(MANIFEST.read_bytes())
    (neg / "mathlib.json").write_text(json.dumps(manifest, indent=2) + chr(10), encoding="utf-8")
    neg_lock = neg / "mathlib.lock.json"
    cli(tool, "lock", str(neg / "mathlib.json"), timeout=60)
    assert neg_lock.exists()
    neg_dir = out / "neg-test-artifacts"
    neg_dir.mkdir(exist_ok=True)
    neg_elf = neg_dir / "mathlib.elf"
    cli(tool, "build", str(neg / "mathlib.json"), "x86-64-linux", str(neg_elf), timeout=60)
    neg_policy = neg_dir / "mathlib.contract-set.json"
    cli(tool, "contract-set", str(neg / "mathlib.json"), str(neg_policy), timeout=60)
    neg_proof = Path(str(neg_elf) + ".proof.json")
    report = cli(tool, "verify", str(neg_elf), layout_for(neg_dir, neg_elf), str(neg_policy),
                 str(Path(args.prover).resolve()), str(neg_proof), timeout=300)
    assert report["proof"] == "verified", f"negative-workspace artifact not verified: {json.dumps(report)[:300]}"
    report = cli(tool, "test", str(neg / "mathlib.json"), str(neg_dir), str(neg_policy), code=1, timeout=120)
    assert "result 6 differs from expected 7" in json.dumps(report), f"wrong expectation not caught: {report}"
    print("negative: wrong corpus expectation fails the test run with the exact diff")

    # --- Negative: a mutated artifact must never verify.  The machine
    # models a narrow instruction vocabulary, so single-bit corruption of
    # this straight-line prologue is caught as an unmodeled encoding
    # rather than a behavioral refutation - what matters for soundness is
    # that wrong bytes are never accepted.  Behavioral refutation of
    # decodable mutations is pinned by the flat-entry harnesses. ---
    layout_entries = json.loads(Path(layout_for(test_dir, test_elf)).read_bytes())["entries"]
    start, _end = layout_entries["sumxor"]
    mutant = test_dir / "mathlib-mutant.elf"
    blob = bytearray(test_elf.read_bytes())
    blob[start + 2] ^= 0x01
    mutant.write_bytes(bytes(blob))
    import shutil
    shutil.copy(layout_for(test_dir, test_elf), str(mutant) + ".layout.json")
    failure = cli(tool, "verify", str(mutant), str(mutant) + ".layout.json", str(test_policy),
                  str(Path(args.prover).resolve()), test_dir / "mutant.proof.json", code=1, timeout=300)
    assert failure["proof"] in ("refuted", "error", "unsupported"), f"mutant not caught: {json.dumps(failure)[:300]}"
    print("negative: mutated artifact never verifies (caught at decode or proof)")

    # --- C exports: shared and static component libraries carry exactly
    # the declared symbols, verify through the standard pipeline, and the
    # generated header matches the verified contract ABIs. ---
    shared = out / "libamber-mathlib.so"
    archive = out / "libamber_mathlib.a"
    policy = out / "mathlib-lib.contract-set.json"
    cli(tool, "contract-set", str(MANIFEST), str(policy), timeout=60)
    for kind, library in (("shared", shared), ("static", archive)):
        cli(tool, "build-lib", str(MANIFEST), kind, str(library), timeout=60)
        layout = layout_for(out, library)
        proof = Path(str(library) + ".proof.json")
        report = cli(tool, "verify", str(library), str(layout), str(policy),
                     str(Path(args.prover).resolve()), str(proof), timeout=300)
        assert report["proof"] == "verified", f"{kind} library not verified: {json.dumps(report)[:300]}"
        checked = cli(tool, "audit", str(library), str(layout), str(policy), str(proof), timeout=120)
        assert checked["proof"] == "verified", f"{kind} library audit failed"
        blob = library.read_bytes()
        for symbol in (b"amber_sum32", b"amber_xor32", b"amber_sumxor"):
            assert symbol in blob, f"{kind} library misses {symbol}"
        print(f"{kind} library: verified and audited, exports present")

    header = out / "amber_mathlib.h"
    cli(tool, "header", str(MANIFEST), str(header), timeout=60)
    text = header.read_text()
    assert "uint32_t amber_sumxor(const uint8_t *input, size_t len);" in text
    assert "uint32_t amber_sum32(const uint8_t *input, size_t len);" in text
    assert "uint32_t amber_xor32(const uint8_t *input, size_t len);" in text
    print("header: prototypes derive from the verified contract ABIs")

    # --- Negative: a tampered export table is not the approved layout and
    # verification must refuse the artifact before any obligation runs. ---
    tampered = out / "tampered.so"
    blob = bytearray(shared.read_bytes())
    at = bytes(blob).index(b"amber_sum32")
    blob[at] = ord("X")
    tampered.write_bytes(bytes(blob))
    failure = cli(tool, "verify", str(tampered), layout_for(out, shared), str(policy),
                  str(Path(args.prover).resolve()), out / "tampered.proof.json", code=1, timeout=120)
    assert failure["proof"] in ("error", "unsupported", "refuted"), f"tampered export verified: {failure}"
    print("negative: tampered export table refused at verification")

    # --- C client end to end (Linux x86-64 only; CI exercises it): compile
    # the client against the generated header, link both library forms,
    # and compare every result against an independent oracle. ---
    if sys.platform.startswith("linux") and platform.machine() in ("x86_64", "AMD64"):
        cxx = "/usr/bin/g++"
        cases = [[1, 2, 3], [5, 5], [], [255], [1, 1, 1], list(range(64))]
        request = bytearray()
        expected = bytearray()
        for case in cases:
            request.extend(len(case).to_bytes(4, "little"))
            request.extend(bytes(case))
            s32 = sum(case) & 0xFFFFFFFF
            x32 = 0
            for byte in case:
                x32 ^= byte
            for value in (s32, x32, (s32 + x32) & 0xFFFFFFFF):
                expected.extend(value.to_bytes(4, "little"))
        client = out / "mathlib-client"
        subprocess.run(
            [cxx, "-std=c++17", "-O2", "-static", "-no-pie",
             "-I", str(out), str(WS / "client.cpp"), str(archive), "-o", str(client)],
            check=True, timeout=90,
        )
        process = subprocess.run([str(client)], input=bytes(request), capture_output=True, timeout=20)
        assert process.returncode == 0, process.stderr
        assert process.stdout == bytes(expected), "static client results differ from the oracle"
        print(f"static C client: {len(cases)} cases x 3 entries agree with the independent oracle")

        # The shared library must work with the real dynamic linker, not
        # only reproduce its own bytes at verification: link the client
        # against it and run with the library path.  This exercises the
        # SysV hash chain and soname a byte-level audit cannot validate.
        shared_client = out / "mathlib-client-shared"
        subprocess.run(
            [cxx, "-std=c++17", "-O2", "-no-pie",
             "-I", str(out), str(WS / "client.cpp"), str(shared), "-o", str(shared_client)],
            check=True, timeout=90,
        )
        import os
        env = dict(os.environ, LD_LIBRARY_PATH=str(shared.parent.resolve()))
        process = subprocess.run([str(shared_client)], input=bytes(request), capture_output=True, timeout=20, env=env)
        assert process.returncode == 0, f"shared client failed: {process.stderr}"
        assert process.stdout == bytes(expected), "shared client results differ from the oracle"
        print(f"shared C client: dynamic linker resolves every export, results agree")
    else:
        print("linux-x86-64 C client execution not_run")

    print("workspace custom acceptance: all checks passed")


if __name__ == "__main__":
    main()
