"""Regression harness for the first sequential-loop certificate.

The twoloop package is deliberately small: its result is constant zero,
so every interesting obligation is control-flow composition rather than
data arithmetic.  It has two natural count-down loops over the same ABI
length.  The first loop's evidence must frame the unchanged length
register forward, and the transition edge must establish the second
loop's invariant at iteration zero.  Correlated bypass/entry branch
combinations that are impossible are skipped only when their hypotheses
are exactly contradictory in the solverless linear fragment.

Certificates, contracts, and evidence inputs are deterministic CBOR over
the hash-consed term arena (docs/cbor-format.md); this harness mutates
the logical document structure through tests/certdoc.py and re-encodes,
so the negative cases exercise semantic corruption rather than text
corruption.

Guards against:
  * ordered additional evidence being dropped from the wire format,
  * loop transitions losing source-loop frame facts,
  * evidence count/head binding mistakes being accepted,
  * non-decreasing measures in later loops being certified,
  * generation-time validation or independent audit drifting apart.
"""
import copy
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, cli
from harness_common import parse_args
import certdoc

EXAMPLES = ROOT / "examples"


def certgen(tool):
    exe = "amber-certgen.exe" if sys.platform == "win32" else "amber-certgen"
    path = Path(tool).resolve().parent / exe
    assert path.exists(), f"certgen binary missing at {path}"
    return path


def run_certgen(binary, *args):
    return subprocess.run(
        [str(binary), *args], capture_output=True, text=True,
        encoding="utf-8", errors="replace", timeout=180,
    )


def try_bad_evidence(gen, out, doc, name):
    evidence_file = out / f"{name}-evidence.cbor"
    evidence_file.write_bytes(certdoc.encode_evidence_input(doc))
    cert_file = out / f"{name}-certificate.cbor"
    cert_file.unlink(missing_ok=True)
    result = run_certgen(
        gen, "custom", "twoloop", "examples/twoloop.amber",
        str(evidence_file), str(cert_file), out / f"{name}-contract.cbor",
    )
    assert result.returncode != 0, f"{name} was certified"
    assert not cert_file.exists(), f"certificate emitted for {name}"


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    tool = Path(args.tool).resolve()
    gen = certgen(tool)

    # --- Positive: ordered two-loop evidence certifies the package. ---
    cert_file = out / "twoloop-certificate.cbor"
    contract_file = out / "twoloop-contract.cbor"
    body_file = out / "twoloop-text.bin"
    result = run_certgen(
        gen, "custom", "twoloop", "examples/twoloop.amber",
        "examples/twoloop-evidence.cbor", str(cert_file), str(contract_file), str(body_file),
    )
    assert result.returncode == 0, f"twoloop certgen failed: {result.stderr.strip()[:500]}"
    assert cert_file.exists(), "no certificate emitted for valid evidence"
    cert = certdoc.decode_any(cert_file.read_bytes())
    assert cert["kind"] == "certificate" and cert["version"] == 1
    assert len(cert.get("additional_evidence", [])) == 1, "second loop evidence missing from the document"
    assert [cert["evidence"]["iter"], cert["additional_evidence"][0]["iter"]] == ["i", "j"]
    print("twoloop: certificate emitted with ordered loop evidence")

    contract = certdoc.decode_any(contract_file.read_bytes())
    assert contract["kind"] == "contract"
    assert contract.get("register_results") == [(0, ("bvlit", "Bv32", 0))], (
        "derived zero-result contract missing"
    )

    # --- Independent solverless audit. ---
    audit = cli(tool, "audit-cert", body_file, contract_file, cert_file, timeout=180)
    assert audit["proof"] == "verified", f"twoloop certificate did not audit: {audit}"
    print("twoloop: independent audit verified")

    evidence_doc = certdoc.decode_any((EXAMPLES / "twoloop-evidence.cbor").read_bytes())

    # --- Negative: the source loop must frame the length register used
    # by the intervening preheader to initialize the destination loop. ---
    bad = copy.deepcopy(evidence_doc)
    bad["evidence"]["nats"] = [
        fact for fact in bad["evidence"]["nats"] if fact[0] != 6
    ]
    try_bad_evidence(gen, out, bad, "missing-frame")
    print("twoloop: missing cross-loop frame refused at generation")

    # --- Negative: dropping the second bundle leaves the second natural
    # loop without positional evidence. ---
    bad = copy.deepcopy(evidence_doc)
    bad["additional_evidence"] = []
    try_bad_evidence(gen, out, bad, "missing-second-evidence")
    print("twoloop: missing second loop evidence refused at generation")

    # --- Negative: a concrete head annotation must match the CFG head
    # selected by program order.  A bogus head is not silently rebound. ---
    bad = copy.deepcopy(evidence_doc)
    bad["additional_evidence"][0]["head"] = 123456
    try_bad_evidence(gen, out, bad, "wrong-second-head")
    print("twoloop: wrong concrete loop head refused at generation")

    # --- Negative: every loop measure must independently decrease. ---
    bad = copy.deepcopy(evidence_doc)
    bad["additional_evidence"][0]["measure"] = ("var", "j", "Nat")
    try_bad_evidence(gen, out, bad, "nondecreasing-second-measure")
    print("twoloop: non-decreasing second measure refused at generation")

    # --- Negative: a corrupted certificate must fail independent audit. ---
    raw = cert_file.read_bytes()
    flipped = bytearray(raw)
    flipped[len(flipped) // 2] ^= 0x01
    corrupt_file = out / "corrupt-certificate.cbor"
    corrupt_file.write_bytes(bytes(flipped))
    result = subprocess.run(
        [str(tool), "audit-cert", str(body_file), str(contract_file), str(corrupt_file)],
        capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=60,
    )
    outcome = json.loads(result.stdout) if result.stdout.strip().startswith("{") else {}
    assert outcome.get("proof") != "verified" or result.returncode != 0, (
        "corrupted certificate audited as verified"
    )
    print("twoloop: corrupted certificate refused by the independent checker")

    print("twoloop certgen regression harness passed")


if __name__ == "__main__":
    main()
