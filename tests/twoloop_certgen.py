"""Regression harness for the first sequential-loop certificate.

The twoloop package is deliberately small: its result is constant zero,
so every interesting obligation is control-flow composition rather than
data arithmetic.  It has two natural count-down loops over the same ABI
length.  The first loop's evidence must frame the unchanged length
register forward, and the transition edge must establish the second
loop's invariant at iteration zero.  Correlated bypass/entry branch
combinations that are impossible are skipped only when their hypotheses
are exactly contradictory in the solverless linear fragment.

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


def try_bad_evidence(gen, out, evidence, name):
    evidence_file = out / f"{name}-evidence.json"
    evidence_file.write_bytes((json.dumps(evidence, indent=1) + "\n").encode())
    cert_file = out / f"{name}-certificate.json"
    cert_file.unlink(missing_ok=True)
    result = run_certgen(
        gen, "custom", "twoloop", "examples/twoloop.amber",
        str(evidence_file), str(cert_file), out / f"{name}-contract.json",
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
    cert_file = out / "twoloop-certificate.json"
    contract_file = out / "twoloop-contract.json"
    body_file = out / "twoloop-text.bin"
    result = run_certgen(
        gen, "custom", "twoloop", "examples/twoloop.amber",
        "examples/twoloop-evidence.json", str(cert_file), str(contract_file), str(body_file),
    )
    assert result.returncode == 0, f"twoloop certgen failed: {result.stderr.strip()[:500]}"
    assert cert_file.exists(), "no certificate emitted for valid evidence"
    cert = json.loads(cert_file.read_bytes())
    assert cert["format_version"] == 5, "multi-loop certificate must use format 5"
    assert len(cert.get("additional_evidence", [])) == 1, "second loop evidence missing from wire"
    assert [cert["evidence"]["iter"], cert["additional_evidence"][0]["iter"]] == ["i", "j"]
    print("twoloop: certificate emitted with ordered loop evidence")

    contract = json.loads(contract_file.read_bytes())
    assert contract.get("register_results") == [[0, {"BvLit": ["Bv32", 0]}]], (
        "derived zero-result contract missing"
    )

    # --- Independent solverless audit. ---
    audit = cli(tool, "audit-cert", body_file, contract_file, cert_file, timeout=180)
    assert audit["proof"] == "verified", f"twoloop certificate did not audit: {audit}"
    print("twoloop: independent audit verified")

    evidence = json.loads((EXAMPLES / "twoloop-evidence.json").read_bytes())

    # --- Negative: the source loop must frame the length register used
    # by the intervening preheader to initialize the destination loop. ---
    bad = copy.deepcopy(evidence)
    bad["evidence"]["nats"] = [
        fact for fact in bad["evidence"]["nats"] if fact["reg"] != 6
    ]
    try_bad_evidence(gen, out, bad, "missing-frame")
    print("twoloop: missing cross-loop frame refused at generation")

    # --- Negative: dropping the second bundle leaves the second natural
    # loop without positional evidence. ---
    bad = copy.deepcopy(evidence)
    bad.pop("additional_evidence")
    try_bad_evidence(gen, out, bad, "missing-second-evidence")
    print("twoloop: missing second loop evidence refused at generation")

    # --- Negative: a concrete head annotation must match the CFG head
    # selected by program order.  A bogus head is not silently rebound. ---
    bad = copy.deepcopy(evidence)
    bad["additional_evidence"][0]["head"] = 123456
    try_bad_evidence(gen, out, bad, "wrong-second-head")
    print("twoloop: wrong concrete loop head refused at generation")

    # --- Negative: every loop measure must independently decrease. ---
    bad = copy.deepcopy(evidence)
    bad["additional_evidence"][0]["measure"] = {"Var": ["j", "Nat"]}
    try_bad_evidence(gen, out, bad, "nondecreasing-second-measure")
    print("twoloop: non-decreasing second measure refused at generation")

    # --- Negative: a corrupted certificate must fail independent audit. ---
    raw = cert_file.read_bytes()
    flipped = bytearray(raw)
    flipped[len(flipped) // 2] ^= 0x01
    corrupt_file = out / "corrupt-certificate.json"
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
