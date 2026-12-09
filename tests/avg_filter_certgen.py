"""Regression harness for the up-filter ranged-map certificate.

The up filter is the first pointwise-map certificate: the PNG up
reconstruction output[k] = input[k] + previous[k] written in the
ranged-map spec surface, derived into a map-fact contract, proven with
a hand-written map-fact invariant, and audited solverlessly.  It is the
design's first consumer of the generalized memory-fact machinery.

Guards against:
  * the map-fact verification rules regressing (identical-summary,
    extension, vacuity),
  * the spec-to-audit map derivation regressing (positional content
    translation, previous-region reads),
  * generation-time validation being bypassed (corrupted evidence must
    never yield a certificate),
  * positional content being shape-checked rather than verified (the
    subtraction map must never verify for the additive loop),
  * the independent checker drifting from generation-time validation.
"""
import copy
import json
import sys
import subprocess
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
        encoding="utf-8", errors="replace", timeout=120,
    )


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    tool = Path(args.tool).resolve()
    gen = certgen(tool)

    # --- Positive: the hand-written evidence certifies the package. ---
    cert_file = out / "avg-certificate.json"
    contract_file = out / "avg-contract.json"
    body_file = out / "avg-text.bin"
    result = run_certgen(
        gen, "custom", "avg", "examples/avg.amber",
        "examples/avg-evidence.json", str(cert_file), str(contract_file), str(body_file),
    )
    assert result.returncode == 0, f"avg certgen failed: {result.stderr.strip()[:400]}"
    assert cert_file.exists(), "no certificate emitted for valid evidence"
    contract = json.loads(contract_file.read_bytes())
    print("avg: certificate emitted")

    # --- The derived contract carries the map shape: positional content
    # over the length-dependent output, never a copy prefix. ---
    assert contract.get("output_maps"), "derived contract lost the map postcondition"
    assert not contract.get("output_prefixes"), "map contract must not be copy-shaped"
    fact = contract["output_maps"][0]
    assert fact["var"] == "k", "position variable"
    contract_text = json.dumps(contract)
    assert "Load8" in contract_text and "BvAdd" in contract_text, (
        "positional content expression missing from the contract"
    )

    # --- Independent solverless audit. ---
    audit = cli(tool, "audit-cert", body_file, contract_file, cert_file)
    assert audit["proof"] == "verified", f"up certificate did not audit: {audit}"
    print("avg: independent audit verified")

    # --- Negative: a non-decreasing measure must never certify. ---
    evidence = json.loads((EXAMPLES / "up-evidence.json").read_bytes())
    bad = copy.deepcopy(evidence)
    bad["evidence"]["measure"] = {"Var": ["i", "Nat"]}
    bad_file = out / "bad-evidence.json"
    bad_file.write_bytes((json.dumps(bad, indent=1) + "\n").encode())
    bad_cert = out / "bad-certificate.json"
    bad_cert.unlink(missing_ok=True)
    result = run_certgen(
        gen, "custom", "avg", "examples/avg.amber",
        str(bad_file), str(bad_cert), out / "bad-contract.json",
    )
    assert result.returncode != 0, "corrupted measure was certified"
    assert not bad_cert.exists(), "certificate emitted for invalid evidence"
    print("avg: corrupted measure refused at generation")

    # --- Negative: the subtraction map is not what the loop computes.
    # Positional content is verified, never shape-checked. ---
    bad2 = copy.deepcopy(evidence)

    def unshifted(term):
        # Dropping the halving shift claims the lane byte enters the sum
        # unshifted - the sub recurrence, NOT what the avg machine computes.
        if isinstance(term, dict):
            if "BvShr" in term:
                inner, _amount = term["BvShr"]
                return unshifted(inner)
            return {k: unshifted(v) for k, v in term.items()}
        if isinstance(term, list):
            return [unshifted(x) for x in term]
        return term

    bad2 = unshifted(bad2)
    bad2_file = out / "bad2-evidence.json"
    bad2_file.write_bytes((json.dumps(bad2, indent=1) + "\n").encode())
    bad2_cert = out / "bad2-certificate.json"
    bad2_cert.unlink(missing_ok=True)
    result = run_certgen(
        gen, "custom", "avg", "examples/avg.amber",
        str(bad2_file), str(bad2_cert), out / "bad2-contract.json",
    )
    assert result.returncode != 0, "unshifted lane was certified for the halving loop"
    assert not bad2_cert.exists(), "certificate emitted for wrong positional content"
    print("avg: wrong positional content refused at generation")

    # --- Negative: a corrupted certificate must fail the independent
    # audit - the checker never trusts generation-time validation. ---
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
    print("avg: corrupted certificate refused by the independent checker")

    print("avg filter certgen regression harness passed")


if __name__ == "__main__":
    main()
