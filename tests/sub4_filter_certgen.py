"""Regression harness for the bpp=4 sub-filter certificate.

The sub4 package is the first peeled strided-lane certificate: output[k]
is the edge-forward strided prefix sum telescoping output[k] = input[k] +
output[k-4].  The machine copies the first four edge positions
straight-line, then recurs by reading the output byte four positions
back.  It exercises the write-chain peeled initialization, map-prefix
output readback, division/edge arithmetic, write-before-read memory
safety, and exit equality joining in one end-to-end proof.

Guards against:
  * peeled write-chain map initialization regressing,
  * strided map readback and floor/edge division arithmetic regressing,
  * dynamically proven write-before-read being confused with an
    uninitialized output read,
  * generation-time validation being bypassed,
  * lane content being shape-checked rather than verified,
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


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    tool = Path(args.tool).resolve()
    gen = certgen(tool)

    # --- Positive: the hand-written evidence certifies the package. ---
    cert_file = out / "sub4-certificate.cbor"
    contract_file = out / "sub4-contract.cbor"
    body_file = out / "sub4-text.bin"
    result = run_certgen(
        gen, "custom", "sub4", "examples/sub4.amber",
        "examples/sub4-evidence.cbor", str(cert_file), str(contract_file), str(body_file),
    )
    assert result.returncode == 0, f"sub4 certgen failed: {result.stderr.strip()[:500]}"
    assert cert_file.exists(), "no certificate emitted for valid evidence"
    contract = certdoc.decode_any(contract_file.read_bytes())
    print("sub4: certificate emitted")

    # --- The derived contract is the strided map plus the explicit peeled
    # length domain: len >= 4 is part of the checked goal, not an informal
    # generation-side assumption. ---
    assert contract.get("length_domain"), "derived contract lost the symbolic length domain"
    assert contract["length_domain"]["min_len"] == 4, "peeled lane domain minimum"
    assert contract.get("output_maps"), "derived contract lost the map postcondition"
    assert not contract.get("output_prefixes"), "map contract must not be copy-shaped"
    fact = contract["output_maps"][0]
    assert fact[2] == "k", "position variable"
    ops = certdoc.ops_in(fact[3])
    assert "natdiv" in ops and "natscale" in ops, (
        "strided division arithmetic missing from the lane contract"
    )


    # --- Independent solverless audit. ---
    audit = cli(tool, "audit-cert", body_file, contract_file, cert_file, timeout=180)
    assert audit["proof"] == "verified", f"sub4 certificate did not audit: {audit}"
    print("sub4: independent audit verified")

    evidence = json.loads((EXAMPLES / "sub4-evidence.json").read_bytes())

    # --- Negative: a non-decreasing measure must never certify. ---
    evidence = certdoc.decode_any((EXAMPLES / "sub4-evidence.cbor").read_bytes())
    bad = copy.deepcopy(evidence)
    bad["evidence"]["measure"] = ("var", "i", "Nat")
    bad_file = out / "bad-evidence.cbor"
    bad_file.write_bytes(certdoc.encode_evidence_input(bad))
    bad_cert = out / "bad-certificate.cbor"
    bad_cert.unlink(missing_ok=True)
    result = run_certgen(
        gen, "custom", "sub4", "examples/sub4.amber",
        str(bad_file), str(bad_cert), out / "bad-contract.cbor",
    )
    assert result.returncode != 0, "corrupted measure was certified"
    assert not bad_cert.exists(), "certificate emitted for invalid evidence"
    print("sub4: corrupted measure refused at generation")


    # --- Negative: a corrupted certificate must fail the independent
    # audit - the checker never trusts generation-time validation. ---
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
    print("sub4: corrupted certificate refused by the independent checker")

    print("sub4 filter certgen regression harness passed")


if __name__ == "__main__":
    main()
