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
    cert_file = out / "sub4-certificate.json"
    contract_file = out / "sub4-contract.json"
    body_file = out / "sub4-text.bin"
    result = run_certgen(
        gen, "custom", "sub4", "examples/sub4.amber",
        "examples/sub4-evidence.json", str(cert_file), str(contract_file), str(body_file),
    )
    assert result.returncode == 0, f"sub4 certgen failed: {result.stderr.strip()[:500]}"
    assert cert_file.exists(), "no certificate emitted for valid evidence"
    contract = json.loads(contract_file.read_bytes())
    print("sub4: certificate emitted")

    # --- The derived contract is the strided map plus the explicit peeled
    # length domain: len >= 4 is part of the checked goal, not an informal
    # generation-side assumption. ---
    assert contract.get("contract_version") == 2, "peeled lane contract must carry the length-domain version"
    assert contract.get("length_domain"), "derived contract lost the symbolic length domain"
    assert contract["length_domain"]["min_len"] == 4, "peeled lane domain minimum"
    assert contract.get("output_maps"), "derived contract lost the map postcondition"
    assert not contract.get("output_prefixes"), "map contract must not be copy-shaped"
    fact = contract["output_maps"][0]
    assert fact["var"] == "k", "position variable"
    contract_text = json.dumps(contract)
    assert "NatDiv" in contract_text and "NatScale" in contract_text, (
        "strided division arithmetic missing from the lane contract"
    )

    # --- Independent solverless audit. ---
    audit = cli(tool, "audit-cert", body_file, contract_file, cert_file, timeout=180)
    assert audit["proof"] == "verified", f"sub4 certificate did not audit: {audit}"
    print("sub4: independent audit verified")

    evidence = json.loads((EXAMPLES / "sub4-evidence.json").read_bytes())

    # --- Negative: a non-decreasing measure must never certify. ---
    bad = copy.deepcopy(evidence)
    bad["evidence"]["measure"] = {"Var": ["i", "Nat"]}
    bad_file = out / "bad-evidence.json"
    bad_file.write_bytes((json.dumps(bad, indent=1) + "\n").encode())
    bad_cert = out / "bad-certificate.json"
    bad_cert.unlink(missing_ok=True)
    result = run_certgen(
        gen, "custom", "sub4", "examples/sub4.amber",
        str(bad_file), str(bad_cert), out / "bad-contract.json",
    )
    assert result.returncode != 0, "corrupted measure was certified"
    assert not bad_cert.exists(), "certificate emitted for invalid evidence"
    print("sub4: corrupted measure refused at generation")

    # --- Negative: the wrong lane stride is not what the machine computes.
    # Positional lane content is verified, never shape-checked. ---
    bad2 = copy.deepcopy(evidence)

    def wrong_stride(term):
        if isinstance(term, dict):
            if "NatScale" in term:
                scale, inner = term["NatScale"]
                if scale == 4:
                    return {"NatScale": [3, wrong_stride(inner)]}
            return {k: wrong_stride(v) for k, v in term.items()}
        if isinstance(term, list):
            return [wrong_stride(x) for x in term]
        return term

    bad2 = wrong_stride(bad2)
    bad2_file = out / "bad2-evidence.json"
    bad2_file.write_bytes((json.dumps(bad2, indent=1) + "\n").encode())
    bad2_cert = out / "bad2-certificate.json"
    bad2_cert.unlink(missing_ok=True)
    result = run_certgen(
        gen, "custom", "sub4", "examples/sub4.amber",
        str(bad2_file), str(bad2_cert), out / "bad2-contract.json",
    )
    assert result.returncode != 0, "wrong lane stride was certified"
    assert not bad2_cert.exists(), "certificate emitted for wrong positional content"
    print("sub4: wrong lane stride refused at generation")

    # --- Negative: reading the uninitialized output even once must never
    # certify.  The inserted load is semantically dead (r9 is overwritten
    # by the peel before use) and leaves every register/memory value
    # unchanged, so rejection can only come from memory-safety reasoning:
    # write-before-read provenance must not be confused with permission
    # to inspect output memory before the execution writes it. ---
    machine = (EXAMPLES / "sub4.amber").read_text(encoding="utf-8")
    store_needle = "  mov byte [rdi], al @ 8807\n"
    assert store_needle in machine, "sub4 machine peel shape changed"
    mutant = machine.replace(
        store_needle,
        "  movzx r9d, byte [rdi] @ 440fb60f\n" + store_needle,
        1,
    )
    mutant_file = out / "sub4-uninitialized-read.amber"
    mutant_file.write_bytes(mutant.encode())
    mutant_cert = out / "uninitialized-read-certificate.json"
    mutant_cert.unlink(missing_ok=True)
    result = run_certgen(
        gen, "custom", "sub4", str(mutant_file),
        "examples/sub4-evidence.json", str(mutant_cert),
        out / "uninitialized-read-contract.json",
    )
    assert result.returncode != 0, "uninitialized output read was certified"
    assert not mutant_cert.exists(), "certificate emitted for uninitialized output read"
    print("sub4: uninitialized output read refused at generation")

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
    print("sub4: corrupted certificate refused by the independent checker")

    print("sub4 filter certgen regression harness passed")


if __name__ == "__main__":
    main()
