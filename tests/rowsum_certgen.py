"""Regression harness for the rowsum nested-fold certificate.

Rowsum is the first strided-loop certificate: a two-level nested fold
(len/4 rows of 4 bytes) whose row count comes from a 64-bit shift, whose
row accesses need the floor-division axioms, and whose exit arithmetic
solves equalities over division atoms.  The evidence is hand-written
JSON a third party could produce; certgen validates it with the same
audit the independent checker runs.

Guards against:
  * the shift-division correspondence regressing (initialization and the
    row-count invariant depend on it),
  * the division axioms or generalized slack/equality elimination
    regressing (access obligations and the exit congruence depend on
    them),
  * generation-time validation being bypassed (corrupted evidence must
    never yield a certificate),
  * the independent checker drifting from generation-time validation
    (the emitted certificate must audit solverlessly).
"""
import json
import sys
import subprocess
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, cli, execute
from harness_common import parse_args, layout_for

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
    cert_file = out / "rowsum-certificate.json"
    contract_file = out / "rowsum-contract.json"
    body_file = out / "rowsum-text.bin"
    result = run_certgen(
        gen, "custom", "rowsum", "examples/rowsum.amber",
        "examples/rowsum-evidence.json", str(cert_file), str(contract_file), str(body_file),
    )
    assert result.returncode == 0, f"rowsum certgen failed: {result.stderr.strip()[:400]}"
    assert cert_file.exists(), "no certificate emitted for valid evidence"
    cert = json.loads(cert_file.read_bytes())
    contract = json.loads(contract_file.read_bytes())
    print("rowsum: certificate emitted")

    # --- The derived contract is the nested-fold shape the spec declares:
    # len/4 rows, inner range over the row variable, division atom in the
    # postcondition. ---
    contract_text = json.dumps(contract)
    assert "rowsum32" in contract_text and "sum32" in contract_text, (
        "derived contract lost the nested recurrence keys"
    )
    assert "NatDiv" in contract_text, "derived contract lost the len/4 division atom"

    # --- Independent solverless audit: the certificate binds the linked
    # compositional text certgen emitted (call displacements are position
    # dependent, so no ELF extraction can substitute). ---
    audit = cli(tool, "audit-cert", body_file, contract_file, cert_file)
    assert audit["proof"] == "verified", f"rowsum certificate did not audit: {audit}"
    print("rowsum: independent audit verified")

    # --- Negative: a measure that does not decrease must never certify. ---
    evidence = json.loads((EXAMPLES / "rowsum-evidence.json").read_bytes())
    import copy
    bad = copy.deepcopy(evidence)
    bad["evidence"]["measure"] = {"Var": ["i", "Nat"]}
    bad_file = out / "bad-evidence.json"
    bad_file.write_bytes((json.dumps(bad, indent=1) + "\n").encode())
    bad_cert = out / "bad-certificate.json"
    bad_cert.unlink(missing_ok=True)
    result = run_certgen(
        gen, "custom", "rowsum", "examples/rowsum.amber",
        str(bad_file), str(bad_cert), out / "bad-contract.json",
    )
    assert result.returncode != 0, "corrupted measure was certified"
    assert not bad_cert.exists(), "certificate emitted for invalid evidence"
    print("rowsum: corrupted measure refused at generation")

    # --- Negative: corrupting the invariant nat fact must fail either at
    # generation or at the independent audit — never verify. ---
    bad2 = copy.deepcopy(evidence)
    # The cursor invariant is src + 4*i; off-by-one must break induction.
    def replace_four(term):
        if isinstance(term, dict):
            if term.get("NatLit") == 4:
                return {"NatLit": 5}
            return {k: replace_four(v) for k, v in term.items()}
        if isinstance(term, list):
            return [replace_four(x) for x in term]
        return term
    bad2 = replace_four(bad2)
    bad2_file = out / "bad2-evidence.json"
    bad2_file.write_bytes((json.dumps(bad2, indent=1) + "\n").encode())
    bad2_cert = out / "bad2-certificate.json"
    bad2_cert.unlink(missing_ok=True)
    result = run_certgen(
        gen, "custom", "rowsum", "examples/rowsum.amber",
        str(bad2_file), str(bad2_cert), out / "bad2-contract.json",
    )
    assert result.returncode != 0, "off-by-one cursor invariant was certified"
    assert not bad2_cert.exists(), "certificate emitted for off-by-one invariant"
    print("rowsum: off-by-one invariant refused at generation")

    # --- Negative: a corrupted certificate must fail the independent
    # audit — the checker never trusts generation-time validation. ---
    corrupt = json.loads(cert_file.read_bytes())
    corrupt["evidence"] = corrupt.get("evidence", {})
    corrupt_file = out / "corrupt-certificate.json"
    # Flip a byte deep inside the serialized evidence.
    raw = cert_file.read_bytes()
    flipped = bytearray(raw)
    flipped[len(flipped) // 2] ^= 0x01
    corrupt_file.write_bytes(bytes(flipped))
    result = subprocess.run(
        [str(tool), "audit-cert", str(body_file), str(contract_file), str(corrupt_file)],
        capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=60,
    )
    outcome = json.loads(result.stdout) if result.stdout.strip().startswith("{") else {}
    assert outcome.get("proof") != "verified" or result.returncode != 0, (
        "corrupted certificate audited as verified"
    )
    print("rowsum: corrupted certificate refused by the independent checker")

    print("rowsum certgen regression harness passed")


if __name__ == "__main__":
    main()
