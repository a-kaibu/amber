"""Regression harness for the crc32 certificate.

The crc32 package is the first bitwise-loop certificate: the PNG/zlib
CRC32 recurrence output folded over input bytes with the eight-times
unrolled per-bit step, written in the spec surface with repeat32,
proven with a hand-written fold invariant, and audited solverlessly.
It is the first consumer of the deep congruence machinery: hypothesis
equality rewriting joins the exit arithmetic (loop counter against
length), trunc-of-zext collapse preserves the width-32 machine-matching
chain shapes, and the two-phase congruence aligns the unrolled bitwise
rounds with the one-step fold expansion.

Guards against:
  * the fold-unfold congruence regressing (the machine chain is exactly
    one expansion of the invariant fold),
  * the exit-arithmetic equality rewriting regressing (the output byte
    comparison joins counter-phrased chains with length-phrased folds),
  * generation-time validation being bypassed (corrupted evidence must
    never yield a certificate),
  * the bitwise content being shape-checked rather than verified (the
    wrong polynomial must never certify),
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
        encoding="utf-8", errors="replace", timeout=600,
    )


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    tool = Path(args.tool).resolve()
    gen = certgen(tool)

    # --- Positive: the hand-written evidence certifies the package. ---
    cert_file = out / "crc32-certificate.json"
    contract_file = out / "crc32-contract.json"
    body_file = out / "crc32-text.bin"
    result = run_certgen(
        gen, "custom", "crc32", "examples/crc32.amber",
        "examples/crc32-evidence.json", str(cert_file), str(contract_file), str(body_file),
    )
    assert result.returncode == 0, f"crc32 certgen failed: {result.stderr.strip()[:400]}"
    assert cert_file.exists(), "no certificate emitted for valid evidence"
    print("crc32: certificate emitted")

    # --- Independent solverless audit. ---
    audit = cli(tool, "audit-cert", body_file, contract_file, cert_file, timeout=900)
    assert audit["proof"] == "verified", f"crc32 certificate did not audit: {audit}"
    print("crc32: independent audit verified")

    # --- Negative: a non-decreasing measure must never certify. ---
    evidence = json.loads((EXAMPLES / "crc32-evidence.json").read_bytes())
    bad = copy.deepcopy(evidence)
    bad["evidence"]["measure"] = {"Var": ["i", "Nat"]}
    bad_file = out / "bad-evidence.json"
    bad_file.write_bytes((json.dumps(bad, indent=1) + "\n").encode())
    bad_cert = out / "bad-certificate.json"
    bad_cert.unlink(missing_ok=True)
    result = run_certgen(
        gen, "custom", "crc32", "examples/crc32.amber",
        str(bad_file), str(bad_cert), out / "bad-contract.json",
    )
    assert result.returncode != 0, "corrupted measure was certified"
    assert not bad_cert.exists(), "certificate emitted for invalid evidence"
    print("crc32: corrupted measure refused at generation")

    # --- Negative: the wrong polynomial is not what the loop computes.
    # The bitwise round content is verified, never shape-checked: the
    # reflected-CRC polynomial 3988292384 replaced by the CRC-32C value
    # 2197175160 must never certify against this machine. ---
    bad2 = copy.deepcopy(evidence)

    def wrong_poly(term):
        if isinstance(term, dict):
            if "BvLit" in term:
                width, value = term["BvLit"]
                if value == 3988292384:
                    return {"BvLit": [width, 2197175160]}
            return {k: wrong_poly(v) for k, v in term.items()}
        if isinstance(term, list):
            return [wrong_poly(x) for x in term]
        return term

    bad2 = wrong_poly(bad2)
    bad2_file = out / "bad2-evidence.json"
    bad2_file.write_bytes((json.dumps(bad2, indent=1) + "\n").encode())
    bad2_cert = out / "bad2-certificate.json"
    bad2_cert.unlink(missing_ok=True)
    result = run_certgen(
        gen, "custom", "crc32", "examples/crc32.amber",
        str(bad2_file), str(bad2_cert), out / "bad2-contract.json",
    )
    assert result.returncode != 0, "wrong polynomial was certified for the crc loop"
    assert not bad2_cert.exists(), "certificate emitted for wrong bitwise content"
    print("crc32: wrong polynomial refused at generation")

    # --- Negative: a corrupted certificate must fail the independent
    # audit - the checker never trusts generation-time validation. ---
    raw = cert_file.read_bytes()
    flipped = bytearray(raw)
    flipped[len(flipped) // 2] ^= 0x01
    corrupt_file = out / "corrupt-certificate.json"
    corrupt_file.write_bytes(bytes(flipped))
    result = subprocess.run(
        [str(tool), "audit-cert", str(body_file), str(contract_file), str(corrupt_file)],
        capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=600,
    )
    outcome = json.loads(result.stdout) if result.stdout.strip().startswith("{") else {}
    assert outcome.get("proof") != "verified" or result.returncode != 0, (
        "corrupted certificate audited as verified"
    )
    print("crc32: corrupted certificate refused by the independent checker")

    print("crc32 certgen regression harness passed")


if __name__ == "__main__":
    main()
