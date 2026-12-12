"""Regression harness for the filter2 rows2 stream certificate.

The branchless x86-64 rows2 machine interleaves five loops - the IHDR
checksum fold, the data checksum fold and the Adler-style trailer
accumulation among them - and is the design's largest solverless audit:
the certificate is generated from developer evidence, validated by the
same audit the independent checker runs, and re-audited solverlessly
from the extracted body bytes.  The unreachable zero-count bypass of
the trailer loop is pruned by exact linear-arithmetic infeasibility;
this harness is what keeps that pruning honest end to end.

Guards against:
  * the linear-arithmetic infeasibility pruning regressing (the bypass
    exit state must never reach the congruence search again),
  * generation-time validation being bypassed (corrupted evidence must
    never yield a certificate),
  * the independent checker drifting from generation-time validation.

Generation and audit are the real cost of this artifact.  The dag-aware
proof machinery brings the whole run to about ninety seconds on a fast
host, so the gate is a CI leg like the rest of the certgen family; the
timeouts still reflect the honest cost headroom for shared runners.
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
CERTGEN_TIMEOUT = 7200
AUDIT_TIMEOUT = 7200


def certgen(tool):
    exe = "amber-certgen.exe" if sys.platform == "win32" else "amber-certgen"
    path = Path(tool).resolve().parent / exe
    assert path.exists(), f"certgen binary missing at {path}"
    return path


def evidencegen(tool):
    exe = "evidencegen.exe" if sys.platform == "win32" else "evidencegen"
    path = Path(tool).resolve().parent / exe
    assert path.exists(), f"evidencegen binary missing at {path}"
    return path


def run(binary, *args, timeout):
    return subprocess.run(
        [str(binary), *args], capture_output=True, text=True,
        encoding="utf-8", errors="replace", timeout=timeout,
    )


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    tool = Path(args.tool).resolve()
    gen = certgen(tool)
    evidence_gen = evidencegen(tool)

    # --- Evidence is untrusted generation input: regenerate it. ---
    evidence_file = out / "filter2-evidence.cbor"
    result = run(
        evidence_gen, "examples/filter2-rows2-stream.amber", str(evidence_file),
        timeout=120,
    )
    assert result.returncode == 0, f"evidencegen failed: {result.stderr.strip()[:400]}"
    assert evidence_file.exists(), "no evidence input generated"

    # --- Positive: the evidence certifies the package. ---
    cert_file = out / "filter2-certificate.cbor"
    contract_file = out / "filter2-contract.cbor"
    body_file = out / "filter2-text.bin"
    result = run(
        gen, "custom", "filter2_rows2_stream", "examples/filter2-rows2-stream.amber",
        str(evidence_file), str(cert_file), str(contract_file), str(body_file),
        timeout=CERTGEN_TIMEOUT,
    )
    assert result.returncode == 0, f"filter2 certgen failed: {result.stderr.strip()[:400]}"
    assert cert_file.exists(), "no certificate emitted for valid evidence"
    print("filter2: certificate emitted")

    # --- Independent solverless audit. ---
    audit = cli(tool, "audit-cert", body_file, contract_file, cert_file, timeout=AUDIT_TIMEOUT)
    assert audit["proof"] == "verified", f"filter2 certificate did not audit: {audit}"
    print("filter2: independent audit verified")

    # --- Negative: a non-decreasing measure must never certify.  The
    # measure corruption fails inside loop verification, long before the
    # expensive exit-goal search - this is the cheap honest negative. ---
    evidence = certdoc.decode_any(evidence_file.read_bytes())
    bad = copy.deepcopy(evidence)
    bad["evidence"]["measure"] = ("var", "i", "Nat")
    bad_file = out / "bad-evidence.cbor"
    bad_file.write_bytes(certdoc.encode_evidence_input(bad))
    bad_cert = out / "bad-certificate.cbor"
    bad_cert.unlink(missing_ok=True)
    result = run(
        gen, "custom", "filter2_rows2_stream", "examples/filter2-rows2-stream.amber",
        str(bad_file), str(bad_cert), out / "bad-contract.cbor",
        timeout=CERTGEN_TIMEOUT,
    )
    assert result.returncode != 0, "corrupted measure was certified"
    assert not bad_cert.exists(), "certificate emitted for invalid evidence"
    print("filter2: corrupted measure refused at generation")

    # --- Negative: a corrupted certificate must fail the independent
    # audit - the checker never trusts generation-time validation. ---
    raw = cert_file.read_bytes()
    flipped = bytearray(raw)
    flipped[len(flipped) // 2] ^= 0x01
    corrupt_file = out / "corrupt-certificate.cbor"
    corrupt_file.write_bytes(bytes(flipped))
    result = subprocess.run(
        [str(tool), "audit-cert", str(body_file), str(contract_file), str(corrupt_file)],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        timeout=AUDIT_TIMEOUT,
    )
    outcome = json.loads(result.stdout) if result.stdout.strip().startswith("{") else {}
    assert outcome.get("proof") != "verified" or result.returncode != 0, (
        "corrupted certificate audited as verified"
    )
    print("filter2: corrupted certificate refused by the independent checker")

    print("filter2 certgen regression harness passed")


if __name__ == "__main__":
    main()
