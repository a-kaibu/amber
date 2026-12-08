"""Acceptance harness for bounded verification of integer-returning entries.

sum32 is the first input-len function: no output memory exists at all, so
the whole bounded contract is the width-32 result in the exit register.
The verifier compares it lane by lane - the same decomposition the spec
language itself uses when a width-32 value is stored into memory bytes -
which keeps the claim wire shape unchanged.

Pins:
  * the correct artifact verifies against the committed contract set,
  * the correct artifact is refuted - with a replay witness - when the
    contract declares a result that is off by one, proving the lane
    comparison verifies semantics rather than decode-level shape.
"""
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT, cli
from harness_common import parse_args, layout_for

EXAMPLES = ROOT / "examples"
SOURCE = EXAMPLES / "sum32.amber"
LOCK = EXAMPLES / "sum32-contract-set.json"


def main():
    args = parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    # sum32 declares only the native target, so the shared both-targets
    # helper does not apply; the artifact name still derives from the
    # package because the release gate locates artifacts that way.
    artifact = out / "sum32.elf"
    report = cli(args.tool, "build", str(SOURCE), "x86-64-linux", str(artifact), timeout=60)
    assert report["proof"] == "unknown", f"build failed: {report}"
    layout = layout_for(out, artifact)
    proof = Path(str(artifact) + ".proof.json")
    report = cli(
        args.tool, "verify", str(artifact), str(layout), str(LOCK),
        args.prover, str(proof), timeout=300,
    )
    assert report["proof"] == "verified", f"sum32 not verified: {json.dumps(report)[:400]}"
    print(f"x86-64-linux: verified ({report['detail']['obligations']} obligations)")

    # Negative: the same artifact against a contract whose result is off by
    # one must be refuted at proof level - never verified, never merely
    # unsupported - and the refutation must carry a replay witness.
    wrong = json.loads(LOCK.read_bytes())
    spec = wrong["custom_entries"]["sum32"]["spec"]
    wrong["custom_entries"]["sum32"]["spec"] = spec.replace(
        "result u32 = sum", "result u32 = add32(sum, const32(1))"
    )
    wrong_lock = out / "wrong-contract-set.json"
    wrong_lock.write_text(json.dumps(wrong, indent=2))
    wrong_proof = out / "wrong-proof.json"
    result = subprocess.run(
        [str(Path(args.tool).resolve()), "verify", str(artifact), str(layout),
         str(wrong_lock), str(Path(args.prover).resolve()), str(wrong_proof)],
        capture_output=True, text=True, timeout=300,
    )
    verdict = json.loads(result.stdout)
    assert verdict["proof"] == "refuted", (
        f"off-by-one contract must be refuted, got {verdict['proof']}: "
        f"{json.dumps(verdict)[:300]}"
    )
    assert "replay" in json.dumps(verdict), "refutation must carry a replay witness"

    print("sum32 bounded acceptance: all checks passed")


if __name__ == "__main__":
    main()
