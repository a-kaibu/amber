import argparse
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "examples/contract-set.json"
SOURCE = ROOT / "examples/p0.amber"
ENV = {**os.environ, "PATH": ""}


def write(file, value):
    file.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def execute(command, expected=0, timeout=20):
    outcome = subprocess.run([str(arg) for arg in command], env=ENV, capture_output=True, timeout=timeout)
    assert outcome.returncode == expected, (command, outcome.returncode, outcome.stdout, outcome.stderr)
    return outcome.stdout


def cli(tool, *arguments, code=0):
    return json.loads(execute([tool, *arguments], expected=code))


def sidecar(file, suffix):
    return Path(str(file) + suffix)


def load(file):
    return json.loads(file.read_bytes())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tool", required=True, type=Path)
    parser.add_argument("--prover", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()

    tool = args.tool.resolve()
    prover = args.prover.resolve()
    work = args.out.resolve()
    work.mkdir(parents=True, exist_ok=True)

    secret = work / "issuer.secret.json"
    public = work / "issuer.public.json"
    trust = work / "trust.json"
    other_secret = work / "other.secret.json"
    other_public = work / "other.public.json"
    other_trust = work / "other-trust.json"

    key = cli(tool, "keygen", secret, public)
    assert key["detail"]["algorithm"] == "ed25519"
    cli(tool, "keygen", other_secret, other_public)
    cli(tool, "trust", trust, public)
    cli(tool, "trust", other_trust, other_public)

    artifact = work / "p0.elf"
    cli(tool, "build", SOURCE, "x86-64-linux", artifact)
    layout = sidecar(artifact, ".layout.json")
    proof = sidecar(artifact, ".proof.json")
    result = cli(tool, "verify", artifact, layout, LOCK, prover, proof, "--sign-key", secret)
    assert result["proof"] == "verified"
    assert load(proof)["attestation"]["algorithm"] == "ed25519"

    trusted = cli(tool, "audit", artifact, layout, LOCK, proof, "--trust", trust)
    assert trusted["proof"] == "verified"

    # Backward compatibility: an attestation is ignored when no trust store is supplied.
    untrusted = cli(tool, "audit", artifact, layout, LOCK, proof)
    assert untrusted["proof"] == "verified"

    unsigned_data = load(proof)
    unsigned_data.pop("attestation")
    unsigned = work / "unsigned.proof.json"
    write(unsigned, unsigned_data)
    missing = cli(tool, "audit", artifact, layout, LOCK, unsigned, "--trust", trust, code=1)
    assert "missing attestation" in missing["diagnostic"]["message"]

    # The generic signing command canonicalizes the payload, so formatting does not affect validity.
    write(unsigned, unsigned_data)
    resigned = work / "resigned.proof.json"
    cli(tool, "sign", unsigned, secret, resigned)
    assert cli(tool, "audit", artifact, layout, LOCK, resigned, "--trust", trust)["proof"] == "verified"

    tampered_data = load(proof)
    tampered_data["obligations"][0]["id"] = "tampered"
    tampered = work / "tampered.proof.json"
    write(tampered, tampered_data)
    invalid = cli(tool, "audit", artifact, layout, LOCK, tampered, "--trust", trust, code=1)
    assert "invalid attestation signature" in invalid["diagnostic"]["message"]

    wrong_key = cli(tool, "audit", artifact, layout, LOCK, proof, "--trust", other_trust, code=1)
    assert "key is not trusted" in wrong_key["diagnostic"]["message"]

    required_lock_data = load(LOCK)
    required_lock_data["require_attestation"] = True
    required_lock = work / "required-contract-set.json"
    write(required_lock, required_lock_data)
    required_proof = work / "required.proof.json"
    cli(tool, "verify", artifact, layout, required_lock, prover, required_proof, "--sign-key", secret)
    positive = cli(tool, "audit", artifact, layout, required_lock, required_proof, "--trust", trust)
    assert positive["proof"] == "verified"
    absent = cli(tool, "audit", artifact, layout, required_lock, required_proof, code=1)
    assert "requires a trusted attestation" in absent["diagnostic"]["message"]

    print(json.dumps({"proof": "verified", "test": "passed", "detail": {"cases": 8}}))


if __name__ == "__main__":
    main()
