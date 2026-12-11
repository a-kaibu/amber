"""Stage 3 acceptance harness for copy_disjoint: one inductive proof
covering every length, solver-less certificate audit, and the three-way
execution comparison (real engine / concrete instruction model /
independent oracle) at the boundary lengths 0,1,15,16,17,63,64,65,4095,
4096,4097,1MiB.

The pipeline is shared in inductive_common; what lives here is the
algorithm-specific oracle transcription and output shape.  The output
region carries sixteen slack bytes past the copied prefix so the
preservation of memory the contract does not cover is checked too.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT
from harness_common import parse_args
from inductive_common import run_acceptance

EXAMPLES = ROOT / "examples"
SLACK = 16


def oracle_output(data, size):
    """Spec semantics in independent Python: the input prefix is copied
    byte for byte; everything past the length is preserved."""
    return list(data) + [0x93] * (size - len(data))


def main():
    run_acceptance(
        parse_args(),
        entry="copy_disjoint",
        package="amber-copy-disjoint",
        source=EXAMPLES / "copy-disjoint.amber",
        lock=EXAMPLES / "copy-disjoint-audit-contract.cbor",
        certificate=EXAMPLES / "copy-disjoint-certificate.cbor",
        oracle_output=oracle_output,
        output_size=lambda length: length + SLACK,
    )


if __name__ == "__main__":
    main()
