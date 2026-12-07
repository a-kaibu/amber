"""Stage 3 acceptance harness for byte_sum: one inductive proof covering
every length, solver-less certificate audit, and the three-way execution
comparison (real engine / concrete instruction model / independent oracle)
at the boundary lengths 0,1,15,16,17,63,64,65,4095,4096,4097,1MiB.

The pipeline is shared in inductive_common; what lives here is the
algorithm-specific oracle transcription and output shape.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p0 import ROOT
from harness_common import parse_args
from inductive_common import run_acceptance

EXAMPLES = ROOT / "examples"


def oracle_output(data, size):
    """Spec semantics in independent Python: output is the little-endian
    32-bit byte sum; bytes past the four output bytes preserve."""
    total = sum(data) % (1 << 32)
    return [(total >> (8 * i)) & 0xFF for i in range(4)] + [0x93] * (size - 4)


def main():
    run_acceptance(
        parse_args(),
        entry="byte_sum",
        package="amber-byte-sum",
        source=EXAMPLES / "byte-sum.amber",
        lock=EXAMPLES / "byte-sum-audit-contract.json",
        certificate=EXAMPLES / "byte-sum-certificate.json",
        oracle_output=oracle_output,
        output_size=lambda length: 64,
    )


if __name__ == "__main__":
    main()
