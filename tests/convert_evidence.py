#!/usr/bin/env python3
"""One-time migration: convert legacy JSON-wire evidence inputs into CBOR.

usage: convert_evidence.py INPUT.json OUTPUT.cbor

The conversion is byte-exact in content, not in shape: hash-consing and
the arena renumbering are recomputed from scratch, which is the point of
the new format.  Validation of the result happens downstream — certgen
audits the decoded evidence exactly as before.
"""

import json
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0] if "/" in __file__ else ".")
import certdoc


def main():
    if len(sys.argv) != 3:
        print("usage: convert_evidence.py INPUT.json OUTPUT.cbor", file=sys.stderr)
        return 2
    with open(sys.argv[1], "rb") as handle:
        data = json.loads(handle.read().decode("utf-8"))
    doc = certdoc.convert_legacy_input(data)
    encoded = certdoc.encode_evidence_input(doc)
    with open(sys.argv[2], "wb") as handle:
        handle.write(encoded)
    print(f"{sys.argv[1]} -> {sys.argv[2]}: {len(encoded)} bytes")
    return 0


if __name__ == "__main__":
    sys.exit(main())
