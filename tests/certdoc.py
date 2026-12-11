"""Python implementation of the Amber certificate document model.

Mirrors src/certcbor.rs: hash-consed term arena in first-use order,
symbol table, topological emission, and the document schemas of
docs/cbor-format.md.  Harnesses use this to

  1. convert legacy JSON-wire evidence inputs into CBOR documents
     (one-time migration of the checked-in examples), and
  2. mutate documents semantically in negative tests — corrupting a
     measure, renumbering a table — in ways pure bit-flipping cannot
     express.

Terms are nested tuples with symbolic op tags:
    ('natlit', v)  ('bvlit', sort, v)  ('var', name, sort)
    ('natadd', a, b) ...  ('fold', rec, mem, low, high, init, stepvar, accvar, step)
Sorts are the strings 'Nat'/'Bv8'/'Bv32'/'Bv64' exactly as the legacy
wire spelled them; the sort-id assignment happens at assembly.
"""

import cborlite


OPS = {
    "natlit": 0,
    "bvlit": 1,
    "var": 2,
    "natscale": 3,
    "natdiv": 4,
    "zext": 5,
    "trunc": 6,
    "nattobv": 7,
    "bvtonat": 8,
    "bvshr": 9,
    "load8": 10,
    "natadd": 11,
    "natsub": 12,
    "bvadd": 13,
    "bvsub": 14,
    "bvxor": 15,
    "bvand": 16,
    "bvult": 17,
    "bvule": 18,
    "bvselect": 19,
    "fold": 20,
}
OP_NAMES = {v: k for k, v in OPS.items()}

SORTS = {"Nat": 0, "Bv8": 1, "Bv32": 2, "Bv64": 3}
SORT_NAMES = {v: k for k, v in SORTS.items()}

# Operand layout per op, mirroring the op_spec table in certcbor.rs:
#   c = child node, i = immediate, s = symbol, t = sort
LAYOUT = {
    "natlit": "i",
    "bvlit": "ti",
    "var": "st",
    "natscale": "ic",
    "natdiv": "ic",
    "zext": "tc",
    "trunc": "tc",
    "nattobv": "tc",
    "bvtonat": "c",
    "bvshr": "ci",
    "load8": "sc",
    "natadd": "cc",
    "natsub": "cc",
    "bvadd": "cc",
    "bvsub": "cc",
    "bvxor": "cc",
    "bvand": "cc",
    "bvult": "cc",
    "bvule": "cc",
    "bvselect": "ccc",
    "fold": "sscccssc",
}


class Assembler:
    """Structural hash-consing arena, first-use order — mirrors certcbor.rs."""

    def __init__(self):
        self.symbols = []
        self.symbol_index = {}
        self.nodes = []
        self.node_index = {}

    def intern_symbol(self, name):
        if name in self.symbol_index:
            return self.symbol_index[name]
        index = len(self.symbols)
        self.symbols.append(name)
        self.symbol_index[name] = index
        return index

    def intern_node(self, operands):
        key = tuple(operands)
        if key in self.node_index:
            return self.node_index[key]
        index = len(self.nodes)
        self.nodes.append(list(operands))
        self.node_index[key] = index
        return index

    def intern_term(self, term):
        """Iterative post-order internment of a nested-tuple term."""
        tag = term[0]
        memo = {}
        stack = [("visit", term)]
        while stack:
            mode, node = stack.pop()
            if mode == "visit":
                if id(node) in memo:
                    continue
                stack.append(("build", node))
                for kind, child in zip(LAYOUT[node[0]], node[1:]):
                    if kind == "c":
                        stack.append(("visit", child))
            else:
                if id(node) in memo:
                    continue
                tag = node[0]
                operands = [OPS[tag]]
                for kind, part in zip(LAYOUT[tag], node[1:]):
                    if kind == "c":
                        operands.append(memo[id(part)])
                    elif kind == "i":
                        operands.append(part)
                    elif kind == "s":
                        operands.append(self.intern_symbol(part))
                    elif kind == "t":
                        operands.append(SORTS[part])
                memo[id(node)] = self.intern_node(operands)
        return memo[id(term)]

    def intern_cmp(self, cmpop, a, b):
        op = {"le": 0, "lt": 1, "eq": 2}[cmpop]
        return (op, self.intern_term(a), self.intern_term(b))

    def symbols_value(self):
        return list(self.symbols)

    def terms_value(self):
        return [list(node) for node in self.nodes]


# ---------------------------------------------------------------------------
# Logical-structure helpers shared by the schemas.
# ---------------------------------------------------------------------------


def intern_evidence(assembly, evidence):
    """evidence is a dict with head/iter/bounds/nats/bvs/memory/maps/measure/measure_lower,
    terms as nested tuples.  Returns the CBOR-value shape."""
    bounds = []
    for cmpop, a, b in evidence["bounds"]:
        op, an, bn = assembly.intern_cmp(cmpop, a, b)
        bounds.append([op, an, bn])
    regfacts = lambda facts: [[reg, assembly.intern_term(value)] for reg, value in facts]
    memory = [
        [assembly.intern_term(dst), assembly.intern_term(src), assembly.intern_term(length)]
        for dst, src, length in evidence.get("memory", [])
    ]
    maps = [
        [
            assembly.intern_term(dst),
            assembly.intern_term(length),
            assembly.intern_symbol(var),
            assembly.intern_term(expr),
        ]
        for dst, length, var, expr in evidence.get("maps", [])
    ]
    measure = assembly.intern_term(evidence["measure"])
    lop, la, lb = assembly.intern_cmp(*evidence["measure_lower"])
    return cborlite.cormap(
        [
            (1, evidence["head"]),
            (2, assembly.intern_symbol(evidence["iter"])),
            (3, bounds),
            (4, regfacts(evidence.get("nats", []))),
            (5, regfacts(evidence.get("bvs", []))),
            (6, memory),
            (7, maps),
            (8, measure),
            (9, [lop, la, lb]),
        ]
    )


def encode_evidence_input(doc):
    """doc: dict with evidence/additional_evidence (+ optional goal fields)."""
    assembly = Assembler()
    evidence = intern_evidence(assembly, doc["evidence"])
    additional = [intern_evidence(assembly, ev) for ev in doc.get("additional_evidence", [])]
    entries = [
        (1, 1),
        (2, None),  # placeholders — tables rebuilt after every internment
        (3, None),
        (4, evidence),
        (5, additional),
    ]
    if doc.get("bindings") is not None:
        entries.append((6, [[reg, assembly.intern_term(term)] for reg, term in doc["bindings"]]))
    if doc.get("regions") is not None:
        entries.append((7, [encode_region(assembly, r) for r in doc["regions"]]))
    if doc.get("postcondition") is not None:
        entries.append((8, [[off, assembly.intern_term(term)] for off, term in doc["postcondition"]]))
    if doc.get("output_base") is not None:
        entries.append((9, assembly.intern_term(doc["output_base"])))
    if doc.get("memory_postcondition") is not None:
        entries.append(
            (
                10,
                [
                    [assembly.intern_term(f[0]), assembly.intern_term(f[1]), assembly.intern_term(f[2])]
                    for f in doc["memory_postcondition"]
                ],
            )
        )
    if doc.get("callees"):
        entries.append(
            (11, [[name, intern_evidence(assembly, ev)] for name, ev in doc["callees"]])
        )
    table_entries = []
    for key, value in entries:
        if key == 2:
            value = assembly.symbols_value()
        elif key == 3:
            value = assembly.terms_value()
        table_entries.append((key, value))
    return cborlite.dumps(cborlite.cormap(table_entries))


def encode_region(assembly, region):
    return cborlite.cormap(
        [
            (1, assembly.intern_symbol(region["memory"])),
            (2, assembly.intern_term(region["base"])),
            (3, assembly.intern_term(region["length"])),
            (4, bool(region["readable"])),
            (5, bool(region["writable"])),
            (6, bool(region["initialized"])),
        ]
    )


# ---------------------------------------------------------------------------
# Legacy JSON-wire reading (the migration path for checked-in examples).
# ---------------------------------------------------------------------------

LEGACY_OPS = {
    "NatLit": "natlit",
    "BvLit": "bvlit",
    "Var": "var",
    "NatScale": "natscale",
    "NatDiv": "natdiv",
    "Zext": "zext",
    "Trunc": "trunc",
    "NatToBv": "nattobv",
    "BvToNat": "bvtonat",
    "BvShr": "bvshr",
    "Load8": "load8",
    "NatAdd": "natadd",
    "NatSub": "natsub",
    "BvAdd": "bvadd",
    "BvSub": "bvsub",
    "BvXor": "bvxor",
    "BvAnd": "bvand",
    "BvUlt": "bvult",
    "BvUle": "bvule",
    "BvSelect": "bvselect",
    "Fold": "fold",
}


def legacy_term(wire):
    """Convert one legacy JSON-wire term (tree or Dag shape) to nested tuples."""
    if isinstance(wire, dict) and "Dag" in wire:
        dag = wire["Dag"]
        nodes = dag["nodes"]
        built = [None] * len(nodes)

        def build(index):
            if built[index] is not None:
                return built[index]
            node = nodes[index]
            built[index] = convert_node(node, build)
            return built[index]

        def convert_node(node, build):
            (tag, payload), = node.items()
            name = LEGACY_OPS[tag]
            if tag == "NatLit":
                return ("natlit", payload)
            if tag == "BvLit":
                return ("bvlit", payload[0], payload[1])
            if tag == "Var":
                return ("var", payload[0], payload[1])
            if tag in ("NatScale", "NatDiv"):
                return (name, payload[0], build(payload[1]))
            if tag in ("Zext", "Trunc", "NatToBv"):
                return (name, payload[0], build(payload[1]))
            if tag == "BvToNat":
                return (name, build(payload))
            if tag == "BvShr":
                return (name, build(payload[0]), payload[1])
            if tag == "Load8":
                return (name, payload[0], build(payload[1]))
            if tag == "BvSelect":
                return (name, build(payload[0]), build(payload[1]), build(payload[2]))
            if tag == "Fold":
                return (
                    "fold",
                    payload["recurrence"],
                    payload["memory"],
                    build(payload["low"]),
                    build(payload["high"]),
                    build(payload["init"]),
                    payload["step_var"],
                    payload["acc_var"],
                    build(payload["step"]),
                )
            return (name, build(payload[0]), build(payload[1]))

        return build(dag["root"])
    # Tree shape.
    (tag, payload), = wire.items()
    name = LEGACY_OPS[tag]
    if tag == "NatLit":
        return ("natlit", payload)
    if tag == "BvLit":
        return ("bvlit", payload[0], payload[1])
    if tag == "Var":
        return ("var", payload[0], payload[1])
    if tag in ("NatScale", "NatDiv"):
        return (name, payload[0], legacy_term(payload[1]))
    if tag in ("Zext", "Trunc", "NatToBv"):
        return (name, payload[0], legacy_term(payload[1]))
    if tag == "BvToNat":
        return (name, legacy_term(payload))
    if tag == "BvShr":
        return (name, legacy_term(payload[0]), payload[1])
    if tag == "Load8":
        return (name, payload[0], legacy_term(payload[1]))
    if tag == "BvSelect":
        return (name, legacy_term(payload[0]), legacy_term(payload[1]), legacy_term(payload[2]))
    if tag == "Fold":
        return (
            "fold",
            payload["recurrence"],
            payload["memory"],
            legacy_term(payload["low"]),
            legacy_term(payload["high"]),
            legacy_term(payload["init"]),
            payload["step_var"],
            payload["acc_var"],
            legacy_term(payload["step"]),
        )
    return (name, legacy_term(payload[0]), legacy_term(payload[1]))


def legacy_cmp(wire):
    (tag, payload), = wire.items()
    op = {"Le": "le", "Lt": "lt", "Eq": "eq"}[tag]
    return (op, legacy_term(payload[0]), legacy_term(payload[1]))


def legacy_evidence(wire):
    return {
        "head": wire["head"],
        "iter": wire["iter"],
        "bounds": [legacy_cmp(cmp) for cmp in wire.get("bounds", [])],
        "nats": [(fact["reg"], legacy_term(fact["value"])) for fact in wire.get("nats", [])],
        "bvs": [(fact["reg"], legacy_term(fact["value"])) for fact in wire.get("bvs", [])],
        "memory": [
            (legacy_term(f["dst"]), legacy_term(f["src"]), legacy_term(f["len"]))
            for f in wire.get("memory", [])
        ],
        "maps": [
            (legacy_term(f["dst"]), legacy_term(f["len"]), f["var"], legacy_term(f["expr"]))
            for f in wire.get("maps", [])
        ],
        "measure": legacy_term(wire["measure"]),
        "measure_lower": legacy_cmp(wire["measure_lower"]),
    }


def convert_legacy_input(data):
    """Convert a parsed legacy evidence-input JSON document into the
    logical doc shape `encode_evidence_input` consumes."""
    doc = {
        "evidence": legacy_evidence(data["evidence"]),
        "additional_evidence": [legacy_evidence(ev) for ev in data.get("additional_evidence", [])],
    }
    if data.get("bindings") is not None:
        doc["bindings"] = [(b["reg"], legacy_term(b["term"])) for b in data["bindings"]]
    if data.get("regions") is not None:
        doc["regions"] = [
            {
                "memory": r["memory"],
                "base": legacy_term(r["base"]),
                "length": legacy_term(r["length"]),
                "readable": r["readable"],
                "writable": r["writable"],
                "initialized": r["initialized"],
            }
            for r in data["regions"]
        ]
    if data.get("postcondition") is not None:
        doc["postcondition"] = [(b["offset"], legacy_term(b["term"])) for b in data["postcondition"]]
    if data.get("output_base") is not None:
        doc["output_base"] = legacy_term(data["output_base"])
    if data.get("memory_postcondition") is not None:
        doc["memory_postcondition"] = [
            (legacy_term(f["dst"]), legacy_term(f["src"]), legacy_term(f["len"]))
            for f in data["memory_postcondition"]
        ]
    if data.get("callees"):
        callees = sorted(data["callees"].items())
        doc["callees"] = [(name, legacy_evidence(c["evidence"])) for name, c in callees]
    return doc


# ---------------------------------------------------------------------------
# Decoding: CBOR documents back into python logical structures.
# ---------------------------------------------------------------------------


def reconstruct_nodes(symbols, nodes):
    """Iteratively rebuild nested-tuple terms for every node in the arena.
    Returns a list where index i is the term for node i.  Assumes the
    validator already ran (the encoder side produces canonical tables;
    documents under test are produced by the Rust toolchain, which
    validates)."""
    built = [None] * len(nodes)

    def build(index, stack=()):
        if built[index] is not None:
            return built[index]
        if index in stack:
            raise ValueError("cyclic node reference")
        node = nodes[index]
        op = node[0]
        name = OP_NAMES[op]
        parts = []
        for kind, operand in zip(LAYOUT[name], node[1:]):
            if kind == "c":
                parts.append(build(operand, stack + (index,)))
            elif kind == "i":
                parts.append(operand)
            elif kind == "s":
                parts.append(symbols[operand])
            elif kind == "t":
                parts.append(SORT_NAMES[operand])
        built[index] = tuple([name] + parts)
        return built[index]

    for i in range(len(nodes)):
        build(i)
    return built


def decode_evidence_value(value, terms, symbols):
    def cmp_of(item):
        op = {0: "le", 1: "lt", 2: "eq"}[item[0]]
        return (op, terms[item[1]], terms[item[2]])

    return {
        "head": value.get(1),
        "iter": symbols[value.get(2)],
        "bounds": [cmp_of(c) for c in value.get(3, [])],
        "nats": [(f[0], terms[f[1]]) for f in value.get(4, [])],
        "bvs": [(f[0], terms[f[1]]) for f in value.get(5, [])],
        "memory": [(terms[f[0]], terms[f[1]], terms[f[2]]) for f in value.get(6, [])],
        "maps": [(terms[f[0]], terms[f[1]], symbols[f[2]], terms[f[3]]) for f in value.get(7, [])],
        "measure": terms[value.get(8)],
        "measure_lower": cmp_of(value.get(9)),
    }


def decode_document(data):
    """Parse any certificate-family document.  Returns a dict with a
    'kind' discriminator and the decoded payload; terms are nested
    tuples and facts keyed as in the logical model."""
    value = cborlite.loads(data)
    if not isinstance(value, cborlite.cormap):
        raise ValueError("document is not a map")
    symbols = value.get(2)
    nodes = value.get(3)
    terms = reconstruct_nodes(symbols, nodes)
    version = value.get(1)

    # Evidence input: key 4 holds evidence directly; certificate: key 4
    # is the evidence too but key layout differs — discriminate on the
    # presence of digest keys (certificate has bytes at key 5 of the
    # bindings) — simplest robust discriminator: the evidence input has
    # no key 6+ digest triple and no key 7 composition; the certificate
    # schema per docs/cbor-format.md keys 1..8 with digests.
    keys = {k for k, _ in value.pairs}
    out = {"version": version, "symbols": symbols, "node_count": len(nodes)}

    def region_of(item):
        return {
            "memory": symbols[item.get(1)],
            "base": terms[item.get(2)],
            "length": terms[item.get(3)],
            "readable": item.get(4),
            "writable": item.get(5),
            "initialized": item.get(6),
        }

    if isinstance(value.get(4), cborlite.cormap) and 6 in keys and isinstance(value.get(6), list):
        # Could be evidence-input-with-bindings or contract/certificate.
        pass
    # Decide by shape of key 4: evidence maps are cormaps; contract key 4
    # is the abi region group.  For now decode generically what is present.
    evidence_val = value.get(4)
    if isinstance(evidence_val, cborlite.cormap) and evidence_val.get(8) is not None:
        out["kind"] = "evidence-input"
        out["evidence"] = decode_evidence_value(evidence_val, terms, symbols)
        out["additional_evidence"] = [decode_evidence_value(ev, terms, symbols) for ev in value.get(5, [])]
        if value.get(6) is not None:
            out["bindings"] = [(b[0], terms[b[1]]) for b in value.get(6)]
        if value.get(7) is not None:
            out["regions"] = [region_of(r) for r in value.get(7)]
        if value.get(8) is not None:
            out["postcondition"] = [(b[0], terms[b[1]]) for b in value.get(8)]
        if value.get(9) is not None:
            out["output_base"] = terms[value.get(9)]
        if value.get(10) is not None:
            out["memory_postcondition"] = [
                (terms[f[0]], terms[f[1]], terms[f[2]]) for f in value.get(10)
            ]
        if value.get(11) is not None:
            out["callees"] = [(c[0], decode_evidence_value(c[1], terms, symbols)) for c in value.get(11)]
        return out
    raise ValueError("unsupported document shape — extend decode_document")


def decode_contract(value, terms, symbols):
    out = {"kind": "contract", "version": value.get(1), "entry": symbols[value.get(2)]}
    out["abi"] = [(b[0], terms[b[1]]) for b in value.get(5, [])]
    domain = value.get(6)
    if domain is not None:
        out["length_domain"] = {
            "min_len": domain.get(1),
            "max_len": domain.get(2),
            "len_step": domain.get(3),
            "length": terms[domain.get(4)],
        }
    out["regions"] = [
        {
            "memory": symbols[r.get(1)],
            "base": terms[r.get(2)],
            "length": terms[r.get(3)],
            "readable": r.get(4),
            "writable": r.get(5),
            "initialized": r.get(6),
        }
        for r in value.get(7, [])
    ]
    out["output_base"] = terms[value.get(8)]
    if value.get(9) is not None:
        out["output_bytes"] = [(b[0], terms[b[1]]) for b in value.get(9)]
    out["output_prefixes"] = [(terms[f[0]], terms[f[1]], terms[f[2]]) for f in value.get(10, [])]
    if value.get(11) is not None:
        out["output_maps"] = [
            (terms[f[0]], terms[f[1]], symbols[f[2]], terms[f[3]]) for f in value.get(11)
        ]
    if value.get(12) is not None:
        out["register_results"] = [(b[0], terms[b[1]]) for b in value.get(12)]
    return out


def decode_certificate(value, terms, symbols):
    out = {
        "kind": "certificate",
        "version": value.get(1),
        "artifact_sha256": value.get(2),
        "contract_sha256": value.get(3),
        "model_sha256": value.get(4),
        "entry": symbols[value.get(5)],
    }
    out["evidence"] = decode_evidence_value(value.get(8), terms, symbols)
    out["additional_evidence"] = [decode_evidence_value(ev, terms, symbols) for ev in value.get(9, [])]
    composition = value.get(10)
    if composition is not None:
        callees = []
        for c in composition.get(2, []):
            callees.append(
                {
                    "entry": c.get(1),
                    "span": tuple(c.get(2)),
                    "certificate": c.get(3),
                    "contract": c.get(4),
                }
            )
        out["composition"] = {"entry_span": tuple(composition.get(1)), "callees": callees}
    return out


def decode_any(data):
    """Discriminated decode: certificate / contract / evidence-input."""
    value = cborlite.loads(data)
    if not isinstance(value, cborlite.cormap):
        raise ValueError("document is not a map")
    key2 = value.get(2)
    if isinstance(key2, bytes):
        symbols = value.get(6)
        nodes = value.get(7)
        terms = reconstruct_nodes(symbols, nodes)
        return decode_certificate(value, terms, symbols)
    if isinstance(key2, int):
        symbols = value.get(3)
        nodes = value.get(4)
        terms = reconstruct_nodes(symbols, nodes)
        return decode_contract(value, terms, symbols)
    return decode_document(data)


def render_term(term):
    """Compact human-readable rendering of a nested-tuple term."""
    tag = term[0]
    if tag == "natlit":
        return str(term[1])
    if tag == "bvlit":
        return f"{term[1]}:{term[2]}"
    if tag == "var":
        return f"{term[1]}:{term[2]}"
    if tag in ("natadd", "natsub", "bvadd", "bvsub", "bvxor", "bvand", "bvult", "bvule"):
        infix = {
            "natadd": "+",
            "natsub": "-",
            "bvadd": "+32",
            "bvsub": "-32",
            "bvxor": "^",
            "bvand": "&",
            "bvult": "ult",
            "bvule": "ule",
        }[tag]
        return f"({render_term(term[1])} {infix} {render_term(term[2])})"
    if tag == "bvselect":
        return f"select({render_term(term[1])}, {render_term(term[2])}, {render_term(term[3])})"
    if tag == "fold":
        return (
            f"fold({term[1]}/{term[2]}, {render_term(term[3])}, {render_term(term[4])}, "
            f"{render_term(term[5])}, {term[6]}/{term[7]}, {render_term(term[8])})"
        )
    return f"{tag}(" + ", ".join(
        render_term(p) if isinstance(p, tuple) else str(p) for p in term[1:]
    ) + ")"


def ops_in(term, acc=None):
    """The set of operation tags occurring anywhere in a term tree."""
    if acc is None:
        acc = set()
    if not isinstance(term, tuple):
        return acc
    acc.add(term[0])
    for part in term[1:]:
        if isinstance(part, tuple):
            ops_in(part, acc)
    return acc


def map_term(term, fn):
    """Structural map: rebuild a term applying fn bottom-up.  fn receives
    each rebuilt tuple and returns its replacement."""
    rebuilt = []
    for part in term[1:]:
        rebuilt.append(map_term(part, fn) if isinstance(part, tuple) else part)
    return fn(tuple([term[0]] + rebuilt))


def map_evidence(evidence, fn):
    """Apply a structural term map to every term in one evidence bundle —
    the exact analogue of the recursive JSON mutation the harnesses used
    in the wire-format era."""

    def mt(t):
        return map_term(t, fn)

    evidence["bounds"] = [(op, mt(a), mt(b)) for op, a, b in evidence.get("bounds", [])]
    for key in ("nats", "bvs"):
        evidence[key] = [(r, mt(t)) for r, t in evidence.get(key, [])]
    evidence["memory"] = [(mt(d), mt(s), mt(l)) for d, s, l in evidence.get("memory", [])]
    evidence["maps"] = [(mt(d), mt(l), v, mt(e)) for d, l, v, e in evidence.get("maps", [])]
    evidence["measure"] = mt(evidence["measure"])
    op, a, b = evidence["measure_lower"]
    evidence["measure_lower"] = (op, mt(a), mt(b))
    return evidence


def map_doc(doc, fn):
    """Apply a structural term map to every term anywhere in an evidence
    input document, including additional evidence and callees."""
    map_evidence(doc["evidence"], fn)
    for ev in doc.get("additional_evidence", []):
        map_evidence(ev, fn)
    for _name, ev in doc.get("callees", []):
        map_evidence(ev, fn)
    return doc
