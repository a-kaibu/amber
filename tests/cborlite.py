"""Minimal deterministic-CBOR codec for the Amber certificate family.

Mirrors src/cbor.rs exactly: shortest-form integers, definite lengths,
map keys sorted bytewise-lexicographically, no floats/tags/indefinite
lengths.  Harnesses use this to inspect and mutate certificate-family
documents in negative tests.  Values are plain Python structures:

    int          -> unsigned integer (non-negative only)
    bytes        -> byte string
    str          -> text string
    list         -> array
    dict-in-map  -> use the `cormap` helper: a list of (key, value) pairs
    bool/null    -> True/False/None

Maps are represented as lists of pairs (NOT dicts) so ordering and
duplicate detection are explicit.
"""


def dumps(value):
    out = bytearray()
    _encode(value, out)
    return bytes(out)


def _head(major, argument, out):
    base = major << 5
    if argument < 24:
        out.append(base | argument)
    elif argument <= 0xFF:
        out += bytes((base | 24, argument))
    elif argument <= 0xFFFF:
        out.append(base | 25)
        out += argument.to_bytes(2, "big")
    elif argument <= 0xFFFFFFFF:
        out.append(base | 26)
        out += argument.to_bytes(4, "big")
    else:
        assert argument <= 0xFFFFFFFFFFFFFFFF
        out.append(base | 27)
        out += argument.to_bytes(8, "big")


def _encode(value, out):
    if value is True:
        out.append(0xF5)
    elif value is False:
        out.append(0xF4)
    elif value is None:
        out.append(0xF6)
    elif isinstance(value, int):
        assert value >= 0, "negative integers are outside the certificate vocabulary"
        _head(0, value, out)
    elif isinstance(value, bytes):
        _head(2, len(value), out)
        out += value
    elif isinstance(value, str):
        data = value.encode("utf-8")
        _head(3, len(data), out)
        out += data
    elif isinstance(value, list):
        # A bare list is an array; a `cormap` is a map.
        _head(4, len(value), out)
        for item in value:
            _encode(item, out)
    elif isinstance(value, cormap):
        encoded = sorted(((dumps(k), dumps(v)) for k, v in value.pairs), key=lambda p: p[0])
        keys = [k for k, _ in encoded]
        assert len(set(keys)) == len(keys), "duplicate map key is not encodable"
        _head(5, len(encoded), out)
        for key, item in encoded:
            out += key
            out += item
    else:
        raise TypeError(f"cannot encode {type(value)}")


class cormap:
    """A CBOR map as an explicit list of pairs — ordering canonicalized at encode."""

    def __init__(self, pairs):
        self.pairs = list(pairs)

    def __eq__(self, other):
        return isinstance(other, cormap) and self.pairs == other.pairs

    def get(self, key, default=None):
        for k, v in self.pairs:
            if k == key:
                return v
        return default

    def __repr__(self):
        return f"cormap({self.pairs!r})"


def loads(data):
    value, at = _decode(bytes(data), 0, 0)
    if at != len(data):
        raise ValueError(f"trailing {len(data) - at} bytes after the data item")
    return value


def _decode(data, at, depth):
    if depth >= 64:
        raise ValueError("nesting exceeds the depth bound")
    if at >= len(data):
        raise ValueError("unexpected end of input")
    head = data[at]
    at += 1
    major, info = head >> 5, head & 0x1F

    def argument():
        nonlocal at
        if info < 24:
            return info
        width = {24: 1, 25: 2, 26: 4, 27: 8}.get(info)
        if width is None:
            raise ValueError("indefinite length or reserved additional information")
        if at + width > len(data):
            raise ValueError("unexpected end of input")
        value = int.from_bytes(data[at : at + width], "big")
        at += width
        shortest = {1: 24, 2: 0x100, 4: 0x10000, 8: 0x100000000}[width]
        if value < shortest:
            raise ValueError("non-shortest-form integer")
        return value

    if major == 0:
        return argument(), at
    if major == 1:
        raise ValueError("negative integers are outside the certificate vocabulary")
    if major == 2:
        length = argument()
        if at + length > len(data):
            raise ValueError("unexpected end of input")
        return data[at : at + length], at + length
    if major == 3:
        length = argument()
        if at + length > len(data):
            raise ValueError("unexpected end of input")
        return data[at : at + length].decode("utf-8"), at + length
    if major == 4:
        length = argument()
        items = []
        for _ in range(length):
            item, at = _decode(data, at, depth + 1)
            items.append(item)
        return items, at
    if major == 5:
        length = argument()
        pairs = []
        previous_key = None
        for _ in range(length):
            key_start = at
            key, at = _decode(data, at, depth + 1)
            key_bytes = data[key_start:at]
            if previous_key is not None and key_bytes <= previous_key:
                raise ValueError("map keys are not in canonical sorted order")
            previous_key = key_bytes
            item, at = _decode(data, at, depth + 1)
            pairs.append((key, item))
        return cormap(pairs), at
    if major == 6:
        raise ValueError("tags are not part of the certificate encoding")
    if info == 20:
        return False, at
    if info == 21:
        return True, at
    if info == 22:
        return None, at
    raise ValueError("unsupported simple value or float")


# ---------------------------------------------------------------------------
# JSON rendering for debugging — terms stay in table form.
# ---------------------------------------------------------------------------


def render(value):
    """Render a CBOR value as JSON-compatible python data for inspection."""
    if isinstance(value, cormap):
        return {str(render(k)): render(v) for k, v in value.pairs}
    if isinstance(value, list):
        return [render(item) for item in value]
    if isinstance(value, bytes):
        return {"hex": value.hex()}
    return value
