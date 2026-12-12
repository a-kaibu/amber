//! Deterministic CBOR (RFC 8949 §4.2.1) encoding and strict decoding.
//!
//! This module is deliberately small and dependency-free: the certificate
//! format's byte-identity guarantees rest on exactly the rules implemented
//! here, so the codec itself is part of the trusted base and must stay
//! auditable.  The encoder emits only canonical bytes — shortest-form
//! integers, definite lengths, map keys in the bytewise lexicographic
//! order of their encodings — and the decoder rejects everything else,
//! so a byte string is the encoding of AT MOST ONE value.  Floats,
//! indefinite lengths, tags, simple values beyond false/true/null, and
//! non-shortest integers are not implemented at all: the certificate
//! family does not use them, and rejecting the entire remaining value
//! space is what keeps the canonical form total.
//!
//! The negative-integer major type is representationally complete but
//! unused by the certificate schema; it round-trips here for the codec's
//! own correctness.

/// A CBOR data item in the certificate family's value space.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    /// Unsigned integer, major type 0.
    Uint(u64),
    /// Negative integer -1-n, major type 1.
    Nint(u64),
    /// Byte string, major type 2, definite length.
    Bytes(Vec<u8>),
    /// UTF-8 text string, major type 3, definite length.
    Text(String),
    /// Array, major type 4, definite length.
    Array(Vec<Value>),
    /// Map, major type 5, definite length.  Construction order is
    /// irrelevant: the encoder sorts entries canonically.
    Map(Vec<(Value, Value)>),
    /// false / true, major type 7 simple values 20/21.
    Bool(bool),
    /// null, major type 7 simple value 22.
    Null,
}

impl Value {
    pub fn uint(value: u64) -> Value {
        Value::Uint(value)
    }
    pub fn bytes(data: impl Into<Vec<u8>>) -> Value {
        Value::Bytes(data.into())
    }
    pub fn text(data: impl Into<String>) -> Value {
        Value::Text(data.into())
    }
    pub fn array(items: Vec<Value>) -> Value {
        Value::Array(items)
    }
    pub fn map(entries: Vec<(Value, Value)>) -> Value {
        Value::Map(entries)
    }

    pub fn as_uint(&self) -> Option<u64> {
        match self {
            Value::Uint(v) => Some(*v),
            _ => None,
        }
    }
    pub fn as_bytes(&self) -> Option<&[u8]> {
        match self {
            Value::Bytes(data) => Some(data),
            _ => None,
        }
    }
    pub fn as_text(&self) -> Option<&str> {
        match self {
            Value::Text(data) => Some(data),
            _ => None,
        }
    }
    pub fn as_array(&self) -> Option<&[Value]> {
        match self {
            Value::Array(items) => Some(items),
            _ => None,
        }
    }
    pub fn as_map(&self) -> Option<&[(Value, Value)]> {
        match self {
            Value::Map(entries) => Some(entries),
            _ => None,
        }
    }
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Bool(v) => Some(*v),
            _ => None,
        }
    }

    /// Look up an integer key in a map value.
    pub fn get(&self, key: u64) -> Option<&Value> {
        let entries = self.as_map()?;
        entries
            .iter()
            .find(|(k, _)| matches!(k, Value::Uint(v) if *v == key))
            .map(|(_, v)| v)
    }
}

fn encode_head(major: u8, argument: u64, out: &mut Vec<u8>) {
    let base = major << 5;
    if argument < 24 {
        out.push(base | argument as u8);
    } else if argument <= u8::MAX as u64 {
        out.push(base | 24);
        out.push(argument as u8);
    } else if argument <= u16::MAX as u64 {
        out.push(base | 25);
        out.extend_from_slice(&(argument as u16).to_be_bytes());
    } else if argument <= u32::MAX as u64 {
        out.push(base | 26);
        out.extend_from_slice(&(argument as u32).to_be_bytes());
    } else {
        out.push(base | 27);
        out.extend_from_slice(&argument.to_be_bytes());
    }
}

/// Encode a value in deterministic form: shortest-form integers,
/// definite lengths, map keys sorted in the bytewise lexicographic order
/// of their encoded forms with duplicates rejected — a duplicate key
/// could never be produced by a conforming decoder, so it is an error
/// here rather than silently encoded.
pub fn encode(value: &Value) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    encode_into(value, &mut out)?;
    Ok(out)
}

fn encode_into(value: &Value, out: &mut Vec<u8>) -> Result<(), String> {
    match value {
        Value::Uint(v) => encode_head(0, *v, out),
        Value::Nint(v) => encode_head(1, *v, out),
        Value::Bytes(data) => {
            encode_head(2, data.len() as u64, out);
            out.extend_from_slice(data);
        }
        Value::Text(data) => {
            encode_head(3, data.len() as u64, out);
            out.extend_from_slice(data.as_bytes());
        }
        Value::Array(items) => {
            encode_head(4, items.len() as u64, out);
            for item in items {
                encode_into(item, out)?;
            }
        }
        Value::Map(entries) => {
            let mut encoded: Vec<(Vec<u8>, Vec<u8>)> = Vec::with_capacity(entries.len());
            for (key, item) in entries {
                encoded.push((encode(key)?, encode(item)?));
            }
            encoded.sort_by(|a, b| a.0.cmp(&b.0));
            for pair in encoded.windows(2) {
                if pair[0].0 == pair[1].0 {
                    return Err("duplicate map key cannot be encoded deterministically".into());
                }
            }
            encode_head(5, encoded.len() as u64, out);
            for (key, item) in encoded {
                out.extend_from_slice(&key);
                out.extend_from_slice(&item);
            }
        }
        Value::Bool(false) => out.push(0xf4),
        Value::Bool(true) => out.push(0xf5),
        Value::Null => out.push(0xf6),
    }
    Ok(())
}

/// Decode exactly one data item, strictly: non-shortest integers,
/// indefinite lengths, unsorted or duplicate keys, floats, tags, simple
/// values outside false/true/null, break stop codes, malformed UTF-8,
/// and trailing bytes are all rejected.  Total-input decoding — the
/// certificate family never streams.
pub fn decode(bytes: &[u8]) -> Result<Value, String> {
    let mut cursor = Cursor { bytes, at: 0 };
    let value = decode_value(&mut cursor, 0)?;
    if cursor.at != bytes.len() {
        return Err(format!(
            "trailing {} bytes after the data item",
            bytes.len() - cursor.at
        ));
    }
    Ok(value)
}

struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

/// Depth bound on nested arrays/maps — decoding is recursive and hostile
/// input must not be able to overflow the stack.  The certificate schema
/// nests at most six deep (document map → evidence → fact arrays) because
/// the term DAG is flat arrays of indices; the bound is generous headroom
/// and keeps worst-case recursion small even on thin threads in debug
/// builds.
const MAX_DEPTH: usize = 64;

impl<'a> Cursor<'a> {
    fn byte(&mut self) -> Result<u8, String> {
        let b = *self.bytes.get(self.at).ok_or("unexpected end of input")?;
        self.at += 1;
        Ok(b)
    }
    fn take(&mut self, count: usize) -> Result<&'a [u8], String> {
        if self.bytes.len() - self.at < count {
            return Err("unexpected end of input".into());
        }
        let slice = &self.bytes[self.at..self.at + count];
        self.at += count;
        Ok(slice)
    }
    /// Read the argument of a head, enforcing shortest form: the
    /// canonical encoding never uses a wider representation than needed.
    fn head_argument(&mut self, info: u8) -> Result<u64, String> {
        match info {
            0..=23 => Ok(info as u64),
            24 => {
                let v = self.byte()? as u64;
                if v < 24 {
                    return Err("non-shortest-form integer (one byte)".into());
                }
                Ok(v)
            }
            25 => {
                let bytes = self.take(2)?;
                let v = u16::from_be_bytes([bytes[0], bytes[1]]) as u64;
                if v <= u8::MAX as u64 {
                    return Err("non-shortest-form integer (two bytes)".into());
                }
                Ok(v)
            }
            26 => {
                let bytes = self.take(4)?;
                let v = u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) as u64;
                if v <= u16::MAX as u64 {
                    return Err("non-shortest-form integer (four bytes)".into());
                }
                Ok(v)
            }
            27 => {
                let bytes = self.take(8)?;
                let v = u64::from_be_bytes([
                    bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
                ]);
                if v <= u32::MAX as u64 {
                    return Err("non-shortest-form integer (eight bytes)".into());
                }
                Ok(v)
            }
            28..=30 => Err("reserved additional information".into()),
            31 => Err("indefinite length is not deterministic".into()),
            other => unreachable!("additional information {other}"),
        }
    }
}

fn decode_value(cursor: &mut Cursor, depth: usize) -> Result<Value, String> {
    if depth >= MAX_DEPTH {
        return Err("nesting exceeds the depth bound".into());
    }
    let head = cursor.byte()?;
    let major = head >> 5;
    let info = head & 0x1f;
    match major {
        0 => Ok(Value::Uint(cursor.head_argument(info)?)),
        1 => Ok(Value::Nint(cursor.head_argument(info)?)),
        2 => {
            let len = cursor.head_argument(info)? as usize;
            Ok(Value::Bytes(cursor.take(len)?.to_vec()))
        }
        3 => {
            let len = cursor.head_argument(info)? as usize;
            let bytes = cursor.take(len)?;
            let text = std::str::from_utf8(bytes)
                .map_err(|_| "malformed UTF-8 in text string".to_string())?;
            Ok(Value::Text(text.to_string()))
        }
        4 => {
            let len = cursor.head_argument(info)? as usize;
            let mut items = Vec::with_capacity(len.min(4096));
            for _ in 0..len {
                items.push(decode_value(cursor, depth + 1)?);
            }
            Ok(Value::Array(items))
        }
        5 => {
            let len = cursor.head_argument(info)? as usize;
            let mut entries: Vec<(Value, Value)> = Vec::with_capacity(len.min(4096));
            let mut previous_key: Option<Vec<u8>> = None;
            for _ in 0..len {
                // Keys are decoded as values but compared by their exact
                // encoded bytes — the strictest form of the ordering rule.
                let key_start = cursor.at;
                let key = decode_value(cursor, depth + 1)?;
                let key_bytes = cursor.bytes[key_start..cursor.at].to_vec();
                if let Some(previous) = &previous_key {
                    if key_bytes.as_slice() <= previous.as_slice() {
                        return Err("map keys are not in canonical sorted order".into());
                    }
                }
                previous_key = Some(key_bytes);
                let value = decode_value(cursor, depth + 1)?;
                entries.push((key, value));
            }
            Ok(Value::Map(entries))
        }
        6 => Err("tags are not part of the certificate encoding".into()),
        7 => match info {
            20 => Ok(Value::Bool(false)),
            21 => Ok(Value::Bool(true)),
            22 => Ok(Value::Null),
            24 => Err("extended simple values are not part of the encoding".into()),
            25..=27 => Err("floats are not part of the certificate encoding".into()),
            31 => Err("break stop code outside indefinite-length item".into()),
            _ => Err("unassigned simple value".into()),
        },
        other => unreachable!("major type {other}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(bytes: &str) -> Vec<u8> {
        let clean: String = bytes.chars().filter(|c| !c.is_whitespace()).collect();
        (0..clean.len() / 2)
            .map(|i| u8::from_str_radix(&clean[2 * i..2 * i + 2], 16).expect("hex"))
            .collect()
    }

    /// RFC 8949 Appendix A reference vectors, encode direction.
    #[test]
    fn rfc8949_appendix_a_encode() {
        let cases: &[(Value, &str)] = &[
            (Value::Uint(0), "00"),
            (Value::Uint(1), "01"),
            (Value::Uint(10), "0a"),
            (Value::Uint(23), "17"),
            (Value::Uint(24), "1818"),
            (Value::Uint(25), "1819"),
            (Value::Uint(100), "1864"),
            (Value::Uint(1000), "1903e8"),
            (Value::Uint(1000000), "1a000f4240"),
            (Value::Uint(1000000000000), "1b000000e8d4a51000"),
            (Value::Uint(u64::MAX), "1bffffffffffffffff"),
            (Value::Nint(0), "20"),
            (Value::Nint(9), "29"),
            (Value::Nint(99), "3863"),
            (Value::Nint(999), "3903e7"),
            (Value::Bytes(vec![]), "40"),
            (Value::Bytes(vec![1, 2, 3, 4]), "4401020304"),
            (Value::Text(String::new()), "60"),
            (Value::Text("a".into()), "6161"),
            (Value::Text("IETF".into()), "6449455446"),
            (Value::Array(vec![]), "80"),
            (
                Value::Array(vec![Value::Uint(1), Value::Uint(2), Value::Uint(3)]),
                "83010203",
            ),
            (Value::Map(vec![]), "a0"),
            (Value::Bool(false), "f4"),
            (Value::Bool(true), "f5"),
            (Value::Null, "f6"),
        ];
        for (value, expected) in cases {
            assert_eq!(
                encode(value).expect("encode"),
                hex(expected),
                "encoding {value:?}"
            );
        }
    }

    /// Nested vector: [1, [2, 3], [4, 5]] and the {"a":1,"b":[2,3]} map,
    /// both from Appendix A.
    #[test]
    fn rfc8949_nested_vectors() {
        let nested = Value::Array(vec![
            Value::Uint(1),
            Value::Array(vec![Value::Uint(2), Value::Uint(3)]),
            Value::Array(vec![Value::Uint(4), Value::Uint(5)]),
        ]);
        assert_eq!(encode(&nested).expect("encode"), hex("8301820203820405"));
        let map = Value::Map(vec![
            (Value::Text("a".into()), Value::Uint(1)),
            (
                Value::Text("b".into()),
                Value::Array(vec![Value::Uint(2), Value::Uint(3)]),
            ),
        ]);
        assert_eq!(encode(&map).expect("encode"), hex("a26161016162820203"));
    }

    /// Round-trip over the reference vectors: decode(encode(v)) == v.
    #[test]
    fn roundtrip() {
        let values = vec![
            Value::Uint(0),
            Value::Uint(23),
            Value::Uint(24),
            Value::Uint(255),
            Value::Uint(256),
            Value::Uint(65535),
            Value::Uint(65536),
            Value::Uint(u32::MAX as u64),
            Value::Uint(u32::MAX as u64 + 1),
            Value::Uint(u64::MAX),
            Value::Nint(0),
            Value::Nint(u64::MAX),
            Value::Bytes(vec![0u8; 300]),
            Value::Text("証明書".into()),
            Value::Array(vec![
                Value::Map(vec![(Value::Uint(1), Value::Bool(true))]),
                Value::Null,
            ]),
        ];
        for value in values {
            let encoded = encode(&value).expect("encode");
            assert_eq!(decode(&encoded).expect("decode"), value);
        }
    }

    /// Map keys are sorted canonically at encode time regardless of
    /// construction order — integer keys in this schema are numeric,
    /// which coincides with bytewise order for shortest-form encodings.
    #[test]
    fn map_keys_sorted_bytewise() {
        let map = Value::Map(vec![
            (Value::Uint(10), Value::Null),
            (Value::Uint(1), Value::Null),
            (Value::Text("a".into()), Value::Null),
            (Value::Uint(1000), Value::Null),
        ]);
        let encoded = encode(&map).expect("encode");
        // Head: map of 4.  Then keys in encoded order: 01, 0a,
        // 19 03 e8 (1000), 61 61 ("a") — 0x01 < 0x0a < 0x19 < 0x61.
        assert_eq!(encoded, hex("a4 01 f6 0a f6 1903e8 f6 6161 f6"));
    }

    #[test]
    fn decode_rejects_non_canonical() {
        // Non-shortest integer: 24 encoded in two bytes.
        assert!(decode(&hex("1818")).is_ok());
        assert!(decode(&hex("1800")).is_err());
        // Indefinite-length array.
        assert!(decode(&hex("9fff")).is_err());
        // Unsorted map keys: {10: null, 1: null}.
        assert!(decode(&hex("a20af601f6")).is_err());
        // Duplicate keys hit the same ordering rejection.
        assert!(decode(&hex("a201f601f6")).is_err());
        // Trailing bytes.
        assert!(decode(&hex("0102")).is_err());
        // Tag.
        assert!(decode(&hex("c000")).is_err());
        // Float.
        assert!(decode(&hex("fa47c35000")).is_err());
        // Break.
        assert!(decode(&hex("ff")).is_err());
    }

    #[test]
    fn duplicate_key_is_an_encode_error() {
        let map = Value::Map(vec![
            (Value::Uint(1), Value::Null),
            (Value::Uint(1), Value::Bool(true)),
        ]);
        assert!(encode(&map).is_err());
    }

    /// Depth-bound: nesting past the bound is rejected before the
    /// decoder's recursion can threaten the stack.  The bytes are built
    /// directly — array-of-one heads then a zero — so the test itself
    /// never holds the deep value.
    #[test]
    fn depth_bound() {
        let mut bytes = vec![0x81u8; MAX_DEPTH + 8];
        bytes.push(0x00);
        assert!(decode(&bytes).is_err());
        // Just under the bound decodes.
        let mut shallow = vec![0x81u8; MAX_DEPTH - 2];
        shallow.push(0x00);
        assert!(decode(&shallow).is_ok());
    }
}
