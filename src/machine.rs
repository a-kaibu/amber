use crate::{
    bits::{BitByte, BitWord, Bv},
    common::*,
    evidence::Input,
    native::{self, Reg},
    wasi::{Errno, HostEvent, HostImport, Termination, WasiOutcome},
    wasm,
};
use serde::{Deserialize, Serialize, ser::SerializeStruct};
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;

/// Variable of a width-64 affine word expression. The two machine inputs of
/// the current profile are the only variables in use today; the encoding is
/// an ordered enumeration so further variables can be added without changing
/// the canonical shape.
#[derive(Debug, Clone, Copy, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WordVariable {
    A,
    B,
}

/// Affine expression over 64-bit machine words: `constant plus the sum of coefficient*variable terms`
/// with wrapping arithmetic modulo 2^64. The representation is canonical:
/// terms are sorted by variable with at most one term per variable and zero
/// coefficients removed, so semantic equality is structural equality and the
/// serialization is deterministic proof data.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct Word {
    constant: u64,
    terms: Vec<(WordVariable, u64)>,
}

#[derive(Serialize)]
struct WordWire<'a> {
    width: u8,
    constant: u64,
    terms: &'a [(WordVariable, u64)],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OwnedWordWire {
    width: u8,
    constant: u64,
    terms: Vec<(WordVariable, u64)>,
}

impl Serialize for Word {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        WordWire {
            width: 64,
            constant: self.constant,
            terms: &self.terms,
        }
        .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Word {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let wire = OwnedWordWire::deserialize(deserializer)?;
        if wire.width != 64 {
            return Err(serde::de::Error::custom(
                "affine word expression width must be 64",
            ));
        }
        Ok(Self::new(wire.constant, wire.terms))
    }
}

impl Word {
    /// Canonicalizes raw terms: sorts by variable, merges duplicates with
    /// wrapping coefficient arithmetic and removes zero coefficients.
    fn new(constant: u64, terms: Vec<(WordVariable, u64)>) -> Self {
        let mut merged = BTreeMap::<WordVariable, u64>::new();
        for (variable, coefficient) in terms {
            let entry = merged.entry(variable).or_insert(0);
            *entry = entry.wrapping_add(coefficient);
        }
        Self {
            constant,
            terms: merged
                .into_iter()
                .filter(|(_, coefficient)| *coefficient != 0)
                .collect(),
        }
    }
    pub fn variable(variable: WordVariable) -> Self {
        Self::new(0, vec![(variable, 1)])
    }
    pub fn a() -> Self {
        Self::variable(WordVariable::A)
    }
    pub fn b() -> Self {
        Self::variable(WordVariable::B)
    }
    pub fn sum() -> Self {
        Self::new(0, vec![(WordVariable::A, 1), (WordVariable::B, 1)])
    }
    pub fn literal(n: u64) -> Self {
        Self::new(n, Vec::new())
    }
    pub fn constant(&self) -> Option<u64> {
        self.terms.is_empty().then_some(self.constant)
    }
    pub fn is_zero(&self) -> bool {
        self.constant == 0 && self.terms.is_empty()
    }
    /// Width-64 wrapping addition or subtraction of affine expressions. The
    /// mask models narrower machine arithmetic: it is applied to the combined
    /// constant and to each combined coefficient exactly once, as before.
    pub fn combine(&self, rhs: &Self, subtract: bool, mask: u64) -> Self {
        let mut merged = BTreeMap::<WordVariable, u64>::new();
        for (variable, coefficient) in self.terms.iter().copied() {
            merged.insert(variable, coefficient);
        }
        for (variable, coefficient) in rhs.terms.iter().copied() {
            let entry = merged.entry(variable).or_insert(0);
            *entry = if subtract {
                entry.wrapping_sub(coefficient)
            } else {
                entry.wrapping_add(coefficient)
            };
        }
        let constant = if subtract {
            self.constant.wrapping_sub(rhs.constant)
        } else {
            self.constant.wrapping_add(rhs.constant)
        };
        Self {
            constant: constant & mask,
            terms: merged
                .into_iter()
                .map(|(variable, coefficient)| (variable, coefficient & mask))
                .filter(|(_, coefficient)| *coefficient != 0)
                .collect(),
        }
    }
    pub fn evaluate(&self, a: u64, b: u64) -> u64 {
        let input = |variable| match variable {
            WordVariable::A => a,
            WordVariable::B => b,
        };
        self.terms
            .iter()
            .fold(self.constant, |value, (variable, coefficient)| {
                value.wrapping_add(coefficient.wrapping_mul(input(*variable)))
            })
    }
}

#[derive(Debug, Clone, Copy, Eq, PartialEq, Ord, PartialOrd, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Region {
    Input,
    Previous,
    Output,
    /// Scratch arena memory inside one function execution: read-write,
    /// uninitialized at entry, never a symbolic atom bank.  The variant
    /// exists only as a memory-access classification inside the machine -
    /// atoms never carry it, because scratch bytes are always concrete
    /// artifact-written values rather than region inputs.
    Scratch,
}

#[derive(Debug, Clone, Copy, Eq, PartialEq, Ord, PartialOrd, Hash, Serialize, Deserialize)]
pub struct Atom {
    pub region: Region,
    pub index: usize,
}

/// Affine expression over byte-memory atoms: `constant plus the sum of coefficient*atom terms`
/// with wrapping arithmetic modulo 2^8. The representation is canonical and
/// extensible: terms are sorted by atom with at most one term per atom, zero
/// coefficients are removed and there is no fixed bound on the number of
/// distinct atoms, so semantic equality is structural equality.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct Byte {
    constant: u8,
    terms: Vec<(Atom, u8)>,
}

#[derive(Serialize)]
struct ByteWire<'a> {
    width: u8,
    constant: u8,
    terms: &'a [(Atom, u8)],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OwnedByteWire {
    width: u8,
    constant: u8,
    terms: Vec<(Atom, u8)>,
}

impl Serialize for Byte {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        ByteWire {
            width: 8,
            constant: self.constant,
            terms: &self.terms,
        }
        .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Byte {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let wire = OwnedByteWire::deserialize(deserializer)?;
        if wire.width != 8 {
            return Err(serde::de::Error::custom(
                "affine byte expression width must be 8",
            ));
        }
        Ok(Self::new(wire.constant, wire.terms))
    }
}

impl Byte {
    /// Canonicalizes raw terms: sorts by atom, merges duplicates with wrapping
    /// coefficient arithmetic modulo 2^8 and removes zero coefficients.
    fn new(constant: u8, terms: Vec<(Atom, u8)>) -> Self {
        let mut merged = BTreeMap::<Atom, u8>::new();
        for (atom, coefficient) in terms {
            let entry = merged.entry(atom).or_insert(0);
            *entry = entry.wrapping_add(coefficient);
        }
        Self {
            constant,
            terms: merged
                .into_iter()
                .filter(|(_, coefficient)| *coefficient != 0)
                .collect(),
        }
    }

    pub fn from_region(region: Region, index: usize) -> Self {
        Self::new(0, vec![(Atom { region, index }, 1)])
    }

    pub fn literal(constant: u8) -> Self {
        Self::new(constant, Vec::new())
    }

    /// The distinct memory atoms this expression depends on, in canonical order.
    pub fn atoms(&self) -> impl Iterator<Item = Atom> + '_ {
        self.terms.iter().map(|(atom, _)| *atom)
    }

    /// Width-8 wrapping addition or subtraction of affine byte expressions.
    /// The number of distinct atoms in the result is not bounded.
    pub fn combine(&self, other: &Self, subtract: bool) -> Self {
        let mut merged = BTreeMap::<Atom, u8>::new();
        for (atom, coefficient) in self.terms.iter().copied() {
            merged.insert(atom, coefficient);
        }
        for (atom, coefficient) in other.terms.iter().copied() {
            let entry = merged.entry(atom).or_insert(0);
            *entry = if subtract {
                entry.wrapping_sub(coefficient)
            } else {
                entry.wrapping_add(coefficient)
            };
        }
        Self {
            constant: if subtract {
                self.constant.wrapping_sub(other.constant)
            } else {
                self.constant.wrapping_add(other.constant)
            },
            terms: merged
                .into_iter()
                .filter(|(_, coefficient)| *coefficient != 0)
                .collect(),
        }
    }

    pub fn eval(&self, input: &[u8], previous: &[u8], output: &[u8]) -> Option<u8> {
        let mut value = self.constant;
        for (atom, coefficient) in self.terms.iter().copied() {
            let bank = match atom.region {
                Region::Input => input,
                Region::Previous => previous,
                Region::Output => output,
                Region::Scratch => return None,
            };
            value = value.wrapping_add(bank.get(atom.index)?.wrapping_mul(coefficient));
        }
        Some(value)
    }
}

/// Physical output byte storage. Existing additive contracts use affine
/// arithmetic bytes; the CRC contract stores exact GF(2) bit lanes. Keeping
/// the representations distinct prevents silently treating modular addition
/// as bitwise XOR, while still sharing the same initialization and region
/// discipline.
#[derive(Debug, Clone)]
enum StoredByte {
    Affine(Byte),
    Bits(Box<BitByte>),
    BitVec(Box<Bv>),
}

fn bits_from_affine(byte: &Byte) -> Result<BitByte, &'static str> {
    if byte.terms.is_empty() {
        return Ok(BitByte::constant(byte.constant));
    }
    if byte.constant == 0
        && let [(atom, 1)] = byte.terms.as_slice()
    {
        return Ok(BitByte::atom_byte(atom.region, atom.index));
    }
    Err("general affine byte arithmetic is nonlinear at bit level and unsupported")
}

fn bv_from_affine(byte: &Byte) -> Result<Bv, &'static str> {
    if byte.terms.is_empty() {
        return Ok(Bv::const8(byte.constant));
    }
    if byte.constant == 0
        && let [(atom, 1)] = byte.terms.as_slice()
    {
        return Ok(Bv::atom8(atom.region, atom.index));
    }
    Err("general affine byte arithmetic is outside the nonlinear bitvector fragment")
}

impl StoredByte {
    fn affine(&self) -> Result<Byte, &'static str> {
        match self {
            Self::Affine(byte) => Ok(byte.clone()),
            Self::Bits(_) | Self::BitVec(_) => {
                Err("affine byte contract observes a non-affine bitvector")
            }
        }
    }

    fn bits(&self) -> Result<BitByte, &'static str> {
        match self {
            Self::Affine(byte) => bits_from_affine(byte),
            Self::Bits(bits) => Ok((**bits).clone()),
            Self::BitVec(_) => Err("GF(2) contract observes a nonlinear arithmetic bitvector"),
        }
    }

    fn bitvector(&self) -> Result<Bv, &'static str> {
        match self {
            Self::Affine(byte) => bv_from_affine(byte),
            Self::Bits(_) => Err("nonlinear arithmetic contract observes a GF(2) bitvector"),
            Self::BitVec(expression) => Ok((**expression).clone()),
        }
    }

    fn eval(&self, input: &[u8], previous: &[u8], output: &[u8]) -> Option<u8> {
        match self {
            Self::Affine(byte) => byte.eval(input, previous, output),
            Self::Bits(bits) => bits.eval(input, previous, output),
            Self::BitVec(expression) => expression
                .eval(input, previous, output)
                .map(|value| value as u8),
        }
    }

    fn concrete(&self) -> Option<u8> {
        match self {
            Self::Affine(byte) => byte.terms.is_empty().then_some(byte.constant),
            Self::Bits(bits) => bits.constant_value(),
            Self::BitVec(expression) => expression.constant_value().map(|value| value as u8),
        }
    }
}

#[derive(Debug, Clone)]
enum Value {
    Word(Word),
    Byte(Byte),
    /// Low-byte residue of wider arithmetic.  The residue is exact, but
    /// the upper machine bits are unknown and must never be zero-extended
    /// or otherwise observed as if the residue were the whole value.
    WideByte(Byte),
    BitByte(Box<BitByte>),
    Bits32(Box<BitWord>),
    BitVector(Box<Bv>),
    Pointer(Region, usize),
    Unspecified,
}

fn pointer_arithmetic_limit(role: Role, len: usize, scratch_len: usize) -> usize {
    if role.is_png_image_zlib()
        || role.is_png_image_filter1_zlib()
        || role.is_png_image_filter3_zlib()
        || role.is_png_image_filter2_rows2_zlib()
        || role.is_png_image_sub_up_rows2_zlib()
        || role.is_png_image_sub_avg_rows2_zlib()
        || role.is_png_image_up_paeth_rows2_zlib()
        || role.is_png_image_sub_paeth_rows2_zlib()
        || role.is_png_image_up_avg_rows2_zlib()
        || role.is_png_image_avg_paeth_rows2_zlib()
        || role.is_png_image_sub_sub_rows2_zlib()
        || role.is_png_image_paeth_paeth_rows2_zlib()
        || role.is_png_image_up_sub_rows2_zlib()
        || role.is_png_image_avg_sub_rows2_zlib()
        || role.is_png_image_avg_up_rows2_zlib()
        || role.is_png_image_paeth_sub_rows2_zlib()
        || role.is_png_image_paeth_up_rows2_zlib()
        || role.is_png_image_paeth_avg_rows2_zlib()
    {
        len.max(PNG_IMAGE_ZLIB_OUTPUT_BYTES)
    } else if role.is_png_zlib4() {
        len.max(PNG_ZLIB4_OUTPUT_BYTES)
    } else if role.is_png_zlib3() {
        len.max(PNG_ZLIB3_OUTPUT_BYTES)
    } else if role.is_png_zlib_split() {
        len.max(PNG_ZLIB_SPLIT_OUTPUT_BYTES)
    } else if role.is_png_zlib2() {
        len.max(PNG_ZLIB2_OUTPUT_BYTES)
    } else if role.is_png_zlib() {
        len.max(PNG_ZLIB_OUTPUT_BYTES)
    } else if role.is_png_idat() {
        len.max(PNG_IDAT_OUTPUT_BYTES)
    } else if role.is_zlib_stored() {
        len.max(ZLIB_STORED_OUTPUT_BYTES)
    } else if let Role::Custom(name) = role {
        crate::registry::entry(name)
            .map(|entry| {
                // The declared scratch arena sits immediately past the
                // input region: cursors into it are input-bank pointer
                // arithmetic, so the approved extent must reach it.  The
                // size is the caller's, resolved from the ROOT entry's
                // layout at execution start - a callee's own specification
                // legitimately declares no scratch of its own, and the
                // frame-keyed answer would fence its arena cursor off.
                len.max(entry.spec.write_prefix(len))
                    .max(len + entry.spec.input_slack + scratch_len)
            })
            .unwrap_or(len)
    } else {
        len
    }
}

const INVALID_VALUE: &str = "instruction observes an unmodeled or unspecified machine value";
const NONLINEAR_AND: &str =
    "bitwise AND of two input-dependent vectors is nonlinear and unsupported";

impl Value {
    fn number(n: u64) -> Self {
        Self::Word(Word::literal(n))
    }
    fn word(&self) -> Result<Word, &'static str> {
        match self {
            Self::Word(x) => Ok(x.clone()),
            Self::Byte(x) if x.terms.is_empty() => Ok(Word::literal(x.constant.into())),
            Self::BitByte(x) => x
                .constant_value()
                .map(|n| Word::literal(n.into()))
                .ok_or(INVALID_VALUE),
            Self::Bits32(x) => x
                .constant_value()
                .map(|n| Word::literal(n.into()))
                .ok_or(INVALID_VALUE),
            Self::BitVector(x) => x.constant_value().map(Word::literal).ok_or(INVALID_VALUE),
            _ => Err(INVALID_VALUE),
        }
    }
    fn constant(&self) -> Result<u64, &'static str> {
        self.word()?
            .constant()
            .ok_or("symbolic control or address arithmetic outside the current profile")
    }
    fn byte(&self) -> Result<Byte, &'static str> {
        match self {
            Self::Byte(x) | Self::WideByte(x) => Ok(x.clone()),
            Self::Word(x) => x
                .constant()
                .map(|n| Byte::literal(n as u8))
                .ok_or(INVALID_VALUE),
            Self::BitByte(x) => x.constant_value().map(Byte::literal).ok_or(INVALID_VALUE),
            Self::Bits32(x) => x
                .constant_value()
                .map(|n| Byte::literal(n as u8))
                .ok_or(INVALID_VALUE),
            Self::BitVector(x) => x
                .constant_value()
                .map(|n| Byte::literal(n as u8))
                .ok_or(INVALID_VALUE),
            _ => Err(INVALID_VALUE),
        }
    }

    fn stored_byte(&self) -> Result<StoredByte, &'static str> {
        match self {
            Self::BitByte(bits) => Ok(StoredByte::Bits(bits.clone())),
            Self::Bits32(word) => Ok(StoredByte::Bits(Box::new(word.low_byte()))),
            Self::BitVector(expression) => {
                let byte = if expression.width() == 8 {
                    (**expression).clone()
                } else if expression.width() == 64 {
                    expression
                        .trunc32()
                        .and_then(|narrowed| narrowed.trunc8())
                        .map_err(|_| "machine value is not a truncatable width-64 bitvector")?
                } else {
                    expression
                        .trunc8()
                        .map_err(|_| "machine value is not a truncatable width-32 bitvector")?
                };
                Ok(StoredByte::BitVec(Box::new(byte)))
            }
            _ => Ok(StoredByte::Affine(self.byte()?)),
        }
    }

    fn bits32(&self) -> Result<BitWord, &'static str> {
        match self {
            Self::Bits32(word) => Ok((**word).clone()),
            Self::BitByte(byte) => Ok(BitWord::from_byte(byte)),
            // A plain byte value denotes exactly those eight bits, so zero
            // extension is faithful.  A WideByte instead arises from
            // truncating 32-bit arithmetic to its low byte; its upper bits
            // are unknown rather than zero, so widening it would invent
            // bits the machine never proved.
            Self::Byte(byte) => Ok(BitWord::from_byte(&bits_from_affine(byte)?)),
            Self::Word(word) => word
                .constant()
                .map(|n| BitWord::constant(n as u32))
                .ok_or(INVALID_VALUE),
            _ => Err(INVALID_VALUE),
        }
    }

    /// Zero-extend an observed memory byte into the width-32 nonlinear
    /// arithmetic fragment. Only constants and single memory atoms convert;
    /// general affine sums remain outside this fragment rather than being
    /// confused with bitwise or arithmetic DAGs they do not denote.
    fn zero_extend_byte(&self) -> Result<Self, &'static str> {
        let byte = match self {
            Self::Byte(byte) => bv_from_affine(byte)?,
            // A WideByte is only the low residue of wider arithmetic.  Its
            // upper bits are unknown, so zero-extending the residue as if
            // they were zero would invent value information.
            Self::WideByte(_) => return Err(INVALID_VALUE),
            Self::BitVector(expression) if expression.width() == 8 => (**expression).clone(),
            Self::BitVector(expression) => {
                return Err(if expression.width() == 32 {
                    "machine value is already a width-32 bitvector"
                } else {
                    INVALID_VALUE
                });
            }
            Self::BitByte(bits) => {
                bv_from_affine(&Byte::literal(bits.constant_value().ok_or(INVALID_VALUE)?))?
            }
            _ => return Err(INVALID_VALUE),
        };
        Ok(Self::BitVector(Box::new(byte.zext32()?)))
    }

    fn bitvector32(&self) -> Result<Bv, &'static str> {
        match self {
            Self::BitVector(expression) if expression.width() == 32 => Ok((**expression).clone()),
            // Thirty-two-bit instructions architecturally consume the low
            // half of their register: a width-64 bitvector truncates here
            // exactly like the hardware, never approximated or refused.
            Self::BitVector(expression) if expression.width() == 64 => expression.trunc32(),
            Self::Word(word) => {
                let value = word.constant().ok_or(INVALID_VALUE)?;
                // Thirty-two-bit machine operations architecturally consume
                // the low half of their register: wrapping sixty-four-bit
                // arithmetic (such as an underflowing countdown) truncates
                // here rather than violating, exactly like the hardware.
                Ok(Bv::const32(value as u32))
            }
            Self::Byte(byte) if byte.terms.is_empty() => Ok(Bv::const32(u32::from(byte.constant))),
            Self::BitByte(byte) => byte
                .constant_value()
                .map(|value| Bv::const32(u32::from(value)))
                .ok_or(INVALID_VALUE),
            Self::Bits32(word) => word.constant_value().map(Bv::const32).ok_or(INVALID_VALUE),
            _ => Err(INVALID_VALUE),
        }
    }

    /// Lift a machine value into the width-64 nonlinear bitvector fragment.
    /// Width-32 and width-8 bitvectors zero-extend — faithful because
    /// x86-64 32-bit instructions architecturally zero the upper half of
    /// their register and byte loads zero-extend — and constants convert
    /// at full width, since 64-bit instructions consume the whole register
    /// rather than truncating like 32-bit ones do.
    fn bitvector64(&self) -> Result<Bv, &'static str> {
        match self {
            Self::BitVector(expression) => match expression.width() {
                64 => Ok((**expression).clone()),
                32 => expression.zext64(),
                8 => expression.zext32()?.zext64(),
                _ => Err(INVALID_VALUE),
            },
            Self::Word(word) => {
                let value = word.constant().ok_or(INVALID_VALUE)?;
                Ok(Bv::const64(value))
            }
            Self::Byte(byte) if byte.terms.is_empty() => Ok(Bv::const64(u64::from(byte.constant))),
            Self::BitByte(byte) => byte
                .constant_value()
                .map(|value| Bv::const64(u64::from(value)))
                .ok_or(INVALID_VALUE),
            Self::Bits32(word) => word
                .constant_value()
                .map(|value| Bv::const64(u64::from(value)))
                .ok_or(INVALID_VALUE),
            _ => Err(INVALID_VALUE),
        }
    }

    fn bitvector_add64(&self, rhs: &Self) -> Result<Self, &'static str> {
        let lhs = self.bitvector64()?;
        let rhs = rhs.bitvector64()?;
        Ok(Self::BitVector(Box::new(Bv::add64(&lhs, &rhs)?)))
    }

    fn bitvector_sub64(&self, rhs: &Self) -> Result<Self, &'static str> {
        let lhs = self.bitvector64()?;
        let rhs = rhs.bitvector64()?;
        Ok(Self::BitVector(Box::new(Bv::sub64(&lhs, &rhs)?)))
    }

    fn bitvector_add32(&self, rhs: &Self) -> Result<Self, &'static str> {
        let lhs = self.bitvector32()?;
        let rhs = rhs.bitvector32()?;
        Ok(Self::BitVector(Box::new(Bv::add32(&lhs, &rhs)?)))
    }

    fn bitvector_xor32(&self, rhs: &Self) -> Result<Self, &'static str> {
        let lhs = self.bitvector32()?;
        let rhs = rhs.bitvector32()?;
        Ok(Self::BitVector(Box::new(Bv::xor32(&lhs, &rhs)?)))
    }

    fn bitvector_and32(&self, rhs: &Self) -> Result<Self, &'static str> {
        let lhs = self.bitvector32()?;
        let rhs = rhs.bitvector32()?;
        if let Some(mask) = rhs.constant_value() {
            return Ok(Self::BitVector(Box::new(lhs.and32_const(mask as u32)?)));
        }
        if let Some(mask) = lhs.constant_value() {
            return Ok(Self::BitVector(Box::new(rhs.and32_const(mask as u32)?)));
        }
        Err(
            "bitwise AND of two input-dependent vectors is outside the nonlinear bitvector fragment",
        )
    }

    fn bitvector_not32(&self) -> Result<Self, &'static str> {
        let value = self.bitvector32()?;
        Ok(Self::BitVector(Box::new(Bv::xor32(
            &value,
            &Bv::const32(0xffff_ffff),
        )?)))
    }

    fn bitvector_shift_right(&self, count: &Self) -> Result<Self, &'static str> {
        let shift = count.constant()? as u32;
        let value = self.bitvector32()?;
        Ok(Self::BitVector(Box::new(value.shr32(shift)?)))
    }

    fn bitvector_shift_right64(&self, count: &Self) -> Result<Self, &'static str> {
        // x86-64 uses the low six count bits.  Mask before narrowing so a
        // large count representation cannot change meaning through a u32
        // truncation, even though the decoded immediate is currently u8.
        let shift = (count.constant()? % 64) as u32;
        let value = self.bitvector64()?;
        Ok(Self::BitVector(Box::new(value.shr64(shift)?)))
    }

    fn bitvector_sub32(&self, rhs: &Self) -> Result<Self, &'static str> {
        let lhs = self.bitvector32()?;
        let rhs = rhs.bitvector32()?;
        Ok(Self::BitVector(Box::new(Bv::sub32(&lhs, &rhs)?)))
    }

    fn bitvector_neg32(&self) -> Result<Self, &'static str> {
        let value = self.bitvector32()?;
        Ok(Self::BitVector(Box::new(Bv::sub32(
            &Bv::const32(0),
            &value,
        )?)))
    }

    fn bitvector_select32(&self, then: &Self, otherwise: &Self) -> Result<Self, &'static str> {
        let condition = self.bitvector32()?;
        let then = then.bitvector32()?;
        let otherwise = otherwise.bitvector32()?;
        Ok(Self::BitVector(Box::new(Bv::select32(
            &condition, &then, &otherwise,
        )?)))
    }

    fn bitwise_xor(&self, rhs: &Self) -> Result<Self, &'static str> {
        let mut lhs = self.bits32()?;
        let rhs = rhs.bits32()?;
        lhs.xor_assign(&rhs);
        Ok(Self::Bits32(Box::new(lhs)))
    }

    fn bitwise_and(&self, rhs: &Self) -> Result<Self, &'static str> {
        let lhs = self.bits32()?;
        let rhs = rhs.bits32()?;
        if let Some(mask) = lhs.constant_value() {
            return Ok(Self::Bits32(Box::new(rhs.anded_constant(mask))));
        }
        if let Some(mask) = rhs.constant_value() {
            return Ok(Self::Bits32(Box::new(lhs.anded_constant(mask))));
        }
        Err(NONLINEAR_AND)
    }

    fn bitwise_shift_right(&self, count: &Self) -> Result<Self, &'static str> {
        let shift = count.constant()? as u32;
        let mut value = self.bits32()?;
        // Both core Wasm i32.shr_u and 32-bit x86 shr use the count modulo 32.
        value.shift_right_logical(shift);
        Ok(Self::Bits32(Box::new(value)))
    }

    fn bitwise_not(&self) -> Result<Self, &'static str> {
        let mut value = self.bits32()?;
        value.xor_constant(u32::MAX);
        Ok(Self::Bits32(Box::new(value)))
    }

    /// Numerically negate a word only when it is a constant or is known to be
    /// the zero/one result of a bit mask. In the latter case `-bit` replicates
    /// that Boolean lane through all 32 bits, which is GF(2)-linear. General
    /// subtraction is not a bitwise-linear operation and remains on the affine
    /// arithmetic path.
    fn bitwise_negate(&self) -> Result<Self, &'static str> {
        let value = self.bits32()?;
        if let Some(constant) = value.constant_value() {
            return Ok(Self::Bits32(Box::new(BitWord::constant(
                constant.wrapping_neg(),
            ))));
        }
        let bit = value
            .zero_one_bit()
            .ok_or("negation of a general input-dependent word is nonlinear and unsupported")?;
        Ok(Self::Bits32(Box::new(BitWord::replicate(bit))))
    }

    fn zero_sub_replication(&self, rhs: &Self) -> Option<Self> {
        (self.constant().ok()? == 0)
            .then(|| rhs.bits32().ok()?.zero_one_bit())
            .flatten()
            .map(|bit| Self::Bits32(Box::new(BitWord::replicate(bit))))
    }

    fn arithmetic(
        &self,
        rhs: &Self,
        subtract: bool,
        mask: u64,
        len: usize,
        narrow_pointer: bool,
    ) -> Result<Self, &'static str> {
        match self {
            Self::Pointer(write, offset) => {
                if let Self::Pointer(read, other) = rhs {
                    // Pointer subtraction: two cursors into the one region
                    // differ by their offset distance exactly - the hardware
                    // subtracts full addresses, and same-region bases cancel.
                    // Cross-region differences carry no meaning the model
                    // can validate, and pointer addition is meaningless
                    // either way; both are refused rather than mismodelled.
                    if !subtract {
                        return Err(
                            "addition of two abstract pointers is meaningless: unsupported",
                        );
                    }
                    if read != write {
                        return Err(
                            "pointer subtraction across regions is meaningless: unsupported",
                        );
                    }
                    let difference = (*offset as u64).wrapping_sub(*other as u64);
                    return Ok(Self::Word(Word::literal(difference & mask)));
                }
                if mask != u64::MAX && !narrow_pointer {
                    // A 32-bit operation zeroes the upper half of the full
                    // runtime address, after which the value no longer
                    // points into the region at all — the region-plus-offset
                    // representation cannot express the truncated result, so
                    // narrow arithmetic on an abstract pointer is refused
                    // rather than modelled as if the base survived.
                    return Err(
                        "32-bit arithmetic on an abstract pointer truncates the base: unsupported",
                    );
                }
                let step =
                    usize::try_from(rhs.constant()?).map_err(|_| "address increment too large")?;
                let result = if subtract {
                    offset.checked_sub(step)
                } else {
                    offset.checked_add(step)
                };
                match result {
                    Some(at) if at <= len => Ok(Self::Pointer(*write, at)),
                    _ => Err("address arithmetic outside the approved region extent"),
                }
            }
            _ if mask == u32::MAX as u64
                && (matches!(self, Self::Byte(_) | Self::WideByte(_))
                    || matches!(rhs, Self::Byte(_) | Self::WideByte(_))) =>
            {
                Ok(Self::WideByte(self.byte()?.combine(&rhs.byte()?, subtract)))
            }
            _ => Ok(Self::Word(self.word()?.combine(
                &rhs.word()?,
                subtract,
                mask,
            ))),
        }
    }
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Verified,
    Refuted,
    Unknown,
    Unsupported,
    Error,
}

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub status: Status,
    pub obligation: String,
    pub entry: Option<Role>,
    pub offset: Option<usize>,
    pub length: Option<usize>,
    pub message: String,
}

impl Diagnostic {
    pub fn error(status: Status, id: &str, message: impl Into<String>) -> Self {
        Self {
            status,
            obligation: id.into(),
            entry: None,
            offset: None,
            length: None,
            message: message.into(),
        }
    }
    fn machine(
        status: Status,
        id: &str,
        entry: Role,
        offset: usize,
        len: usize,
        message: &str,
    ) -> Self {
        Self {
            status,
            obligation: id.into(),
            entry: Some(entry),
            offset: Some(offset),
            length: matches!(
                entry,
                Role::Copy
                    | Role::SubSpan
                    | Role::Sub4Span
                    | Role::AvgSpan
                    | Role::PaethSpan
                    | Role::Avg4Span
                    | Role::Paeth4Span
                    | Role::Png2Span
                    | Role::Crc32Span
                    | Role::Crc32ChunkSpan
                    | Role::ZlibStoredSpan
                    | Role::Zlib2Span
                    | Role::PngIdatSpan
                    | Role::PngZlibSpan
                    | Role::PngZlib2Span
                    | Role::PngZlibSplitSpan
                    | Role::PngZlib3Span
                    | Role::PngZlib4Span
                    | Role::PngImageZlibSpan
                    | Role::PngImageFilter1ZlibSpan
                    | Role::PngImageFilter3ZlibSpan
                    | Role::PngImageFilter2Rows2ZlibSpan
                    | Role::PngImageSubUpRows2ZlibSpan
                    | Role::PngImageSubAvgRows2ZlibSpan
                    | Role::PngImageUpPaethRows2ZlibSpan
                    | Role::PngImageSubPaethRows2ZlibSpan
                    | Role::PngImageUpAvgRows2ZlibSpan
                    | Role::PngImageAvgPaethRows2ZlibSpan
                    | Role::PngImageSubSubRows2ZlibSpan
                    | Role::PngImagePaethPaethRows2ZlibSpan
                    | Role::PngImageUpSubRows2ZlibSpan
                    | Role::PngImageAvgSubRows2ZlibSpan
                    | Role::PngImageAvgUpRows2ZlibSpan
                    | Role::PngImagePaethSubRows2ZlibSpan
                    | Role::PngImagePaethUpRows2ZlibSpan
                    | Role::PngImagePaethAvgRows2ZlibSpan
                    | Role::PngImageAvgAvgRows2ZlibSpan
                    | Role::UpSpan
                    | Role::UpCommit
            )
            .then_some(len),
            message: message.into(),
        }
    }
}

type Run<T> = Result<T, Diagnostic>;

#[derive(Debug, Copy, Clone)]
struct CallSite {
    callee: Role,
    offset: usize,
}

fn png2_input32(input: &[Byte; CAP], at: usize) -> Result<Bv, &'static str> {
    bv_from_affine(&input[at]).and_then(|byte| byte.zext32())
}

fn png2_absdiff32(left: &Bv, right: &Bv) -> Result<Bv, &'static str> {
    let forward = Bv::sub32(left, right)?;
    let backward = Bv::sub32(&Bv::const32(0), &forward)?;
    Bv::select32(&forward.signbit32()?, &backward, &forward)
}

struct Memory {
    len: usize,
    input: [Byte; CAP],
    previous: [Byte; CAP],
    output: [StoredByte; CAP],
    initialized: [bool; CAP],
    /// Scratch arena storage: one function's read-write workspace past the
    /// input region, initialized by writes exactly like the output region.
    /// Content is never symbolic input - reads return what this execution
    /// wrote, and read-before-write faults.
    scratch: [StoredByte; CAP],
    scratch_initialized: [bool; CAP],
    /// The scratch arena size for this execution, resolved once from the
    /// ROOT entry's specification: the arena physically exists because the
    /// root memory layout declares it, and inlined callees writing into it
    /// answer to that layout - never to their own specification, which
    /// legitimately declares no scratch of its own.
    scratch_len: usize,
    calls: Vec<CallSite>,
    vector_spans: Vec<(usize, usize)>,
    host_events: Vec<(usize, HostEvent)>,
    /// Concrete host oracle for this individual WASI run. Derivation installs
    /// each valid Preview1 errno in turn; the value is never an unspecified or
    /// partially symbolic machine value.
    wasi_errno: Option<Errno>,
}

impl Memory {
    fn new(len: usize) -> Self {
        Self {
            len,
            input: std::array::from_fn(|at| Byte::from_region(Region::Input, at)),
            previous: std::array::from_fn(|at| Byte::from_region(Region::Previous, at)),
            output: std::array::from_fn(|at| {
                StoredByte::Affine(Byte::from_region(Region::Output, at))
            }),
            initialized: [false; CAP],
            scratch: std::array::from_fn(|_| StoredByte::Affine(Byte::literal(0))),
            scratch_initialized: [false; CAP],
            scratch_len: 0,
            calls: Vec::new(),
            vector_spans: Vec::new(),
            host_events: Vec::new(),
            wasi_errno: None,
        }
    }

    fn concrete(len: usize, input: &[u8], previous: &[u8], output: &[u8]) -> Self {
        let bytes = |buffer: &[u8]| {
            std::array::from_fn(|at| Byte::literal(buffer.get(at).copied().unwrap_or_default()))
        };
        let mut memory = Self::new(len);
        memory.input = bytes(input);
        memory.previous = bytes(previous);
        memory.output = std::array::from_fn(|at| {
            StoredByte::Affine(Byte::literal(output.get(at).copied().unwrap_or_default()))
        });
        memory
    }

    fn fault(&self, id: &str, role: Role, pc: usize, msg: &str) -> Diagnostic {
        Diagnostic::machine(Status::Refuted, id, role, pc, self.len, msg)
    }

    /// Resolve a memory access.  `displacement` is the mathematical
    /// displacement supplied by the instruction architecture: sign-extended
    /// for x86 forms, zero-extended for Wasm static offsets.  Keeping it in
    /// i64 preserves that distinction instead of reinterpreting large Wasm
    /// offsets as negative x86-style displacements.
    fn address(
        &self,
        addr: &Value,
        write: bool,
        displacement: i64,
        role: Role,
        pc: usize,
    ) -> Run<(Region, usize)> {
        if let Value::Pointer(region, offset) = *addr {
            // Scratch arena access: a custom entry whose specification
            // declares a scratch region reaches it through input-region
            // pointer arithmetic past len - the spec places the arena
            // immediately after the input region, so provenance never
            // leaves the input bank.  The access reclassifies onto scratch
            // memory here, with the output region's discipline exactly:
            // writes initialize, reads require prior initialization.
            if region == Region::Input && matches!(role, Role::Custom(_)) && self.scratch_len > 0 {
                let scratch_len = self.scratch_len;
                let displaced = if displacement >= 0 {
                    offset.checked_add(displacement as usize)
                } else {
                    offset.checked_sub((displacement as i64).unsigned_abs() as usize)
                };
                if let Some(index) = displaced
                    && index >= self.len
                    && index < self.len + scratch_len
                {
                    let at = index - self.len;
                    if at >= CAP {
                        return Err(self.fault(
                            "region-access",
                            role,
                            pc,
                            "scratch arena exceeds the modeled memory capacity",
                        ));
                    }
                    if !write && !self.scratch_initialized[at] {
                        return Err(self.fault(
                            "initialization",
                            role,
                            pc,
                            "scratch byte read before initialization in this execution",
                        ));
                    }
                    return Ok((Region::Scratch, at));
                }
            }
            let allowed = match (role, write, region) {
                (
                    Role::Copy
                    | Role::SubSpan
                    | Role::Sub4Span
                    | Role::AvgSpan
                    | Role::PaethSpan
                    | Role::Avg4Span
                    | Role::Paeth4Span
                    | Role::Crc32Span
                    | Role::Crc32ChunkSpan
                    | Role::ZlibStoredSpan
                    | Role::Zlib2Span
                    | Role::PngIdatSpan
                    | Role::PngZlibSpan
                    | Role::PngZlib2Span
                    | Role::PngZlibSplitSpan
                    | Role::PngZlib3Span
                    | Role::PngZlib4Span
                    | Role::PngImageZlibSpan
                    | Role::PngImageFilter1ZlibSpan
                    | Role::PngImageFilter3ZlibSpan
                    | Role::PngImageFilter2Rows2ZlibSpan
                    | Role::PngImageSubUpRows2ZlibSpan
                    | Role::PngImageSubAvgRows2ZlibSpan
                    | Role::PngImageUpPaethRows2ZlibSpan
                    | Role::PngImageSubPaethRows2ZlibSpan
                    | Role::PngImageUpAvgRows2ZlibSpan
                    | Role::PngImageAvgPaethRows2ZlibSpan
                    | Role::PngImageSubSubRows2ZlibSpan
                    | Role::PngImagePaethPaethRows2ZlibSpan
                    | Role::PngImageUpSubRows2ZlibSpan
                    | Role::PngImageAvgSubRows2ZlibSpan
                    | Role::PngImageAvgUpRows2ZlibSpan
                    | Role::PngImagePaethSubRows2ZlibSpan
                    | Role::PngImagePaethUpRows2ZlibSpan
                    | Role::PngImagePaethAvgRows2ZlibSpan
                    | Role::PngImageAvgAvgRows2ZlibSpan
                    | Role::UpSpan,
                    true,
                    Region::Output,
                ) => true,
                (
                    Role::Copy
                    | Role::SubSpan
                    | Role::Sub4Span
                    | Role::AvgSpan
                    | Role::PaethSpan
                    | Role::Avg4Span
                    | Role::Paeth4Span
                    | Role::Crc32Span
                    | Role::Crc32ChunkSpan
                    | Role::ZlibStoredSpan
                    | Role::Zlib2Span
                    | Role::PngIdatSpan
                    | Role::PngZlibSpan
                    | Role::PngZlib2Span
                    | Role::PngZlibSplitSpan
                    | Role::PngZlib3Span
                    | Role::PngZlib4Span
                    | Role::PngImageZlibSpan
                    | Role::PngImageFilter1ZlibSpan
                    | Role::PngImageFilter3ZlibSpan
                    | Role::PngImageFilter2Rows2ZlibSpan
                    | Role::PngImageSubUpRows2ZlibSpan
                    | Role::PngImageSubAvgRows2ZlibSpan
                    | Role::PngImageUpPaethRows2ZlibSpan
                    | Role::PngImageSubPaethRows2ZlibSpan
                    | Role::PngImageUpAvgRows2ZlibSpan
                    | Role::PngImageAvgPaethRows2ZlibSpan
                    | Role::PngImageSubSubRows2ZlibSpan
                    | Role::PngImagePaethPaethRows2ZlibSpan
                    | Role::PngImageUpSubRows2ZlibSpan
                    | Role::PngImageAvgSubRows2ZlibSpan
                    | Role::PngImageAvgUpRows2ZlibSpan
                    | Role::PngImagePaethSubRows2ZlibSpan
                    | Role::PngImagePaethUpRows2ZlibSpan
                    | Role::PngImagePaethAvgRows2ZlibSpan
                    | Role::PngImageAvgAvgRows2ZlibSpan
                    | Role::UpSpan,
                    false,
                    Region::Input,
                ) => true,
                (
                    Role::SubSpan
                    | Role::Sub4Span
                    | Role::AvgSpan
                    | Role::PaethSpan
                    | Role::Avg4Span
                    | Role::Paeth4Span
                    | Role::Crc32Span
                    | Role::Crc32ChunkSpan
                    | Role::ZlibStoredSpan
                    | Role::Zlib2Span
                    | Role::PngIdatSpan
                    | Role::PngZlibSpan
                    | Role::PngZlib2Span
                    | Role::PngZlibSplitSpan
                    | Role::PngZlib3Span
                    | Role::PngZlib4Span
                    | Role::PngImageZlibSpan
                    | Role::PngImageFilter1ZlibSpan
                    | Role::PngImageFilter3ZlibSpan
                    | Role::PngImageFilter2Rows2ZlibSpan
                    | Role::PngImageSubUpRows2ZlibSpan
                    | Role::PngImageSubAvgRows2ZlibSpan
                    | Role::PngImageUpPaethRows2ZlibSpan
                    | Role::PngImageSubPaethRows2ZlibSpan
                    | Role::PngImageUpAvgRows2ZlibSpan
                    | Role::PngImageAvgPaethRows2ZlibSpan
                    | Role::PngImageSubSubRows2ZlibSpan
                    | Role::PngImagePaethPaethRows2ZlibSpan
                    | Role::PngImageUpSubRows2ZlibSpan
                    | Role::PngImageAvgSubRows2ZlibSpan
                    | Role::PngImageAvgUpRows2ZlibSpan
                    | Role::PngImagePaethSubRows2ZlibSpan
                    | Role::PngImagePaethUpRows2ZlibSpan
                    | Role::PngImagePaethAvgRows2ZlibSpan
                    | Role::PngImageAvgAvgRows2ZlibSpan,
                    false,
                    Region::Output,
                ) => true,
                (
                    Role::AvgSpan
                    | Role::PaethSpan
                    | Role::Avg4Span
                    | Role::Paeth4Span
                    | Role::UpSpan,
                    false,
                    Region::Previous,
                ) => true,
                // Custom entries' memory access is their ABI: the
                // output-input-len contract shape reads its input span and
                // writes its output prefix, nothing more.  The extent check
                // below still bounds every position against the length and
                // the specification's write prefix.
                (Role::Custom(_), true, Region::Output) => true,
                (Role::Custom(_), false, Region::Input) => true,
                // Stateful entries read their incoming state out of the
                // output region: the layout bytes are initialized memory by
                // the contract's construction, not by this execution.
                (Role::Custom(_), false, Region::Output) => true,
                (Role::Custom(_), false, Region::Previous) => true,
                _ => false,
            };
            // CRC32 has a fixed four-byte little-endian output independent of
            // the variable-length input span. All other span contracts use
            // `len` as their physical prefix extent.
            let extent = if role.is_crc32() && region == Region::Output {
                CRC32_OUTPUT_BYTES
            } else if role == Role::PngIdatSpan && region == Region::Output {
                PNG_IDAT_OUTPUT_BYTES
            } else if role == Role::PngZlibSpan && region == Region::Output {
                PNG_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngZlibSplitSpan && region == Region::Output {
                PNG_ZLIB_SPLIT_OUTPUT_BYTES
            } else if role == Role::PngZlib3Span && region == Region::Output {
                PNG_ZLIB3_OUTPUT_BYTES
            } else if role == Role::PngImageZlibSpan && region == Region::Output {
                PNG_IMAGE_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageFilter1ZlibSpan && region == Region::Output {
                PNG_IMAGE_FILTER1_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageFilter3ZlibSpan && region == Region::Output {
                PNG_IMAGE_FILTER3_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageFilter2Rows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_FILTER2_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageSubUpRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_SUB_UP_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageSubAvgRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageUpPaethRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageSubPaethRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageUpAvgRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_UP_AVG_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageAvgPaethRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageSubSubRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageAvgAvgRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImagePaethPaethRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageUpSubRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_UP_SUB_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageAvgSubRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageAvgUpRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_AVG_UP_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImagePaethSubRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImagePaethUpRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImagePaethAvgRows2ZlibSpan && region == Region::Output {
                PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngZlib4Span && region == Region::Output {
                PNG_ZLIB4_OUTPUT_BYTES
            } else if role == Role::PngZlib2Span && region == Region::Output {
                PNG_ZLIB2_OUTPUT_BYTES
            } else if role == Role::Zlib2Span && region == Region::Output {
                ZLIB2_OUTPUT_BYTES
            } else if role.is_zlib_stored() && region == Region::Output {
                ZLIB_STORED_OUTPUT_BYTES
            } else if let (Role::Custom(name), Region::Output) = (role, region) {
                // Custom entries approve output writes exactly where their
                // specification writes: the write prefix evaluates the output
                // equations' indices at this execution's concrete length, and
                // every position at or beyond it is preserved memory the
                // artifact must not touch.
                crate::registry::entry(name)
                    .map(|entry| entry.spec.write_prefix(self.len))
                    .unwrap_or(0)
            } else if let (Role::Custom(name), Region::Input) = (role, region) {
                crate::registry::entry(name)
                    .map(|entry| self.len + entry.spec.input_slack)
                    .unwrap_or(self.len)
            } else {
                self.len
            };
            // Reads of a custom entry's output region reach the whole
            // declared state layout even past the write prefix: state bytes
            // are inputs to the step, while writes stay bounded by the
            // specification's write positions.
            let extent = if !write && region == Region::Output {
                if let Role::Custom(name) = role {
                    crate::registry::entry(name)
                        .map(|entry| {
                            let layout_end = entry
                                .spec
                                .layout
                                .values()
                                .map(|at| at + 1)
                                .max()
                                .unwrap_or(0);
                            extent.max(layout_end)
                        })
                        .unwrap_or(extent)
                } else {
                    extent
                }
            } else {
                extent
            };
            // Every memory bank is exactly CAP bytes: whatever a
            // specification's arithmetic makes the logical extent, no
            // physical byte exists at or past CAP, so the access boundary
            // clamps there - the alternative is array-indexing panics on
            // layouts like len+slack outgrowing the modeled memory.
            let extent = extent.min(CAP);
            if allowed
                && let Some(index) = if displacement >= 0 {
                    offset.checked_add(displacement as usize)
                } else {
                    offset.checked_sub((displacement as i64).unsigned_abs() as usize)
                }
                && index < extent
            {
                let state_initialized = matches!(role, Role::Custom(_))
                    && region == Region::Output
                    && match role {
                        Role::Custom(name) => crate::registry::entry(name)
                            .map(|entry| entry.spec.layout.values().any(|at| *at == index))
                            .unwrap_or(false),
                        _ => false,
                    };
                if !write
                    && region == Region::Output
                    && !self.initialized[index]
                    && !state_initialized
                {
                    return Err(self.fault(
                        "initialization",
                        role,
                        pc,
                        "output byte read before initialization in this execution",
                    ));
                }
                return Ok((region, index));
            }
            return Err(self.fault(
                "region-access",
                role,
                pc,
                if write {
                    "write outside the approved output prefix"
                } else {
                    "read outside the approved initialized prefix"
                },
            ));
        }
        if matches!(role, Role::Add | Role::Start) {
            return Err(self.fault(
                "region-access",
                role,
                pc,
                "public contract declares no data accesses",
            ));
        }
        Err(Diagnostic::machine(
            Status::Unsupported,
            "address-origin",
            role,
            pc,
            self.len,
            "address does not have an approved logical-region origin",
        ))
    }

    fn load(&self, addr: &Value, displacement: i64, role: Role, pc: usize) -> Run<Value> {
        let (region, index) = self.address(addr, false, displacement, role, pc)?;
        let value = match region {
            Region::Input => Value::Byte(self.input[index].clone()),
            Region::Previous => Value::Byte(self.previous[index].clone()),
            Region::Output => match self.output[index].clone() {
                StoredByte::Affine(byte) => Value::Byte(byte),
                StoredByte::Bits(bits) => Value::BitByte(bits),
                StoredByte::BitVec(expression) => Value::BitVector(expression),
            },
            Region::Scratch => match self.scratch[index].clone() {
                StoredByte::Affine(byte) => Value::Byte(byte),
                StoredByte::Bits(bits) => Value::BitByte(bits),
                StoredByte::BitVec(expression) => Value::BitVector(expression),
            },
        };
        Ok(value)
    }

    fn store(
        &mut self,
        addr: &Value,
        value: &Value,
        displacement: i64,
        role: Role,
        pc: usize,
    ) -> Run<()> {
        let (region, index) = self.address(addr, true, displacement, role, pc)?;
        let stored = value.stored_byte().map_err(|error| {
            Diagnostic::machine(Status::Unsupported, "byte-value", role, pc, self.len, error)
        })?;
        match region {
            Region::Output => {
                self.output[index] = stored;
                self.initialized[index] = true;
            }
            Region::Scratch => {
                self.scratch[index] = stored;
                self.scratch_initialized[index] = true;
            }
            // Writes to the input and previous banks never classify: the
            // region discipline in `address` rejects them before this point.
            Region::Input | Region::Previous => {
                unreachable!("write approved outside writable regions")
            }
        }
        Ok(())
    }

    fn callee(&mut self, caller: Role, callee: Role, args: &[Value], pc: usize) -> Run<()> {
        use Region::*;
        use Value::Pointer;
        if caller == Role::UpCommit {
            let well_formed = match (self.calls.len(), callee, args) {
                (
                    0,
                    Role::UpSpan,
                    [
                        Pointer(Output, 0),
                        Pointer(Input, 0),
                        Pointer(Previous, 0),
                        count,
                    ],
                )
                | (1, Role::Copy, [Pointer(Previous, 0), Pointer(Output, 0), count]) => {
                    count.constant() == Ok(self.len as u64)
                }
                _ => false,
            };
            if !well_formed {
                return Err(self.fault("call-precondition", caller, pc,
                    "expected the linked up_span followed by copy with the required disjoint, complete spans"));
            }
            match callee {
                Role::UpSpan => {
                    for at in 0..self.len {
                        self.output[at] =
                            StoredByte::Affine(self.input[at].combine(&self.previous[at], false));
                        self.initialized[at] = true;
                    }
                }
                Role::Copy => {
                    if !self.initialized[..self.len].iter().all(|value| *value) {
                        return Err(self.fault(
                            "initialization",
                            caller,
                            pc,
                            "copy reads uninitialized restored bytes",
                        ));
                    }
                    for at in 0..self.len {
                        self.previous[at] = self.output[at].affine().map_err(|error| {
                            Diagnostic::machine(
                                Status::Unsupported,
                                "byte-value",
                                caller,
                                pc,
                                self.len,
                                error,
                            )
                        })?;
                    }
                }
                _ => unreachable!("checked callee"),
            }
            self.calls.push(CallSite { callee, offset: pc });
            return Ok(());
        }
        if caller != Role::Png2Span {
            return Err(self.fault(
                "call-precondition",
                caller,
                pc,
                "call summaries are admitted only in approved composite entries",
            ));
        }
        let len = self.len;
        macro_rules! bv {
            ($expression:expr) => {
                $expression.map_err(|error| {
                    Diagnostic::machine(
                        Status::Unsupported,
                        "bitvector-value",
                        caller,
                        pc,
                        len,
                        error,
                    )
                })?
            };
        }
        let well_formed = len == PNG2_ROW_WIDTH
            && match (self.calls.len(), callee, args) {
                (0, Role::SubSpan, [Pointer(Output, 0), Pointer(Input, 0), count])
                | (
                    1,
                    Role::PaethSpan,
                    [
                        Pointer(Output, 16),
                        Pointer(Input, 16),
                        Pointer(Output, 0),
                        count,
                    ],
                ) => count.constant() == Ok(PNG2_ROW_WIDTH as u64),
                _ => false,
            };
        if !well_formed {
            return Err(self.fault(
                "call-precondition",
                caller,
                pc,
                "expected sub_span(output,input,16) followed by paeth_span(output+16,input+16,output,16)",
            ));
        }
        match callee {
            Role::SubSpan => {
                let mut row0: Vec<Bv> = Vec::with_capacity(PNG2_ROW_WIDTH);
                for at in 0..PNG2_ROW_WIDTH {
                    let input = bv!(png2_input32(&self.input, at));
                    let left = if at == 0 {
                        Bv::const32(0)
                    } else {
                        bv!(row0[at - 1].zext32())
                    };
                    let sum = bv!(Bv::add32(&input, &left));
                    let byte = bv!(sum.trunc8());
                    row0.push(byte.clone());
                    self.output[at] = StoredByte::BitVec(Box::new(byte));
                    self.initialized[at] = true;
                }
            }
            Role::PaethSpan => {
                if !self.initialized[..PNG2_ROW_WIDTH]
                    .iter()
                    .all(|value| *value)
                {
                    return Err(self.fault(
                        "initialization",
                        caller,
                        pc,
                        "Paeth previous row is not the initialized Sub output row",
                    ));
                }
                let mut row0: Vec<Bv> = Vec::with_capacity(PNG2_ROW_WIDTH);
                for at in 0..PNG2_ROW_WIDTH {
                    row0.push(bv!(self.output[at].bitvector()));
                }
                let mut row1: Vec<Bv> = Vec::with_capacity(PNG2_ROW_WIDTH);
                for at in 0..PNG2_ROW_WIDTH {
                    let input = bv!(png2_input32(&self.input, PNG2_ROW_WIDTH + at));
                    let predictor = if at == 0 {
                        bv!(row0[0].zext32())
                    } else {
                        let a = bv!(row1[at - 1].zext32());
                        let b = bv!(row0[at].zext32());
                        let c = bv!(row0[at - 1].zext32());
                        let pa = bv!(png2_absdiff32(&b, &c));
                        let pb = bv!(png2_absdiff32(&a, &c));
                        let both = bv!(Bv::add32(&a, &b));
                        let twice_c = bv!(Bv::add32(&c, &c));
                        let pc = bv!(png2_absdiff32(&both, &twice_c));
                        let pa_le_pb = bv!(Bv::ule32(&pa, &pb));
                        let pa_le_pc = bv!(Bv::ule32(&pa, &pc));
                        let pb_le_pc = bv!(Bv::ule32(&pb, &pc));
                        let choose_a = bv!(Bv::select32(&pa_le_pb, &pa_le_pc, &Bv::const32(0)));
                        let b_or_c = bv!(Bv::select32(&pb_le_pc, &b, &c));
                        bv!(Bv::select32(&choose_a, &a, &b_or_c))
                    };
                    let sum = bv!(Bv::add32(&input, &predictor));
                    let byte = bv!(sum.trunc8());
                    row1.push(byte.clone());
                    self.output[PNG2_ROW_WIDTH + at] = StoredByte::BitVec(Box::new(byte));
                    self.initialized[PNG2_ROW_WIDTH + at] = true;
                }
            }
            _ => unreachable!("checked callee"),
        }
        self.calls.push(CallSite { callee, offset: pc });
        Ok(())
    }

    fn finish(&self, role: Role, pc: usize) -> Run<()> {
        if matches!(role, Role::UpCommit | Role::Png2Span) && self.calls.len() != 2 {
            return Err(self.fault(
                "call-sequence",
                role,
                pc,
                "both verified callees must run before return",
            ));
        }
        let output_prefix = if role.is_crc32() {
            CRC32_OUTPUT_BYTES
        } else if role == Role::Png2Span {
            PNG2_OUTPUT_BYTES
        } else if role == Role::PngIdatSpan {
            PNG_IDAT_OUTPUT_BYTES
        } else if role == Role::PngZlibSpan {
            PNG_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngZlibSplitSpan {
            PNG_ZLIB_SPLIT_OUTPUT_BYTES
        } else if role == Role::PngZlib3Span {
            PNG_ZLIB3_OUTPUT_BYTES
        } else if role == Role::PngImageZlibSpan {
            PNG_IMAGE_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImageFilter1ZlibSpan {
            PNG_IMAGE_FILTER1_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImageFilter3ZlibSpan {
            PNG_IMAGE_FILTER3_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImageFilter2Rows2ZlibSpan {
            PNG_IMAGE_FILTER2_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImageSubUpRows2ZlibSpan {
            PNG_IMAGE_SUB_UP_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImageSubAvgRows2ZlibSpan {
            PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImageUpPaethRows2ZlibSpan {
            PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImageSubPaethRows2ZlibSpan {
            PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImageUpAvgRows2ZlibSpan {
            PNG_IMAGE_UP_AVG_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImageAvgPaethRows2ZlibSpan {
            PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImageSubSubRows2ZlibSpan {
            PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImageAvgAvgRows2ZlibSpan {
            PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImagePaethPaethRows2ZlibSpan {
            PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImageUpSubRows2ZlibSpan {
            PNG_IMAGE_UP_SUB_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImageAvgSubRows2ZlibSpan {
            PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImageAvgUpRows2ZlibSpan {
            PNG_IMAGE_AVG_UP_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImagePaethSubRows2ZlibSpan {
            PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImagePaethUpRows2ZlibSpan {
            PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngImagePaethAvgRows2ZlibSpan {
            PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_OUTPUT_BYTES
        } else if role == Role::PngZlib4Span {
            PNG_ZLIB4_OUTPUT_BYTES
        } else if role == Role::PngZlib2Span {
            PNG_ZLIB2_OUTPUT_BYTES
        } else if role == Role::Zlib2Span {
            ZLIB2_OUTPUT_BYTES
        } else if role.is_zlib_stored() {
            ZLIB_STORED_OUTPUT_BYTES
        } else {
            self.len
        };
        if matches!(
            role,
            Role::Copy
                | Role::SubSpan
                | Role::Sub4Span
                | Role::AvgSpan
                | Role::PaethSpan
                | Role::Avg4Span
                | Role::Paeth4Span
                | Role::Png2Span
                | Role::Crc32Span
                | Role::Crc32ChunkSpan
                | Role::ZlibStoredSpan
                | Role::Zlib2Span
                | Role::PngIdatSpan
                | Role::PngZlibSpan
                | Role::PngZlib2Span
                | Role::PngZlibSplitSpan
                | Role::PngZlib3Span
                | Role::PngZlib4Span
                | Role::PngImageZlibSpan
                | Role::PngImageFilter1ZlibSpan
                | Role::PngImageFilter3ZlibSpan
                | Role::PngImageFilter2Rows2ZlibSpan
                | Role::PngImageSubUpRows2ZlibSpan
                | Role::PngImageSubAvgRows2ZlibSpan
                | Role::PngImageUpPaethRows2ZlibSpan
                | Role::PngImageSubPaethRows2ZlibSpan
                | Role::PngImageUpAvgRows2ZlibSpan
                | Role::PngImageAvgPaethRows2ZlibSpan
                | Role::PngImageSubSubRows2ZlibSpan
                | Role::PngImagePaethPaethRows2ZlibSpan
                | Role::PngImageUpSubRows2ZlibSpan
                | Role::PngImageAvgSubRows2ZlibSpan
                | Role::PngImageAvgUpRows2ZlibSpan
                | Role::PngImagePaethSubRows2ZlibSpan
                | Role::PngImagePaethUpRows2ZlibSpan
                | Role::PngImagePaethAvgRows2ZlibSpan
                | Role::PngImageAvgAvgRows2ZlibSpan
                | Role::UpSpan
                | Role::UpCommit
        ) && !self.initialized[..output_prefix].iter().all(|value| *value)
        {
            return Err(self.fault(
                "initialization",
                role,
                pc,
                "output prefix must be initialized on return",
            ));
        }
        Ok(())
    }
}

fn arguments(role: Role, len: usize) -> Vec<Value> {
    use Region::*;
    use Value::{Pointer, Word as W};
    match role {
        Role::Start | Role::WasiStart => Vec::new(),
        Role::Add => vec![W(Word::a()), W(Word::b())],
        Role::Copy
        | Role::SubSpan
        | Role::Sub4Span
        | Role::Png2Span
        | Role::Crc32Span
        | Role::Crc32ChunkSpan
        | Role::ZlibStoredSpan
        | Role::Zlib2Span
        | Role::PngIdatSpan
        | Role::PngZlibSpan
        | Role::PngZlib2Span
        | Role::PngZlibSplitSpan
        | Role::PngZlib3Span
        | Role::PngZlib4Span
        | Role::PngImageZlibSpan
        | Role::PngImageFilter1ZlibSpan
        | Role::PngImageFilter3ZlibSpan
        | Role::PngImageFilter2Rows2ZlibSpan
        | Role::PngImageSubUpRows2ZlibSpan
        | Role::PngImageSubAvgRows2ZlibSpan
        | Role::PngImageUpPaethRows2ZlibSpan
        | Role::PngImageSubPaethRows2ZlibSpan
        | Role::PngImageUpAvgRows2ZlibSpan
        | Role::PngImageAvgPaethRows2ZlibSpan
        | Role::PngImageSubSubRows2ZlibSpan
        | Role::PngImagePaethPaethRows2ZlibSpan
        | Role::PngImageAvgAvgRows2ZlibSpan
        | Role::PngImageUpSubRows2ZlibSpan
        | Role::PngImageAvgSubRows2ZlibSpan
        | Role::PngImageAvgUpRows2ZlibSpan
        | Role::PngImagePaethSubRows2ZlibSpan
        | Role::PngImagePaethUpRows2ZlibSpan
        | Role::PngImagePaethAvgRows2ZlibSpan => vec![
            Pointer(Output, 0),
            Pointer(Input, 0),
            Value::number(len as u64),
        ],
        Role::AvgSpan
        | Role::PaethSpan
        | Role::Avg4Span
        | Role::Paeth4Span
        | Role::UpSpan
        | Role::UpCommit => vec![
            Pointer(Output, 0),
            Pointer(Input, 0),
            Pointer(Previous, 0),
            Value::number(len as u64),
        ],
        Role::Custom(name) => {
            // Custom entries use the scalar span ABI declared by their
            // contract specification: output/input/(previous)/len.
            match crate::registry::entry(name)
                .map(|entry| entry.abi())
                .unwrap_or(crate::spec::Abi::OutputInputLen)
            {
                crate::spec::Abi::OutputInputLen => vec![
                    Pointer(Output, 0),
                    Pointer(Input, 0),
                    Value::number(len as u64),
                ],
                crate::spec::Abi::OutputInputPreviousLen => vec![
                    Pointer(Output, 0),
                    Pointer(Input, 0),
                    Pointer(Previous, 0),
                    Value::number(len as u64),
                ],
                crate::spec::Abi::InputLen => vec![Pointer(Input, 0), Value::number(len as u64)],
            }
        }
        _ => unreachable!("no proof execution for stream entries"),
    }
}
#[derive(Debug, Clone)]
pub enum Program {
    Native(BTreeMap<Role, native::Code>),
    Wasm(BTreeMap<Role, wasm::Code>),
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum Claim {
    Word {
        actual: Word,
        expected: Word,
    },
    Byte {
        actual: Byte,
        expected: Byte,
    },
    BitByte {
        actual: BitByte,
        expected: BitByte,
    },
    BvByte {
        actual: Bv,
        expected: Bv,
    },
    WasiErrnoCase {
        errno: Errno,
        actual: WasiOutcome,
        expected: WasiOutcome,
    },
    VectorDispatch {
        blocks: usize,
    },
    Callee {
        role: Role,
    },
    Transition {
        lemma: crate::stream_proof::Lemma,
        case: u16,
    },
}

impl Serialize for Claim {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        macro_rules! equality {
            ($relation:literal, $actual:expr, $expected:expr) => {{
                let equal = $actual == $expected;
                let mut state = serializer.serialize_struct("Claim", if equal { 3 } else { 4 })?;
                state.serialize_field("relation", $relation)?;
                state.serialize_field("actual", $actual)?;
                if !equal {
                    state.serialize_field("expected", $expected)?;
                }
                return state.end();
            }};
        }
        match self {
            Self::Word { actual, expected } => equality!("word", actual, expected),
            Self::Byte { actual, expected } => equality!("byte", actual, expected),
            Self::BitByte { actual, expected } => equality!("bit_byte", actual, expected),
            Self::BvByte { actual, expected } => equality!("bv_byte", actual, expected),
            Self::WasiErrnoCase {
                errno,
                actual,
                expected,
            } => {
                let equal = actual == expected;
                let mut state = serializer.serialize_struct("Claim", if equal { 4 } else { 5 })?;
                state.serialize_field("relation", "wasi_errno_case")?;
                state.serialize_field("errno", errno)?;
                state.serialize_field("actual", actual)?;
                if !equal {
                    state.serialize_field("expected", expected)?;
                }
                state.end()
            }
            Self::VectorDispatch { blocks } => {
                let mut state = serializer.serialize_struct("Claim", 2)?;
                state.serialize_field("relation", "vector_dispatch")?;
                state.serialize_field("blocks", blocks)?;
                state.end()
            }
            Self::Callee { role } => {
                let mut state = serializer.serialize_struct("Claim", 2)?;
                state.serialize_field("relation", "callee")?;
                state.serialize_field("role", role)?;
                state.end()
            }
            Self::Transition { lemma, case } => {
                let mut state = serializer.serialize_struct("Claim", 3)?;
                state.serialize_field("relation", "transition")?;
                state.serialize_field("lemma", lemma)?;
                state.serialize_field("case", case)?;
                state.end()
            }
        }
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", tag = "relation", deny_unknown_fields)]
enum ClaimWire {
    Word {
        actual: Word,
        expected: Option<Word>,
    },
    Byte {
        actual: Byte,
        expected: Option<Byte>,
    },
    BitByte {
        actual: BitByte,
        expected: Option<BitByte>,
    },
    BvByte {
        actual: Bv,
        expected: Option<Bv>,
    },
    WasiErrnoCase {
        errno: Errno,
        actual: WasiOutcome,
        expected: Option<WasiOutcome>,
    },
    VectorDispatch {
        blocks: usize,
    },
    Callee {
        role: Role,
    },
    Transition {
        lemma: crate::stream_proof::Lemma,
        case: u16,
    },
}

impl<'de> Deserialize<'de> for Claim {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Ok(match ClaimWire::deserialize(deserializer)? {
            ClaimWire::Word { actual, expected } => Self::Word {
                expected: expected.unwrap_or_else(|| actual.clone()),
                actual,
            },
            ClaimWire::Byte { actual, expected } => Self::Byte {
                expected: expected.unwrap_or_else(|| actual.clone()),
                actual,
            },
            ClaimWire::BitByte { actual, expected } => Self::BitByte {
                expected: expected.unwrap_or_else(|| actual.clone()),
                actual,
            },
            ClaimWire::BvByte { actual, expected } => Self::BvByte {
                expected: expected.unwrap_or_else(|| actual.clone()),
                actual,
            },
            ClaimWire::WasiErrnoCase {
                errno,
                actual,
                expected,
            } => Self::WasiErrnoCase {
                errno,
                expected: expected.unwrap_or_else(|| actual.clone()),
                actual,
            },
            ClaimWire::VectorDispatch { blocks } => Self::VectorDispatch { blocks },
            ClaimWire::Callee { role } => Self::Callee { role },
            ClaimWire::Transition { lemma, case } => Self::Transition { lemma, case },
        })
    }
}

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
pub struct Obligation {
    pub id: String,
    pub entry: Role,
    pub offset: usize,
    pub length: Option<usize>,
    pub claim: Claim,
}

/// Obligations regenerated from the decoded artifact plus untrusted scalar
/// stream witness hints produced while searching them. The hints are exported
/// only on the prover-request wire; audit validation never uses them as
/// evidence without independently checking the artifact transitions.
#[derive(Debug)]
pub struct DerivedObligations {
    pub obligations: Vec<Obligation>,
    pub stream_witnesses: crate::stream_proof::StreamWitnessHints,
}

struct ResultValue {
    actual: Option<Word>,
    /// Width-32 exit value of an integer-returning custom entry: the low
    /// half of rax (native) or the i32 the function returns (wasm), captured
    /// in the bitvector fragment so bounded verification can compare it
    /// against the spec result lane by lane.
    result32: Option<Bv>,
    memory: Memory,
    offset: usize,
    termination: Termination,
}

impl ResultValue {
    fn wasi_outcome(&self) -> WasiOutcome {
        WasiOutcome {
            host_events: self
                .memory
                .host_events
                .iter()
                .map(|(_, event)| event.clone())
                .collect(),
            termination: self.termination,
        }
    }
}

fn native_run(
    code: &BTreeMap<Role, native::Code>,
    root: Role,
    arguments: Vec<Value>,
    memory: Memory,
    fuel: usize,
) -> Run<ResultValue> {
    use native::Op::*;
    let mut memory = memory;
    // Every memory bank is exactly CAP bytes: a length past capacity cannot
    // even represent the input object, so there is no faithful execution to
    // witness.  Refuse at entry rather than dropping input bytes [CAP, len)
    // into a prefix-only witness or faulting mid-stream with a message that
    // never names the real problem.
    if memory.len > CAP {
        return Err(Diagnostic::machine(
            Status::Unsupported,
            "machine-state",
            root,
            0,
            memory.len,
            "length exceeds the modeled memory capacity",
        ));
    }
    // The scratch arena physically exists because the ROOT entry's memory
    // layout declares it: resolve its size once here, so inlined callees
    // writing into the arena answer to the root layout - never to their
    // own specification, which legitimately declares no scratch of its own.
    if let Role::Custom(name) = root {
        if let Some(index) =
            crate::registry::entry(name).and_then(|entry| entry.spec.scratch().cloned())
        {
            // A declared arena whose size the CAP-byte scratch memory cannot
            // hold must not degrade to zero silently: every arena access
            // would fence off with messages about output prefixes that never
            // name the real problem.  Refuse the execution up front instead.
            memory.scratch_len = index.eval(memory.len, &Default::default()).map_err(|_| {
                Diagnostic::machine(
                    Status::Unsupported,
                    "machine-state",
                    root,
                    0,
                    memory.len,
                    "declared scratch arena exceeds the modeled memory capacity",
                )
            })?;
        }
    }
    let mut role = root;
    let mut pc = *code[&role].first_key_value().expect("validated entry").0;
    let mut regs: [Value; 15] = std::array::from_fn(|_| Value::Unspecified);
    for (reg, input) in [Reg::D, Reg::S, Reg::N, Reg::C].into_iter().zip(arguments) {
        regs[reg as usize] = input;
    }
    let mut zero = None;
    let mut below = None;
    let mut cmov_sign: Option<Bv> = None;
    let mut cmov_above_equal: Option<Bv> = None;
    let mut cmov_nonzero: Option<Bv> = None;
    let mut vectors: [Option<[Byte; native::VECTOR_BYTES as usize]>; 2] = [None, None];
    // Linux process entry has an aligned stack and a writable return slot.
    // The SysV UpCommit entry has its caller's return address at rsp and an
    // exclusive stack frame below it. Only admitted push, pop and call use it.
    let mut continuations: Vec<(Role, usize)> = Vec::new();
    let mut call_result = [false; 15];
    let mut called_add = false;
    let mut saved = Vec::new();
    let (a, d, s, n) = (
        Reg::A as usize,
        Reg::D as usize,
        Reg::S as usize,
        Reg::N as usize,
    );
    let len = memory.len;
    for _ in 0..fuel {
        let unsupported = |message| {
            Diagnostic::machine(Status::Unsupported, "machine-state", role, pc, len, message)
        };
        let (op, next) = code[&role].get(&pc).ok_or_else(|| {
            Diagnostic::machine(
                Status::Refuted,
                "control-flow",
                role,
                pc,
                len,
                "execution leaves the entry",
            )
        })?;
        let mut next = *next;
        if matches!(
            op,
            Add | Sub
                | Test(_)
                | AddByte
                | Add32(..)
                | Add64(..)
                | Sub32(..)
                | Cmp32(..)
                | Test32(_)
                | Call(_)
                | VectorAdvance(_)
                | And32Imm(..)
                | Neg32(_)
                | Shr32(..)
                | Shr64(..)
                | Xor32(..)
                | Not32(_)
        ) {
            below = None;
            cmov_sign = None;
            cmov_above_equal = None;
            cmov_nonzero = None;
        }
        match *op {
            Mov(to, from) => {
                regs[to as usize] = regs[from as usize].clone();
                call_result[to as usize] = call_result[from as usize];
            }
            Imm(to, value) => {
                regs[to as usize] = Value::number(value.into());
                call_result[to as usize] = false;
            }
            Add | Sub => {
                regs[a] = regs[a]
                    .arithmetic(
                        &regs[s],
                        matches!(op, Sub),
                        u64::MAX,
                        pointer_arithmetic_limit(role, len, memory.scratch_len),
                        false,
                    )
                    .map_err(unsupported)?;
                call_result[a] = false;
                zero = regs[a].constant().ok().map(|value| value == 0);
            }
            Test(reg) => zero = Some(regs[reg as usize].constant().map_err(unsupported)? == 0),
            Inc32(reg) | Inc64(reg) => {
                // Width comes from the instruction, never the value's
                // internal representation.  Width-64 increments lift the
                // operand into the width-64 nonlinear algebra — zero-
                // extending exactly as the hardware's 32-bit instructions
                // zero the upper half — so carry past bit 31 is exact
                // rather than silently dropped or refused.
                let index = reg as usize;
                let width64 = matches!(op, Inc64(_));
                regs[index] = if width64
                    && matches!(&regs[index], Value::BitVector(expression) if expression.constant_value().is_none())
                {
                    regs[index]
                        .bitvector_add64(&Value::number(1))
                        .map_err(unsupported)?
                } else if matches!(regs[index], Value::BitVector(_)) && !width64 {
                    regs[index]
                        .bitvector_add32(&Value::number(1))
                        .map_err(unsupported)?
                } else {
                    // The mask is the instruction width, not the value's
                    // representation width: a 32-bit INC operates on the low
                    // half and zero-extends the result, which the u32 mask
                    // models exactly for every numeric representation —
                    // 0xffffffff + 1 is 0, not 0x100000000.
                    regs[index]
                        .arithmetic(
                            &Value::number(1),
                            false,
                            if width64 { u64::MAX } else { u32::MAX as u64 },
                            pointer_arithmetic_limit(role, len, memory.scratch_len),
                            false,
                        )
                        .map_err(unsupported)?
                };
                call_result[index] = false;
                // Valid regions do not wrap. For abstract bases, the zero flag
                // is unavailable rather than guessing the pointer's bits.
                zero = regs[index].constant().ok().map(|value| value == 0);
                // INC writes SF/ZF but deliberately preserves CF. Consequently
                // unsigned carry conditions such as cmovae remain valid across
                // this instruction, while sign/zero cmov conditions do not.
                cmov_sign = None;
                cmov_nonzero = None;
            }
            Dec32(reg) | Dec64(reg) => {
                let at = reg as usize;
                let width64 = matches!(op, Dec64(_));
                regs[at] = if width64
                    && matches!(&regs[at], Value::BitVector(expression) if expression.constant_value().is_none())
                {
                    regs[at]
                        .bitvector_sub64(&Value::number(1))
                        .map_err(unsupported)?
                } else if matches!(&regs[at], Value::BitVector(expression) if expression.constant_value().is_none())
                {
                    // Same dispatch as Inc32: input-dependent bitvectors
                    // decrement inside the width-32 nonlinear algebra —
                    // byte - 1 wraps mod 2^32 exactly as the hardware does.
                    regs[at]
                        .bitvector_sub32(&Value::number(1))
                        .map_err(unsupported)?
                } else {
                    // Same width rule as INC: a 32-bit DEC wraps at bit 31
                    // and zero-extends — 0 - 1 is 0x00000000ffffffff in the
                    // full register, never 0xffffffffffffffff.
                    regs[at]
                        .arithmetic(
                            &Value::number(1),
                            true,
                            if width64 { u64::MAX } else { u32::MAX as u64 },
                            pointer_arithmetic_limit(role, len, memory.scratch_len),
                            false,
                        )
                        .map_err(unsupported)?
                };
                call_result[at] = false;
                zero = regs[at].constant().ok().map(|value| value == 0);
                // DEC writes SF/ZF but preserves CF, exactly like INC.
                cmov_sign = None;
                cmov_nonzero = None;
            }
            Load => {
                let value = memory.load(&regs[s], 0, role, pc)?;
                regs[a] = if role.uses_nonlinear_bv() {
                    value.zero_extend_byte().map_err(unsupported)?
                } else {
                    value
                };
                call_result[a] = false;
            }
            LoadPreviousA => {
                if !role.is_png_average() {
                    return Err(unsupported(
                        "previous-row zero-extension load outside avg spans",
                    ));
                }
                let value = memory.load(&regs[n], 0, role, pc)?;
                regs[a] = value.zero_extend_byte().map_err(unsupported)?;
                call_result[a] = false;
            }
            LoadInputR8 => {
                if !(role.is_png_average() || matches!(role, Role::Custom(_))) {
                    return Err(unsupported("input zero-extension load outside avg spans"));
                }
                let value = memory.load(&regs[s], 0, role, pc)?;
                regs[Reg::R8 as usize] = value.zero_extend_byte().map_err(unsupported)?;
                call_result[Reg::R8 as usize] = false;
            }
            LoadOutputR8 => {
                if !role.is_png_average() {
                    return Err(unsupported("output zero-extension load outside avg spans"));
                }
                let value = memory.load(&regs[d], 0, role, pc)?;
                regs[Reg::R8 as usize] = value.zero_extend_byte().map_err(unsupported)?;
                call_result[Reg::R8 as usize] = false;
            }
            LoadByte {
                to,
                base,
                displacement,
            } => {
                if !(role.is_png_paeth()
                    || role.is_zlib_stored()
                    || (role.is_png_idat() || role.is_png_zlib_family())
                    || matches!(role, Role::Custom(_)))
                {
                    return Err(unsupported(
                        "zero-extending byte load outside paeth/zlib spans",
                    ));
                }
                let value = memory.load(&regs[base as usize], displacement.into(), role, pc)?;
                regs[to as usize] = value.zero_extend_byte().map_err(unsupported)?;
                call_result[to as usize] = false;
            }
            Store => memory.store(&regs[d], &regs[a], 0, role, pc)?,
            StoreDisp(displacement) => {
                memory.store(&regs[d], &regs[a], displacement.into(), role, pc)?
            }
            And32Imm(reg, mask) => {
                if !(role.is_crc32()
                    || role.is_png_idat()
                    || role.is_png_zlib_family()
                    || matches!(role, Role::Custom(_)))
                {
                    return Err(unsupported("bitwise AND outside crc32/png-idat spans"));
                }
                let index = reg as usize;
                regs[index] = if role.is_png_idat()
                    || role.is_png_zlib_family()
                    || matches!(role, Role::Custom(_))
                {
                    regs[index]
                        .bitvector_and32(&Value::number(mask.into()))
                        .map_err(unsupported)?
                } else {
                    regs[index]
                        .bitwise_and(&Value::number(mask.into()))
                        .map_err(unsupported)?
                };
                call_result[index] = false;
                zero = None;
            }
            Neg32(reg) => {
                let index = reg as usize;
                regs[index] = if role.is_crc32() {
                    regs[index].bitwise_negate().map_err(unsupported)?
                } else if matches!(role, Role::Custom(_))
                    || role.is_png_paeth()
                    || (role.is_png_idat() || role.is_png_zlib_family())
                {
                    regs[index].bitvector_neg32().map_err(unsupported)?
                } else {
                    return Err(unsupported("negation outside crc32_span or paeth_span"));
                };
                call_result[index] = false;
                zero = None;
            }
            Shr32(reg, shift) => {
                if !(role.is_crc32()
                    || role.is_png_average()
                    || role.is_zlib_stored()
                    || (role.is_png_idat() || role.is_png_zlib_family())
                    || matches!(role, Role::Custom(_)))
                {
                    return Err(unsupported(
                        "bitwise shift outside crc32/avg/zlib/png-idat spans",
                    ));
                }
                let index = reg as usize;
                regs[index] = if role.is_png_average()
                    || role.is_zlib_stored()
                    || (role.is_png_idat() || role.is_png_zlib_family())
                    || matches!(role, Role::Custom(_))
                {
                    regs[index]
                        .bitvector_shift_right(&Value::number(shift.into()))
                        .map_err(unsupported)?
                } else {
                    regs[index]
                        .bitwise_shift_right(&Value::number(shift.into()))
                        .map_err(unsupported)?
                };
                call_result[index] = false;
                zero = None;
            }
            Shr64(reg, shift) => {
                // The full-width shift strided division uses: exact
                // width-64 bitvector semantics in the custom fragment,
                // with the instruction width rather than the value shape
                // selecting the algebra.
                if !matches!(role, Role::Custom(_)) {
                    return Err(unsupported("full-width shift outside custom spans"));
                }
                let index = reg as usize;
                regs[index] = regs[index]
                    .bitvector_shift_right64(&Value::number(shift.into()))
                    .map_err(unsupported)?;
                call_result[index] = false;
                zero = None;
            }
            Xor32(to, from) => {
                let (to, from) = (to as usize, from as usize);
                if to == from {
                    // Architectural zeroing idiom: x^x = 0 is exact for every
                    // width and input-independent, so no nonlinear modeling is
                    // involved at all.  It is the scalar zero immediate in
                    // another encoding and belongs to the portable core every
                    // entry may use, regardless of role.
                    regs[to] = Value::number(0);
                } else {
                    if !(role.is_crc32()
                        || role.is_png_idat()
                        || role.is_png_zlib_family()
                        || matches!(role, Role::Custom(_)))
                    {
                        return Err(unsupported("bitwise XOR outside crc32/png-idat spans"));
                    }
                    regs[to] = if role.is_png_idat()
                        || role.is_png_zlib_family()
                        || matches!(role, Role::Custom(_))
                    {
                        regs[to].bitvector_xor32(&regs[from]).map_err(unsupported)?
                    } else {
                        regs[to].bitwise_xor(&regs[from]).map_err(unsupported)?
                    };
                }
                call_result[to] = false;
                zero = None;
            }
            Not32(reg) => {
                if !(role.is_crc32()
                    || matches!(role, Role::Custom(_))
                    || role.is_png_idat()
                    || role.is_png_zlib_family())
                {
                    return Err(unsupported("bitwise NOT outside crc32/png-idat spans"));
                }
                let index = reg as usize;
                regs[index] = if matches!(role, Role::Custom(_))
                    || role.is_png_idat()
                    || role.is_png_zlib_family()
                {
                    regs[index].bitvector_not32().map_err(unsupported)?
                } else {
                    regs[index].bitwise_not().map_err(unsupported)?
                };
                call_result[index] = false;
                zero = None;
            }
            Add64(to, from) => {
                // 64-bit register addition.  Width comes from the
                // instruction: bitvector-tracked operands lift into the
                // width-64 nonlinear algebra, zero-extending exactly like
                // the hardware zeroes upper halves on 32-bit writes, so
                // carry past bit 31 is exact rather than dropped.
                let (to, from) = (to as usize, from as usize);
                let nonconstant_bitvector = |value: &Value| matches!(value, Value::BitVector(expression) if expression.constant_value().is_none());
                regs[to] = if nonconstant_bitvector(&regs[to]) || nonconstant_bitvector(&regs[from])
                {
                    regs[to].bitvector_add64(&regs[from]).map_err(unsupported)?
                } else {
                    regs[to]
                        .arithmetic(
                            &regs[from],
                            false,
                            u64::MAX,
                            pointer_arithmetic_limit(role, len, memory.scratch_len),
                            false,
                        )
                        .map_err(unsupported)?
                };
                call_result[to] = false;
                zero = regs[to].constant().ok().map(|value| value == 0);
            }
            Sub64(to, from) => {
                // 64-bit register subtraction.  As with Add64, nonlinear
                // operands stay inside the width-exact bitvector algebra;
                // pointer-like numeric operands use the checked natural
                // arithmetic path.  Carry/sign cmov provenance is not yet
                // represented here, so those conditions become unavailable
                // rather than guessed.
                let (to, from) = (to as usize, from as usize);
                let nonconstant_bitvector = |value: &Value| matches!(value, Value::BitVector(expression) if expression.constant_value().is_none());
                regs[to] = if nonconstant_bitvector(&regs[to]) || nonconstant_bitvector(&regs[from])
                {
                    regs[to].bitvector_sub64(&regs[from]).map_err(unsupported)?
                } else {
                    regs[to]
                        .arithmetic(
                            &regs[from],
                            true,
                            u64::MAX,
                            pointer_arithmetic_limit(role, len, memory.scratch_len),
                            false,
                        )
                        .map_err(unsupported)?
                };
                call_result[to] = false;
                zero = regs[to].constant().ok().map(|value| value == 0);
                cmov_above_equal = None;
                cmov_sign = None;
                cmov_nonzero = None;
            }
            Add32(to, from) => {
                if !role.uses_nonlinear_bv() {
                    return Err(unsupported(
                        "nonlinear 32-bit addition outside avg/paeth/zlib spans",
                    ));
                }
                let (to, from) = (to as usize, from as usize);
                regs[to] = regs[to].bitvector_add32(&regs[from]).map_err(unsupported)?;
                call_result[to] = false;
                zero = None;
            }
            Sub32(to, from) => {
                let (to, from) = (to as usize, from as usize);
                regs[to] = regs[to].bitvector_sub32(&regs[from]).map_err(unsupported)?;
                call_result[to] = false;
                zero = None;
            }
            Mov32(to, from) => {
                regs[to as usize] = Value::BitVector(Box::new(
                    regs[from as usize].bitvector32().map_err(unsupported)?,
                ));
                call_result[to as usize] = call_result[from as usize];
            }
            Cmp32(left, right) => {
                let left = regs[left as usize].bitvector32().map_err(unsupported)?;
                let right = regs[right as usize].bitvector32().map_err(unsupported)?;
                cmov_above_equal = Some(Bv::ule32(&right, &left).map_err(unsupported)?);
                zero = if left == right {
                    Some(true)
                } else {
                    match (left.constant_value(), right.constant_value()) {
                        (Some(left), Some(right)) => Some(left == right),
                        _ => None,
                    }
                };
            }
            Test32(reg) => {
                let value = regs[reg as usize].bitvector32().map_err(unsupported)?;
                cmov_sign = Some(value.signbit32().map_err(unsupported)?);
                cmov_nonzero = Some(value.nonzero32().map_err(unsupported)?);
                zero = value.constant_value().map(|value| value == 0);
            }
            Cmov32(condition, to, from) => {
                let condition = match condition {
                    native::CmovCondition::Sign => cmov_sign.clone(),
                    native::CmovCondition::AboveEqual => cmov_above_equal.clone(),
                    native::CmovCondition::Nonzero => cmov_nonzero.clone(),
                }
                .ok_or_else(|| unsupported("undefined or input-independent flags at cmov"))?;
                let condition = Value::BitVector(Box::new(condition));
                let (to, from) = (to as usize, from as usize);
                regs[to] = condition
                    .bitvector_select32(&regs[from], &regs[to])
                    .map_err(unsupported)?;
                call_result[to] = false;
            }
            AddByte => {
                // MOVZX establishes that the high bits of RAX are zero.
                // A byte add may use this representation only on that path.
                let Value::Byte(lhs) = regs[a].clone() else {
                    return Err(unsupported("AL update requires known zero high bits"));
                };
                let rhs = memory
                    .load(&regs[n], 0, role, pc)?
                    .byte()
                    .map_err(unsupported)?;
                let byte = lhs.combine(&rhs, false);
                regs[a] = Value::Byte(byte);
                call_result[a] = false;
                zero = regs[a].constant().ok().map(|value| value == 0);
            }
            Push(reg) => {
                let stack_limit = match role {
                    Role::UpCommit => 8,
                    Role::Png2Span => 3,
                    Role::Custom(_) => 8,
                    _ => 0,
                };
                if saved.len() == stack_limit {
                    return Err(memory.fault(
                        "stack-bounds",
                        role,
                        pc,
                        "push outside the approved private stack frame",
                    ));
                }
                saved.push(regs[reg as usize].clone());
            }
            Pop(reg) => {
                regs[reg as usize] = saved.pop().ok_or_else(|| {
                    memory.fault(
                        "stack-bounds",
                        role,
                        pc,
                        "pop reaches the saved return address",
                    )
                })?;
                call_result[reg as usize] = false;
            }
            Jump(on_zero, to) => {
                if zero.ok_or_else(|| unsupported("undefined or symbolic ZF at branch"))? == on_zero
                {
                    next = to;
                }
            }
            Call(to) => {
                if matches!(role, Role::UpCommit | Role::Png2Span) {
                    if saved.len() % 2 != 1 {
                        return Err(memory.fault(
                            "abi-alignment",
                            role,
                            pc,
                            "SysV call requires a 16-byte aligned stack",
                        ));
                    }
                    let approved: &[Role] = if role == Role::UpCommit {
                        &[Role::UpSpan, Role::Copy]
                    } else {
                        &[Role::SubSpan, Role::PaethSpan]
                    };
                    let callee = approved
                        .iter()
                        .copied()
                        .find(|role| {
                            code[role]
                                .first_key_value()
                                .is_some_and(|(start, _)| *start == to)
                        })
                        .ok_or_else(|| {
                            memory.fault(
                                "call-target",
                                role,
                                pc,
                                "no approved contract for the actual call target",
                            )
                        })?;
                    let inputs = [
                        regs[d].clone(),
                        regs[s].clone(),
                        regs[n].clone(),
                        regs[Reg::C as usize].clone(),
                    ];
                    let arguments = if matches!(callee, Role::Copy | Role::SubSpan) {
                        &inputs[..3]
                    } else {
                        &inputs[..]
                    };
                    memory.callee(role, callee, arguments, pc)?;
                    regs = std::array::from_fn(|_| Value::Unspecified);
                    call_result = [false; 15];
                    zero = None;
                    below = None;
                    cmov_sign = None;
                    cmov_above_equal = None;
                    cmov_nonzero = None;
                } else if let Some(callee) = code.keys().copied().find(|candidate| {
                    matches!(candidate, Role::Custom(_))
                        && *candidate != role
                        && code[candidate]
                            .first_key_value()
                            .is_some_and(|(start, _)| *start == to)
                }) {
                    // Custom entries call one another by jumping to the
                    // callee entry exactly as the linker laid it out.
                    // Execution inlines the callee: the continuation stack
                    // carries the return point, register and memory state
                    // flow through untouched, so both concrete model runs
                    // and bounded verification see precisely the callee's
                    // real behavior - never an annotation.  Fuel bounds
                    // execution, so a recursive call cycle exhausts
                    // honestly instead of diverging.
                    continuations.push((role, next));
                    role = callee;
                    next = to;
                } else if role != Role::Start || !continuations.is_empty() || called_add {
                    return Err(unsupported("unmodeled call or stack alignment"));
                } else {
                    called_add = true;
                    continuations.push((Role::Start, next));
                    role = Role::Add;
                    next = to;
                }
            }
            Ret => {
                if let Some((caller, restore)) = continuations.pop() {
                    call_result[a] = true;
                    role = caller;
                    next = restore;
                } else {
                    if root == Role::Start {
                        return Err(Diagnostic::machine(
                            Status::Refuted,
                            "entry-return",
                            role,
                            pc,
                            len,
                            "Linux entry cannot return",
                        ));
                    }
                    if !saved.is_empty() {
                        return Err(memory.fault(
                            "stack-restore",
                            role,
                            pc,
                            "return address is not at the entry stack pointer",
                        ));
                    }
                    // The SysV ABI promise: callee-saved registers survive
                    // the call.  They enter as Unspecified — the caller's
                    // unknown values — so reaching return with anything
                    // else in them means the entry clobbered one without
                    // restoring it through the verified stack discipline.
                    if matches!(role, Role::Custom(_)) {
                        for reg in [Reg::B, Reg::R12, Reg::R13, Reg::R14, Reg::R15] {
                            if !matches!(regs[reg as usize], Value::Unspecified) {
                                return Err(Diagnostic::machine(
                                    Status::Refuted,
                                    "callee-saved",
                                    role,
                                    pc,
                                    len,
                                    "SysV entry does not preserve a callee-saved register",
                                ));
                            }
                        }
                    }
                    memory.finish(root, pc)?;
                    let actual = if root == Role::Add {
                        Some(regs[a].word().map_err(unsupported)?)
                    } else {
                        None
                    };
                    let result32 = match root {
                        Role::Custom(name)
                            if crate::registry::entry(name).is_some_and(|entry| {
                                entry.spec.abi == crate::spec::Abi::InputLen
                            }) =>
                        {
                            // The value is a width-64 register architecturally;
                            // the contract speaks about its low half, which is
                            // exactly what bitvector32 truncates to.
                            Some(regs[a].bitvector32().map_err(unsupported)?)
                        }
                        _ => None,
                    };
                    return Ok(ResultValue {
                        actual,
                        result32,
                        memory,
                        offset: pc,
                        termination: Termination::Return,
                    });
                }
            }
            Syscall => {
                if role != Role::Start
                    || !continuations.is_empty()
                    || regs[a].constant().map_err(unsupported)? != 60
                {
                    return Err(unsupported(
                        "only Linux exit from the startup entry is supported",
                    ));
                }
                if !call_result[d] {
                    return Err(Diagnostic::machine(
                        Status::Refuted,
                        "entry-call-result",
                        role,
                        pc,
                        len,
                        "Linux exit status must come from the reached add entry's return value",
                    ));
                }
                let result = regs[d].constant().map_err(unsupported)? & 255;
                return Ok(ResultValue {
                    actual: Some(Word::literal(result)),
                    result32: None,
                    memory,
                    offset: pc,
                    termination: Termination::Return,
                });
            }
            Nop => {}
            VectorCompare => {
                let value = regs[Reg::C as usize].constant().map_err(unsupported)?;
                below = Some(value < native::VECTOR_BYTES);
                zero = Some(value == native::VECTOR_BYTES);
            }
            VectorJump {
                below: conditional,
                to,
            } => {
                if !conditional
                    || below.ok_or_else(|| unsupported("undefined carry flag at vector branch"))?
                {
                    next = to;
                }
            }
            VectorLoad { bank, base } => {
                let mut lanes: [Byte; native::VECTOR_BYTES as usize] =
                    std::array::from_fn(|_| Byte::literal(0));
                for (i, lane) in lanes.iter_mut().enumerate() {
                    *lane = memory
                        .load(&regs[base as usize], i as i64, role, pc)?
                        .byte()
                        .map_err(unsupported)?;
                }
                vectors[bank] = Some(lanes);
            }
            VectorStore => {
                let lanes = vectors[0]
                    .clone()
                    .ok_or_else(|| unsupported("uninitialized XMM0"))?;
                let (_, offset) = memory.address(&regs[d], true, 0, role, pc)?;
                memory.vector_spans.push((pc, offset));
                for (i, lane) in lanes.into_iter().enumerate() {
                    memory.store(&regs[d], &Value::Byte(lane), i as i64, role, pc)?;
                }
            }
            VectorAdd { subtract } => {
                let mut lanes = vectors[0]
                    .clone()
                    .ok_or_else(|| unsupported("uninitialized XMM0"))?;
                let rhs = vectors[1]
                    .clone()
                    .ok_or_else(|| unsupported("uninitialized XMM1"))?;
                for (l, r) in lanes.iter_mut().zip(rhs.iter()) {
                    *l = l.combine(r, subtract);
                }
                vectors[0] = Some(lanes);
            }
            VectorAdvance(reg) => {
                let i = reg as usize;
                regs[i] = regs[i]
                    .arithmetic(
                        &Value::number(native::VECTOR_BYTES),
                        reg == Reg::C,
                        u64::MAX,
                        pointer_arithmetic_limit(role, len, memory.scratch_len),
                        false,
                    )
                    .map_err(unsupported)?;
                zero = regs[i].constant().ok().map(|value| value == 0);
                call_result[i] = false;
            }
            NearJump(branch, to) => {
                if !(role.is_crc32()
                    || role.is_png_nonlinear()
                    || (role.is_png_idat() || role.is_png_zlib_family())
                    || matches!(role, Role::Custom(_)))
                {
                    return Err(unsupported("no proof semantics for this near branch"));
                }
                if branch == native::Branch::Always {
                    next = to;
                } else if matches!(branch, native::Branch::Zero | native::Branch::Nonzero) {
                    let zero =
                        zero.ok_or_else(|| unsupported("undefined or symbolic ZF at branch"))?;
                    if zero == (branch == native::Branch::Zero) {
                        next = to;
                    }
                } else if matches!(role, Role::Custom(_))
                    && matches!(branch, native::Branch::Below | native::Branch::AboveEqual)
                {
                    // cmp32 records CF-clear exactly as unsigned
                    // right <= left.  Bounded control flow must be
                    // input-independent, so the condition has to evaluate
                    // to the comparison constructor's zero/one constant;
                    // a genuinely symbolic unsigned branch remains
                    // unsupported rather than case-split silently here.
                    let clear = cmov_above_equal
                        .as_ref()
                        .and_then(|condition| condition.constant_value())
                        .ok_or_else(|| {
                            unsupported("undefined or symbolic CF at unsigned branch")
                        })?;
                    let above_equal = clear != 0;
                    if above_equal == (branch == native::Branch::AboveEqual) {
                        next = to;
                    }
                } else {
                    return Err(unsupported("no proof semantics for this near branch"));
                }
            }
            Stream(_) => {
                return Err(unsupported("no proof semantics for stream instruction"));
            }
        }
        pc = next;
    }
    Err(Diagnostic::machine(
        Status::Unknown,
        "termination",
        role,
        pc,
        len,
        "instruction budget exhausted with a live path",
    ))
}

fn wasm_run(
    code: &wasm::Code,
    root: Role,
    mut locals: Vec<Value>,
    memory: Memory,
    fuel: usize,
) -> Run<ResultValue> {
    use wasm::Op::*;
    let mut memory = memory;
    if memory.len > CAP {
        return Err(Diagnostic::machine(
            Status::Unsupported,
            "machine-state",
            root,
            0,
            memory.len,
            "length exceeds the modeled memory capacity",
        ));
    }
    let mut stack: Vec<Value> = Vec::new();
    let mut pc = 0;
    let len = memory.len;
    if root.is_crc32() {
        // WebAssembly value locals are zero initialized. The two CRC work
        // locals follow the three i32 parameters.
        locals.resize(5, Value::number(0));
    }
    if root.is_png_paeth() {
        locals.resize(11, Value::number(0));
    }
    if root.is_zlib_stored() || (root.is_png_idat() || root.is_png_zlib_family()) {
        locals.resize(15, Value::number(0));
    }
    if matches!(root, Role::Custom(_)) {
        // Custom entries declare their own locals, zero initialized like every
        // WebAssembly local.  The decoder has already validated every index
        // against the artifact's declarations, so covering the largest index
        // the code references reproduces the declared frame exactly.
        let highest = code
            .iter()
            .filter_map(|insn| match insn.op {
                Get(i) | Set(i) | Tee(i) => Some(i),
                _ => None,
            })
            .max();
        if let Some(index) = highest {
            if index + 1 > locals.len() {
                locals.resize(index + 1, Value::number(0));
            }
        }
    }
    for _ in 0..fuel {
        let insn = &code[pc];
        let at = insn.offset;
        let unsupported = |message| {
            Diagnostic::machine(Status::Unsupported, "machine-state", root, at, len, message)
        };
        let pop = |stack: &mut Vec<Value>| {
            stack
                .pop()
                .ok_or_else(|| unsupported("invalid operand stack"))
        };
        let mut next = pc + 1;
        match insn.op {
            Get(i) => stack.push(locals[i].clone()),
            Set(i) => locals[i] = pop(&mut stack)?,
            Tee(i) => {
                locals[i] = stack
                    .last()
                    .ok_or_else(|| unsupported("invalid operand stack"))?
                    .clone()
            }
            I32Const(n) => stack.push(Value::number(n.into())),
            I32Add | I32Sub | I64Add | I64Sub => {
                let rhs = pop(&mut stack)?;
                let lhs = pop(&mut stack)?;
                let mask = if matches!(insn.op, I32Add | I32Sub) {
                    u32::MAX as u64
                } else {
                    u64::MAX
                };
                let replicated = matches!(insn.op, I32Sub)
                    .then(|| lhs.zero_sub_replication(&rhs))
                    .flatten();
                let v = if let Some(value) = replicated {
                    value
                } else if root.uses_nonlinear_bv()
                    && matches!(insn.op, I32Add)
                    && (matches!(lhs, Value::BitVector(_)) || matches!(rhs, Value::BitVector(_)))
                {
                    lhs.bitvector_add32(&rhs).map_err(unsupported)?
                } else if (root.is_png_paeth()
                    || root.is_zlib_stored()
                    || matches!(root, Role::Custom(_))
                    || (root.is_png_idat() || root.is_png_zlib_family()))
                    && matches!(insn.op, I32Sub)
                    && (matches!(lhs, Value::BitVector(_)) || matches!(rhs, Value::BitVector(_)))
                {
                    lhs.bitvector_sub32(&rhs).map_err(unsupported)?
                } else {
                    lhs.arithmetic(
                        &rhs,
                        matches!(insn.op, I32Sub | I64Sub),
                        mask,
                        pointer_arithmetic_limit(root, len, memory.scratch_len),
                        true,
                    )
                    .map_err(unsupported)?
                };
                stack.push(v);
            }
            I32And | I32Xor | I32ShrU => {
                if (root.is_png_average()
                    || root.is_zlib_stored()
                    || matches!(root, Role::Custom(_))
                    || (root.is_png_idat() || root.is_png_zlib_family()))
                    && matches!(insn.op, I32ShrU)
                {
                    let rhs = pop(&mut stack)?;
                    let lhs = pop(&mut stack)?;
                    let value = lhs.bitvector_shift_right(&rhs).map_err(unsupported)?;
                    stack.push(value);
                } else {
                    if !(root.is_crc32()
                        || root.is_png_idat()
                        || root.is_png_zlib_family()
                        || matches!(root, Role::Custom(_)))
                    {
                        return Err(unsupported(
                            "bitwise i32 operation outside crc32/png-idat spans",
                        ));
                    }
                    let rhs = pop(&mut stack)?;
                    let lhs = pop(&mut stack)?;
                    let value = if root.is_png_idat()
                        || root.is_png_zlib_family()
                        || matches!(root, Role::Custom(_))
                    {
                        match insn.op {
                            I32And => lhs.bitvector_and32(&rhs),
                            I32Xor => lhs.bitvector_xor32(&rhs),
                            _ => lhs.bitvector_shift_right(&rhs),
                        }
                    } else {
                        match insn.op {
                            I32And => lhs.bitwise_and(&rhs),
                            I32Xor => lhs.bitwise_xor(&rhs),
                            _ => lhs.bitwise_shift_right(&rhs),
                        }
                    }
                    .map_err(unsupported)?;
                    stack.push(value);
                }
            }
            I32LeU => {
                if !(root.is_png_paeth()
                    || root.is_zlib_stored()
                    || (root.is_png_idat() || root.is_png_zlib_family())
                    || matches!(root, Role::Custom(_)))
                {
                    return Err(unsupported(
                        "unsigned comparison outside paeth/zlib/png-idat spans",
                    ));
                }
                let rhs = pop(&mut stack)?;
                let lhs = pop(&mut stack)?;
                let lhs = lhs.bitvector32().map_err(unsupported)?;
                let rhs = rhs.bitvector32().map_err(unsupported)?;
                stack.push(Value::BitVector(Box::new(
                    Bv::ule32(&lhs, &rhs).map_err(unsupported)?,
                )));
            }
            I32LtU => {
                if !matches!(root, Role::Custom(_)) {
                    return Err(unsupported(
                        "strict unsigned comparison outside custom entries",
                    ));
                }
                let rhs = pop(&mut stack)?;
                let lhs = pop(&mut stack)?;
                let lhs = lhs.bitvector32().map_err(unsupported)?;
                let rhs = rhs.bitvector32().map_err(unsupported)?;
                stack.push(Value::BitVector(Box::new(
                    Bv::ult32(&lhs, &rhs).map_err(unsupported)?,
                )));
            }
            Select => {
                if !(root.is_png_paeth()
                    || root.is_zlib_stored()
                    || (root.is_png_idat() || root.is_png_zlib_family())
                    || matches!(root, Role::Custom(_)))
                {
                    return Err(unsupported(
                        "dataflow select outside paeth/zlib/png-idat spans",
                    ));
                }
                let condition = pop(&mut stack)?;
                let otherwise = pop(&mut stack)?;
                let then = pop(&mut stack)?;
                stack.push(
                    condition
                        .bitvector_select32(&then, &otherwise)
                        .map_err(unsupported)?,
                );
            }
            I32Eqz => {
                let value = pop(&mut stack)?.constant().map_err(unsupported)?;
                stack.push(Value::number(u64::from(value == 0)));
            }
            Load8(disp) => {
                let addr = pop(&mut stack)?;
                let value = memory.load(&addr, i64::from(disp), root, at)?;
                stack.push(if root.uses_nonlinear_bv() {
                    value.zero_extend_byte().map_err(unsupported)?
                } else {
                    value
                });
            }
            Store8(disp) => {
                let value = pop(&mut stack)?;
                let addr = pop(&mut stack)?;
                memory.store(&addr, &value, i64::from(disp), root, at)?;
            }
            If(to) => {
                if pop(&mut stack)?.constant().map_err(unsupported)? == 0 {
                    next = to;
                }
            }
            BrIf(to) => {
                if pop(&mut stack)?.constant().map_err(unsupported)? != 0 {
                    next = to;
                }
            }
            Call(callee) => {
                let count = if matches!(
                    callee,
                    Role::Copy | Role::SubSpan | Role::Sub4Span | Role::Png2Span
                ) {
                    3
                } else {
                    4
                };
                let from = stack
                    .len()
                    .checked_sub(count)
                    .ok_or_else(|| unsupported("missing Wasm call operands"))?;
                memory.callee(root, callee, &stack[from..], at)?;
                stack.truncate(from);
            }
            CallImport(import) => {
                match import {
                    HostImport::FdWrite => {
                        let argument = |value: Value| -> Run<u32> {
                            let number = value.constant().map_err(unsupported)?;
                            u32::try_from(number).map_err(|_| {
                                unsupported("WASI fd_write scalar argument exceeds u32")
                            })
                        };
                        let nwritten = argument(pop(&mut stack)?)?;
                        let iovs_len = argument(pop(&mut stack)?)?;
                        let iovs = argument(pop(&mut stack)?)?;
                        let fd = argument(pop(&mut stack)?)?;
                        memory.host_events.push((
                            at,
                            HostEvent::WasiFdWrite {
                                fd,
                                iovs,
                                iovs_len,
                                nwritten,
                            },
                        ));
                        // The host oracle for this run is one concrete, valid
                        // Preview1 errno tag. It is zero-extended into the i32
                        // result and may therefore be observed by arithmetic or
                        // control flow. Derivation enumerates the complete closed
                        // errno domain instead of leaving this value unspecified.
                        let errno = memory.wasi_errno.ok_or_else(|| {
                            unsupported("WASI fd_write host errno oracle is missing")
                        })?;
                        stack.push(Value::number(u64::from(errno.get())));
                    }
                }
            }
            Unreachable => {
                // WebAssembly unreachable is an explicit trap outcome, never an
                // assumption that discards or prunes the execution path.
                return Ok(ResultValue {
                    actual: None,
                    result32: None,
                    memory,
                    offset: at,
                    termination: Termination::Trap,
                });
            }
            Drop => {
                pop(&mut stack)?;
            }
            Return => {
                memory.finish(root, at)?;
                let actual = if root == Role::Add {
                    Some(pop(&mut stack)?.word().map_err(unsupported)?)
                } else {
                    None
                };
                let result32 = match root {
                    Role::Custom(name)
                        if crate::registry::entry(name)
                            .is_some_and(|entry| entry.spec.abi == crate::spec::Abi::InputLen) =>
                    {
                        Some(pop(&mut stack)?.bitvector32().map_err(unsupported)?)
                    }
                    _ => None,
                };
                return Ok(ResultValue {
                    actual,
                    result32,
                    memory,
                    offset: at,
                    termination: Termination::Return,
                });
            }
            Loop | End | Nop => {}
            Const64(_) | WordMemory { .. } | StreamNumber(_) => {
                return Err(unsupported("no proof semantics for stream instruction"));
            }
        }
        pc = next;
    }
    let at = code
        .get(pc)
        .map_or_else(|| code.last().unwrap().offset, |op| op.offset);
    Err(Diagnostic::machine(
        Status::Unknown,
        "termination",
        root,
        at,
        len,
        "instruction budget exhausted with a live path",
    ))
}

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CodeRange {
    pub offset: usize,
    pub end: usize,
}
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DirectCall {
    pub entry: Role,
    pub offset: usize,
    pub callee: Role,
}

pub fn region_map(program: &Program) -> (BTreeMap<Role, CodeRange>, Vec<DirectCall>) {
    let mut calls = Vec::new();
    let entries = match program {
        Program::Native(roles) => {
            let starts: BTreeMap<_, _> = roles
                .iter()
                .map(|(&role, body)| (*body.first_key_value().unwrap().0, role))
                .collect();
            roles
                .iter()
                .map(|(&entry, body)| {
                    for (&offset, (op, _)) in body {
                        if let native::Op::Call(target) = op {
                            calls.push(DirectCall {
                                offset,
                                entry,
                                callee: starts[target],
                            });
                        }
                    }
                    (
                        entry,
                        CodeRange {
                            offset: *body.first_key_value().unwrap().0,
                            end: body.last_key_value().unwrap().1.1,
                        },
                    )
                })
                .collect()
        }
        Program::Wasm(roles) => roles
            .iter()
            .map(|(&entry, body)| {
                calls.extend(body.iter().filter_map(|instruction| match instruction.op {
                    wasm::Op::Call(callee) => Some(DirectCall {
                        entry,
                        offset: instruction.offset,
                        callee,
                    }),
                    _ => None,
                }));
                // The expression's final end opcode occupies one byte.
                (
                    entry,
                    CodeRange {
                        offset: body[0].offset,
                        end: body.last().unwrap().offset + 1,
                    },
                )
            })
            .collect(),
    };
    (entries, calls)
}

impl Program {
    fn run(&self, role: Role, len: usize, fuel: usize) -> Run<ResultValue> {
        self.run_with(role, arguments(role, len), Memory::new(len), fuel)
    }

    fn run_wasi(&self, errno: Errno, fuel: usize) -> Run<ResultValue> {
        let mut memory = Memory::new(0);
        memory.wasi_errno = Some(errno);
        self.run_with(Role::WasiStart, Vec::new(), memory, fuel)
    }

    fn run_with(
        &self,
        role: Role,
        args: Vec<Value>,
        memory: Memory,
        fuel: usize,
    ) -> Run<ResultValue> {
        match self {
            Self::Native(code) => native_run(code, role, args, memory, fuel),
            Self::Wasm(code) => wasm_run(&code[&role], role, args, memory, fuel),
        }
    }

    pub fn capacity(&self) -> usize {
        let composite = match self {
            Self::Native(code) => {
                code.keys().any(|role| matches!(role, Role::Custom(_)))
                    || code.contains_key(&Role::UpCommit)
                    || code.contains_key(&Role::SubSpan)
                    || code.contains_key(&Role::Sub4Span)
                    || code.contains_key(&Role::AvgSpan)
                    || code.contains_key(&Role::PaethSpan)
                    || code.contains_key(&Role::Avg4Span)
                    || code.contains_key(&Role::Paeth4Span)
                    || code.contains_key(&Role::Png2Span)
                    || code.contains_key(&Role::Crc32Span)
                    || code.contains_key(&Role::Crc32ChunkSpan)
                    || code.contains_key(&Role::ZlibStoredSpan)
                    || code.contains_key(&Role::Zlib2Span)
                    || code.contains_key(&Role::PngIdatSpan)
                    || code.contains_key(&Role::PngZlibSpan)
                    || code.contains_key(&Role::PngZlib2Span)
                    || code.contains_key(&Role::PngZlibSplitSpan)
                    || code.contains_key(&Role::PngZlib3Span)
                    || code.contains_key(&Role::PngZlib4Span)
            }
            Self::Wasm(code) => {
                code.keys().any(|role| matches!(role, Role::Custom(_)))
                    || code.contains_key(&Role::UpCommit)
                    || code.contains_key(&Role::SubSpan)
                    || code.contains_key(&Role::Sub4Span)
                    || code.contains_key(&Role::AvgSpan)
                    || code.contains_key(&Role::PaethSpan)
                    || code.contains_key(&Role::Avg4Span)
                    || code.contains_key(&Role::Paeth4Span)
                    || code.contains_key(&Role::Png2Span)
                    || code.contains_key(&Role::Crc32Span)
                    || code.contains_key(&Role::Crc32ChunkSpan)
                    || code.contains_key(&Role::ZlibStoredSpan)
                    || code.contains_key(&Role::Zlib2Span)
                    || code.contains_key(&Role::PngIdatSpan)
                    || code.contains_key(&Role::PngZlibSpan)
                    || code.contains_key(&Role::PngZlib2Span)
                    || code.contains_key(&Role::PngZlibSplitSpan)
                    || code.contains_key(&Role::PngZlib3Span)
                    || code.contains_key(&Role::PngZlib4Span)
            }
        };
        if composite { CAP } else { Stage::P0.capacity() }
    }

    fn buffer_claims(
        &self,
        role: Role,
        len: usize,
        fuel: usize,
    ) -> Run<(ResultValue, Vec<Obligation>)> {
        let value = self.run(role, len, fuel)?;
        let capacity = self.capacity();
        let mut result = Vec::new();
        if let Role::Custom(name) = role {
            // The expected expressions come from the entry's contract
            // specification rather than from verifier code.  Lowering uses
            // the same canonical constructors as the machine model, so the
            // evidence checker's structural equality rule applies unchanged.
            let entry = crate::registry::entry(name).ok_or_else(|| {
                Diagnostic::error(
                    Status::Error,
                    "custom-entry",
                    format!("custom entry {name} is not registered"),
                )
            })?;
            if entry.spec.abi == crate::spec::Abi::InputLen {
                // Integer-returning entries are compared lane by lane, the
                // same decomposition the spec itself uses when it stores a
                // width-32 result into memory bytes.  Four byte-level claims
                // are exactly as strong as one word-level claim, and they
                // reuse the byte comparison wire shape unchanged.
                let expected32 = entry
                    .spec
                    .result_at(len)
                    .map_err(|error| {
                        Diagnostic::machine(
                            Status::Unsupported,
                            "specification",
                            role,
                            value.offset,
                            len,
                            &error,
                        )
                    })?
                    .expect("input-len specs carry a result declaration");
                let actual32 = value.result32.clone().ok_or_else(|| {
                    Diagnostic::machine(
                        Status::Unsupported,
                        "bitvector-value",
                        role,
                        value.offset,
                        len,
                        "exit value of an integer-returning entry is not a width-32 bitvector",
                    )
                })?;
                let offset = value.offset;
                for lane in 0..4u32 {
                    // Width-32 inputs make the shift/truncation composition
                    // total; a width mismatch here would mean the capture or
                    // the spec lowering broke its own width discipline.
                    let lane_of = |bv: &Bv| -> Run<Bv> {
                        bv.shr32(8 * lane)
                            .and_then(|shifted| shifted.trunc8())
                            .map_err(|error| {
                                Diagnostic::machine(
                                    Status::Error,
                                    "bitvector-lane",
                                    role,
                                    offset,
                                    len,
                                    error,
                                )
                            })
                    };
                    result.push(Obligation {
                        id: format!("{}.length-{len}.bv-result-lane-{lane}", role.name()),
                        entry: role,
                        offset: value.offset,
                        length: Some(len),
                        claim: Claim::BvByte {
                            actual: lane_of(&actual32)?,
                            expected: lane_of(&expected32)?,
                        },
                    });
                }
                return Ok((value, result));
            }
            for at in 0..CAP {
                let expected = entry.spec.output(len, at).map_err(|error| {
                    Diagnostic::machine(
                        Status::Unsupported,
                        "specification",
                        role,
                        value.offset,
                        len,
                        &error,
                    )
                })?;
                let actual = value.memory.output[at].bitvector().map_err(|error| {
                    Diagnostic::machine(
                        Status::Unsupported,
                        "bitvector-value",
                        role,
                        value.offset,
                        len,
                        error,
                    )
                })?;
                result.push(Obligation {
                    id: format!("{}.length-{len}.bv-byte-{at}", role.name()),
                    entry: role,
                    offset: value.offset,
                    length: Some(len),
                    claim: Claim::BvByte { actual, expected },
                });
            }
            return Ok((value, result));
        }
        if role.is_crc32() {
            // The CRC contract uses a physical 64-byte output buffer but a
            // fixed four-byte little-endian result. Bytes 4..64 must retain
            // their prior physical contents for every input length 0..=64.
            let expected = crate::bits::crc32_output(len);
            for at in 0..CAP {
                let (name, claim) = if at < CRC32_OUTPUT_BYTES {
                    let actual = value.memory.output[at].bits().map_err(|error| {
                        Diagnostic::machine(
                            Status::Unsupported,
                            "bit-value",
                            role,
                            value.offset,
                            len,
                            error,
                        )
                    })?;
                    (
                        "bit-byte",
                        Claim::BitByte {
                            actual,
                            expected: expected[at].clone(),
                        },
                    )
                } else {
                    let actual = value.memory.output[at].affine().map_err(|error| {
                        Diagnostic::machine(
                            Status::Unsupported,
                            "byte-value",
                            role,
                            value.offset,
                            len,
                            error,
                        )
                    })?;
                    (
                        "byte",
                        Claim::Byte {
                            actual,
                            expected: Byte::from_region(Region::Output, at),
                        },
                    )
                };
                result.push(Obligation {
                    id: format!("{}.length-{len}.{name}-{at}", role.name()),
                    entry: role,
                    offset: value.offset,
                    length: Some(len),
                    claim,
                });
            }
            return Ok((value, result));
        }
        if role == Role::Png2Span {
            if len != PNG2_ROW_WIDTH {
                return Err(value.memory.fault(
                    "length-domain",
                    role,
                    value.offset,
                    "png2_span is defined only for row width 16",
                ));
            }
            for at in 0..CAP {
                let expected = if at < PNG2_OUTPUT_BYTES {
                    crate::bits::png2_sub_paeth_output(at)
                } else {
                    Bv::atom8(Region::Output, at)
                };
                let actual = value.memory.output[at].bitvector().map_err(|error| {
                    Diagnostic::machine(
                        Status::Unsupported,
                        "bitvector-value",
                        role,
                        value.offset,
                        len,
                        error,
                    )
                })?;
                result.push(Obligation {
                    id: format!("{}.length-{len}.bv-byte-{at}", role.name()),
                    entry: role,
                    offset: value.offset,
                    length: Some(len),
                    claim: Claim::BvByte { actual, expected },
                });
            }
            for site in &value.memory.calls {
                result.push(Obligation {
                    id: format!("{}.length-{len}.callee-{}", role.name(), site.callee.name()),
                    entry: role,
                    offset: site.offset,
                    length: Some(len),
                    claim: Claim::Callee { role: site.callee },
                });
            }
            return Ok((value, result));
        }
        if role == Role::PngIdatSpan {
            if !(PNG_IDAT_MIN_LEN..=PNG_IDAT_MAX_LEN).contains(&len) {
                return Err(value.memory.fault(
                    "length-domain",
                    role,
                    value.offset,
                    "png_idat_span is defined only for len in 12..=28",
                ));
            }
            for at in 0..CAP {
                let expected = if at < PNG_IDAT_OUTPUT_BYTES {
                    crate::bits::png_idat_output(len - PNG_IDAT_MIN_LEN, at)
                } else {
                    Bv::atom8(Region::Output, at)
                };
                let actual = value.memory.output[at].bitvector().map_err(|error| {
                    Diagnostic::machine(
                        Status::Unsupported,
                        "bitvector-value",
                        role,
                        value.offset,
                        len,
                        error,
                    )
                })?;
                result.push(Obligation {
                    id: format!("{}.length-{len}.bv-byte-{at}", role.name()),
                    entry: role,
                    offset: value.offset,
                    length: Some(len),
                    claim: Claim::BvByte { actual, expected },
                });
            }
            return Ok((value, result));
        }
        if role.is_png_zlib_family() {
            let (min, max, message) = if role == Role::PngZlibSpan {
                (
                    PNG_ZLIB_MIN_LEN,
                    PNG_ZLIB_MAX_LEN,
                    "png_zlib_span is defined only for len in 23..=39",
                )
            } else if role == Role::PngZlib2Span {
                (
                    PNG_ZLIB2_MIN_LEN,
                    PNG_ZLIB2_MAX_LEN,
                    "png_zlib2_span is defined only for len in 36..=44",
                )
            } else if role == Role::PngZlibSplitSpan {
                (
                    PNG_ZLIB_SPLIT_MIN_LEN,
                    PNG_ZLIB_SPLIT_MAX_LEN,
                    "png_zlib_split_span is defined only for len in 36..=51",
                )
            } else if role == Role::PngZlib3Span {
                (
                    PNG_ZLIB3_MIN_LEN,
                    PNG_ZLIB3_MAX_LEN,
                    "png_zlib3_span is defined only for len in 47..=63",
                )
            } else if role == Role::PngZlib4Span {
                (
                    PNG_ZLIB4_MIN_LEN,
                    PNG_ZLIB4_MAX_LEN,
                    "png_zlib4_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImageZlibSpan {
                (
                    PNG_IMAGE_ZLIB_MIN_LEN,
                    PNG_IMAGE_ZLIB_MAX_LEN,
                    "png_image_zlib_span is defined only for len in 58..=64",
                )
            } else if role == Role::PngImageFilter1ZlibSpan {
                (
                    PNG_IMAGE_FILTER1_ZLIB_MIN_LEN,
                    PNG_IMAGE_FILTER1_ZLIB_MAX_LEN,
                    "png_image_filter1_zlib_span is defined only for len in 58..=64",
                )
            } else if role == Role::PngImageFilter3ZlibSpan {
                (
                    PNG_IMAGE_FILTER3_ZLIB_MIN_LEN,
                    PNG_IMAGE_FILTER3_ZLIB_MAX_LEN,
                    "png_image_filter3_zlib_span is defined only for len in 58..=64",
                )
            } else if role == Role::PngImageFilter2Rows2ZlibSpan {
                (
                    PNG_IMAGE_FILTER2_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_FILTER2_ROWS2_ZLIB_MAX_LEN,
                    "png_image_filter2_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImageSubUpRows2ZlibSpan {
                (
                    PNG_IMAGE_SUB_UP_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_SUB_UP_ROWS2_ZLIB_MAX_LEN,
                    "png_image_sub_up_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImageSubAvgRows2ZlibSpan {
                (
                    PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_MAX_LEN,
                    "png_image_sub_avg_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImageUpPaethRows2ZlibSpan {
                (
                    PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_MAX_LEN,
                    "png_image_up_paeth_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImageSubPaethRows2ZlibSpan {
                (
                    PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_MAX_LEN,
                    "png_image_sub_paeth_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImageUpAvgRows2ZlibSpan {
                (
                    PNG_IMAGE_UP_AVG_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_UP_AVG_ROWS2_ZLIB_MAX_LEN,
                    "png_image_up_avg_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImageAvgPaethRows2ZlibSpan {
                (
                    PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_MAX_LEN,
                    "png_image_avg_paeth_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImageSubSubRows2ZlibSpan {
                (
                    PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_MAX_LEN,
                    "png_image_sub_sub_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImageAvgAvgRows2ZlibSpan {
                (
                    PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_MAX_LEN,
                    "png_image_avg_avg_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImagePaethPaethRows2ZlibSpan {
                (
                    PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_MAX_LEN,
                    "png_image_paeth_paeth_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImageUpSubRows2ZlibSpan {
                (
                    PNG_IMAGE_UP_SUB_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_UP_SUB_ROWS2_ZLIB_MAX_LEN,
                    "png_image_up_sub_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImageAvgSubRows2ZlibSpan {
                (
                    PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_MAX_LEN,
                    "png_image_avg_sub_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImageAvgUpRows2ZlibSpan {
                (
                    PNG_IMAGE_AVG_UP_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_AVG_UP_ROWS2_ZLIB_MAX_LEN,
                    "png_image_avg_up_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImagePaethSubRows2ZlibSpan {
                (
                    PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_MAX_LEN,
                    "png_image_paeth_sub_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else if role == Role::PngImagePaethUpRows2ZlibSpan {
                (
                    PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_MAX_LEN,
                    "png_image_paeth_up_rows2_zlib_span is defined only for len in 60..=64",
                )
            } else {
                (
                    PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_MIN_LEN,
                    PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_MAX_LEN,
                    "png_image_paeth_avg_rows2_zlib_span is defined only for len in 60..=64",
                )
            };
            if !(min..=max).contains(&len) {
                return Err(value
                    .memory
                    .fault("length-domain", role, value.offset, message));
            }
            let output_bytes = if role == Role::PngZlibSpan {
                PNG_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngZlib2Span {
                PNG_ZLIB2_OUTPUT_BYTES
            } else if role == Role::PngZlibSplitSpan {
                PNG_ZLIB_SPLIT_OUTPUT_BYTES
            } else if role == Role::PngZlib3Span {
                PNG_ZLIB3_OUTPUT_BYTES
            } else if role == Role::PngZlib4Span {
                PNG_ZLIB4_OUTPUT_BYTES
            } else if role == Role::PngImageZlibSpan {
                PNG_IMAGE_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageFilter1ZlibSpan {
                PNG_IMAGE_FILTER1_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageFilter3ZlibSpan {
                PNG_IMAGE_FILTER3_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageFilter2Rows2ZlibSpan {
                PNG_IMAGE_FILTER2_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageSubUpRows2ZlibSpan {
                PNG_IMAGE_SUB_UP_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageSubAvgRows2ZlibSpan {
                PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageUpPaethRows2ZlibSpan {
                PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageSubPaethRows2ZlibSpan {
                PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageUpAvgRows2ZlibSpan {
                PNG_IMAGE_UP_AVG_ROWS2_ZLIB_OUTPUT_BYTES
            } else if role == Role::PngImageAvgPaethRows2ZlibSpan {
                PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_OUTPUT_BYTES
            } else {
                PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_OUTPUT_BYTES
            };
            for at in 0..CAP {
                let expected = if at < output_bytes {
                    if role == Role::PngZlibSpan {
                        crate::bits::png_zlib_output(len - min, at)
                    } else if role == Role::PngZlib2Span {
                        crate::bits::png_zlib2_output(len - min, at)
                    } else if role == Role::PngZlibSplitSpan {
                        crate::bits::png_zlib_split_output(len - min + 1, at)
                    } else if role == Role::PngZlib3Span {
                        crate::bits::png_zlib3_output(len - min, at)
                    } else if role == Role::PngZlib4Span {
                        crate::bits::png_zlib4_output(len - min + 1, at)
                    } else if role == Role::PngImageZlibSpan {
                        crate::bits::png_image_zlib_output(len - min + 2, at)
                    } else if role == Role::PngImageFilter1ZlibSpan {
                        crate::bits::png_image_filter1_zlib_output(len - min + 2, at)
                    } else if role == Role::PngImageFilter3ZlibSpan {
                        crate::bits::png_image_filter3_zlib_output(len - min + 2, at)
                    } else if role == Role::PngImageFilter2Rows2ZlibSpan {
                        crate::bits::png_image_filter2_rows2_zlib_output(len - min + 4, at)
                    } else if role == Role::PngImageSubUpRows2ZlibSpan {
                        crate::bits::png_image_sub_up_rows2_zlib_output(len - min + 4, at)
                    } else if role == Role::PngImageSubAvgRows2ZlibSpan {
                        crate::bits::png_image_sub_avg_rows2_zlib_output(len - min + 4, at)
                    } else if role == Role::PngImageUpPaethRows2ZlibSpan {
                        crate::bits::png_image_up_paeth_rows2_zlib_output(len - min + 4, at)
                    } else if role == Role::PngImageSubPaethRows2ZlibSpan {
                        crate::bits::png_image_sub_paeth_rows2_zlib_output(len - min + 4, at)
                    } else if role == Role::PngImageUpAvgRows2ZlibSpan {
                        crate::bits::png_image_up_avg_rows2_zlib_output(len - min + 4, at)
                    } else if role == Role::PngImageAvgPaethRows2ZlibSpan {
                        crate::bits::png_image_avg_paeth_rows2_zlib_output(len - min + 4, at)
                    } else if role == Role::PngImageSubSubRows2ZlibSpan {
                        crate::bits::png_image_sub_sub_rows2_zlib_output(len - min + 4, at)
                    } else if role == Role::PngImageAvgAvgRows2ZlibSpan {
                        crate::bits::png_image_avg_avg_rows2_zlib_output(len - min + 4, at)
                    } else if role == Role::PngImagePaethPaethRows2ZlibSpan {
                        crate::bits::png_image_paeth_paeth_rows2_zlib_output(len - min + 4, at)
                    } else if role == Role::PngImageUpSubRows2ZlibSpan {
                        crate::bits::png_image_up_sub_rows2_zlib_output(len - min + 4, at)
                    } else if role == Role::PngImageAvgSubRows2ZlibSpan {
                        crate::bits::png_image_avg_sub_rows2_zlib_output(len - min + 4, at)
                    } else if role == Role::PngImageAvgUpRows2ZlibSpan {
                        crate::bits::png_image_avg_up_rows2_zlib_output(len - min + 4, at)
                    } else if role == Role::PngImagePaethSubRows2ZlibSpan {
                        crate::bits::png_image_paeth_sub_rows2_zlib_output(len - min + 4, at)
                    } else if role == Role::PngImagePaethUpRows2ZlibSpan {
                        crate::bits::png_image_paeth_up_rows2_zlib_output(len - min + 4, at)
                    } else {
                        crate::bits::png_image_paeth_avg_rows2_zlib_output(len - min + 4, at)
                    }
                } else {
                    Bv::atom8(Region::Output, at)
                };
                let actual = value.memory.output[at].bitvector().map_err(|error| {
                    Diagnostic::machine(
                        Status::Unsupported,
                        "bitvector-value",
                        role,
                        value.offset,
                        len,
                        error,
                    )
                })?;
                result.push(Obligation {
                    id: format!("{}.length-{len}.bv-byte-{at}", role.name()),
                    entry: role,
                    offset: value.offset,
                    length: Some(len),
                    claim: Claim::BvByte { actual, expected },
                });
            }
            return Ok((value, result));
        }
        if role.is_zlib_stored() {
            let single = role == Role::ZlibStoredSpan;
            let (min, max, message) = if single {
                (
                    ZLIB_STORED_MIN_LEN,
                    ZLIB_STORED_MAX_LEN,
                    "zlib_stored_span is defined only for len in 11..=27",
                )
            } else {
                (
                    ZLIB2_MIN_LEN,
                    ZLIB2_MAX_LEN,
                    "zlib2_span is defined only for len in 24..=32",
                )
            };
            if !(min..=max).contains(&len) {
                return Err(value
                    .memory
                    .fault("length-domain", role, value.offset, message));
            }
            let output_bytes = if single {
                ZLIB_STORED_OUTPUT_BYTES
            } else {
                ZLIB2_OUTPUT_BYTES
            };
            for at in 0..CAP {
                let expected = if at < output_bytes {
                    if single {
                        crate::bits::zlib_stored_output(len - ZLIB_STORED_MIN_LEN, at)
                    } else {
                        crate::bits::zlib2_output(len - ZLIB2_MIN_LEN, at)
                    }
                } else {
                    Bv::atom8(Region::Output, at)
                };
                let actual = value.memory.output[at].bitvector().map_err(|error| {
                    Diagnostic::machine(
                        Status::Unsupported,
                        "bitvector-value",
                        role,
                        value.offset,
                        len,
                        error,
                    )
                })?;
                result.push(Obligation {
                    id: format!("{}.length-{len}.bv-byte-{at}", role.name()),
                    entry: role,
                    offset: value.offset,
                    length: Some(len),
                    claim: Claim::BvByte { actual, expected },
                });
            }
            return Ok((value, result));
        }
        if role.is_png_nonlinear() {
            // PNG Average/Paeth bpp rows is a physical 64-byte model like Sub. Prefix
            // bytes use the nonlinear width-32-before-truncation recurrence;
            // the suffix remains the initial physical output byte.
            for at in 0..CAP {
                let expected = if at < len {
                    match role {
                        Role::AvgSpan => crate::bits::png_average_output(at),
                        Role::Avg4Span => crate::bits::png_average4_output(at),
                        Role::PaethSpan => crate::bits::png_paeth_output(at),
                        Role::Paeth4Span => crate::bits::png_paeth4_output(at),
                        _ => unreachable!("filtered nonlinear PNG role"),
                    }
                } else {
                    Bv::atom8(Region::Output, at)
                };
                let actual = value.memory.output[at].bitvector().map_err(|error| {
                    Diagnostic::machine(
                        Status::Unsupported,
                        "bitvector-value",
                        role,
                        value.offset,
                        len,
                        error,
                    )
                })?;
                result.push(Obligation {
                    id: format!("{}.length-{len}.bv-byte-{at}", role.name()),
                    entry: role,
                    offset: value.offset,
                    length: Some(len),
                    claim: Claim::BvByte { actual, expected },
                });
            }
            return Ok((value, result));
        }
        // In P1, range checks reject every write beyond len, even when the
        // physical buffer is larger. Such a suffix has no equality solver step.
        // The Sub span contracts are explicitly physical 64-byte models, so
        // their untouched suffixes are part of the equality obligations.
        let slots = if matches!(role, Role::SubSpan | Role::Sub4Span) {
            CAP
        } else if capacity == CAP {
            len
        } else {
            capacity
        };
        for at in 0..slots {
            let old_output = Byte::from_region(Region::Output, at);
            let old_previous = Byte::from_region(Region::Previous, at);
            let expected = if at >= len {
                old_output
            } else if role == Role::Copy {
                Byte::from_region(Region::Input, at)
            } else if role == Role::SubSpan {
                let mut total = Byte::literal(0);
                for input_at in 0..=at {
                    total = total.combine(&Byte::from_region(Region::Input, input_at), false);
                }
                total
            } else if role == Role::Sub4Span {
                let mut total = Byte::literal(0);
                for input_at in (at % SUB4_BPP..=at).step_by(SUB4_BPP) {
                    total = total.combine(&Byte::from_region(Region::Input, input_at), false);
                }
                total
            } else {
                Byte::from_region(Region::Input, at).combine(&old_previous, false)
            };
            let actual_output = value.memory.output[at].affine().map_err(|error| {
                Diagnostic::machine(
                    Status::Unsupported,
                    "byte-value",
                    role,
                    value.offset,
                    len,
                    error,
                )
            })?;
            for (name, actual, wanted) in [
                ("byte", actual_output, expected.clone()),
                (
                    "previous",
                    value.memory.previous[at].clone(),
                    if at < len { expected } else { old_previous },
                ),
            ]
            .into_iter()
            .take(if role == Role::UpCommit { 2 } else { 1 })
            {
                result.push(Obligation {
                    id: format!("{}.length-{len}.{name}-{at}", role.name()),
                    entry: role,
                    offset: value.offset,
                    length: Some(len),
                    claim: Claim::Byte {
                        actual,
                        expected: wanted,
                    },
                });
            }
        }
        if role == Role::UpSpan
            && matches!(self, Self::Native(entries)
            if entries[&Role::UpSpan].values().any(|(op, _)| *op == native::Op::VectorStore))
        {
            let blocks = len / native::VECTOR_BYTES as usize;
            if !value
                .memory
                .vector_spans
                .iter()
                .map(|(_, offset)| *offset)
                .eq((0..blocks).map(|index| index * native::VECTOR_BYTES as usize))
            {
                return Err(Diagnostic::machine(
                    Status::Unsupported,
                    "vector-dispatch",
                    role,
                    value
                        .memory
                        .vector_spans
                        .last()
                        .map_or(value.offset, |(at, _)| *at),
                    len,
                    "executed vector stores do not cover the required complete 16-byte blocks",
                ));
            }
            result.push(Obligation {
                id: format!("up_span.length-{len}.sse2-dispatch"),
                entry: role,
                offset: value.offset,
                length: Some(len),
                claim: Claim::VectorDispatch { blocks },
            });
        }
        for site in &value.memory.calls {
            result.push(Obligation {
                id: format!("{}.length-{len}.callee-{}", role.name(), site.callee.name()),
                entry: role,
                offset: site.offset,
                length: Some(len),
                claim: Claim::Callee { role: site.callee },
            });
        }
        Ok((value, result))
    }

    pub fn derive(&self, fuel: usize) -> Run<DerivedObligations> {
        let has_role = |wanted| match self {
            Self::Native(entries) => entries.contains_key(&wanted),
            Self::Wasm(entries) => entries.contains_key(&wanted),
        };
        if has_role(Role::WasiStart) {
            // Enumerate the complete closed Preview1 errno domain in ascending
            // order. Each run receives one concrete host-oracle value, so the
            // errno-dependent branch is executed rather than approximated by an
            // unspecified value or pruned as an assumption.
            let mut result = Vec::new();
            for errno in Errno::all() {
                let value = self.run_wasi(errno, fuel)?;
                let actual = value.wasi_outcome();
                let offset = value
                    .memory
                    .host_events
                    .first()
                    .map_or(value.offset, |(offset, _)| *offset);
                result.push(Obligation {
                    id: format!("wasi_start.errno-{}.fd-write-errno-guard", errno.get()),
                    entry: Role::WasiStart,
                    offset,
                    length: None,
                    claim: Claim::WasiErrnoCase {
                        errno,
                        actual,
                        expected: WasiOutcome::expected_fixed_stdout(errno),
                    },
                });
            }
            return Ok(DerivedObligations {
                obligations: result,
                stream_witnesses: Default::default(),
            });
        }
        let mut result = Vec::new();
        let check_word = |role, id: &str, expected| -> Run<Obligation> {
            let value = self.run(role, 0, fuel)?;
            Ok(Obligation {
                id: id.into(),
                entry: role,
                offset: value.offset,
                length: None,
                claim: Claim::Word {
                    actual: value.actual.expect("value-producing entry"),
                    expected,
                },
            })
        };
        if has_role(Role::Add) {
            result.push(check_word(Role::Add, "add.all-u64", Word::sum())?);
        }
        if matches!(self, Self::Native(entries) if entries.contains_key(&Role::Start)) {
            result.push(check_word(
                Role::Start,
                "entry.linux-exit-status",
                Word::literal(1),
            )?);
        }
        let mut roles = Vec::new();
        if has_role(Role::Copy) {
            roles.push(Role::Copy);
        }
        for role in [
            Role::UpSpan,
            Role::SubSpan,
            Role::Sub4Span,
            Role::AvgSpan,
            Role::PaethSpan,
            Role::Avg4Span,
            Role::Paeth4Span,
            Role::Png2Span,
            Role::Crc32Span,
            Role::Crc32ChunkSpan,
            Role::ZlibStoredSpan,
            Role::Zlib2Span,
            Role::PngIdatSpan,
            Role::PngZlibSpan,
            Role::PngZlib2Span,
            Role::PngZlibSplitSpan,
            Role::PngZlib3Span,
            Role::PngZlib4Span,
            Role::PngImageZlibSpan,
            Role::PngImageFilter1ZlibSpan,
            Role::PngImageFilter3ZlibSpan,
            Role::PngImageFilter2Rows2ZlibSpan,
            Role::PngImageSubUpRows2ZlibSpan,
            Role::PngImageSubAvgRows2ZlibSpan,
            Role::PngImageUpPaethRows2ZlibSpan,
            Role::PngImageSubPaethRows2ZlibSpan,
            Role::PngImageUpAvgRows2ZlibSpan,
            Role::PngImageAvgPaethRows2ZlibSpan,
            Role::PngImageSubSubRows2ZlibSpan,
            Role::PngImageAvgAvgRows2ZlibSpan,
            Role::PngImagePaethPaethRows2ZlibSpan,
            Role::PngImageUpSubRows2ZlibSpan,
            Role::PngImageAvgSubRows2ZlibSpan,
            Role::PngImageAvgUpRows2ZlibSpan,
            Role::PngImagePaethSubRows2ZlibSpan,
            Role::PngImagePaethUpRows2ZlibSpan,
            Role::PngImagePaethAvgRows2ZlibSpan,
            Role::UpCommit,
        ] {
            if has_role(role) {
                roles.push(role);
            }
        }
        // Custom entries are user-declared data rather than verifier
        // vocabulary, so they cannot appear in the static list above; collect
        // them directly from the program in their declaration order.
        let custom_roles: Vec<Role> = match self {
            Self::Native(entries) => entries
                .keys()
                .filter(|role| matches!(role, Role::Custom(_)))
                .copied()
                .collect(),
            Self::Wasm(entries) => entries
                .keys()
                .filter(|role| matches!(role, Role::Custom(_)))
                .copied()
                .collect(),
        };
        roles.extend(custom_roles);
        // Establish every callee's contract over the complete length domain
        // before including the commit obligations that apply their summaries.
        for &role in &roles {
            for n in 0..=self.capacity() {
                if let Role::Custom(name) = role {
                    // The declared length domain is part of the contract
                    // specification: lengths outside it have no proof
                    // obligations rather than vacuously verified claims,
                    // exactly like the built-in bounded contracts.
                    match crate::registry::entry(name) {
                        Some(entry) if entry.spec.lengths().any(|len| len == n) => {}
                        _ => continue,
                    }
                }
                // The bpp=4 PNG row contract is defined only for lengths that
                // are whole groups of four bytes. Other lengths have no proof
                // obligations rather than vacuously verified claims.
                if role == Role::Png2Span && n != PNG2_ROW_WIDTH {
                    continue;
                }
                if role == Role::Crc32ChunkSpan && n < CRC32_CHUNK_TYPE_BYTES {
                    continue;
                }
                if role == Role::ZlibStoredSpan
                    && !(ZLIB_STORED_MIN_LEN..=ZLIB_STORED_MAX_LEN).contains(&n)
                {
                    continue;
                }
                if role == Role::Zlib2Span && !(ZLIB2_MIN_LEN..=ZLIB2_MAX_LEN).contains(&n) {
                    continue;
                }
                if role == Role::PngIdatSpan && !(PNG_IDAT_MIN_LEN..=PNG_IDAT_MAX_LEN).contains(&n)
                {
                    continue;
                }
                if role == Role::PngZlibSpan && !(PNG_ZLIB_MIN_LEN..=PNG_ZLIB_MAX_LEN).contains(&n)
                {
                    continue;
                }
                if role == Role::PngZlib2Span
                    && !(PNG_ZLIB2_MIN_LEN..=PNG_ZLIB2_MAX_LEN).contains(&n)
                {
                    continue;
                }
                if role == Role::PngZlibSplitSpan
                    && !(PNG_ZLIB_SPLIT_MIN_LEN..=PNG_ZLIB_SPLIT_MAX_LEN).contains(&n)
                {
                    continue;
                }
                if role == Role::PngZlib3Span
                    && !(PNG_ZLIB3_MIN_LEN..=PNG_ZLIB3_MAX_LEN).contains(&n)
                {
                    continue;
                }
                if role == Role::PngZlib4Span
                    && !(PNG_ZLIB4_MIN_LEN..=PNG_ZLIB4_MAX_LEN).contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageZlibSpan
                    && !(PNG_IMAGE_ZLIB_MIN_LEN..=PNG_IMAGE_ZLIB_MAX_LEN).contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageFilter1ZlibSpan
                    && !(PNG_IMAGE_FILTER1_ZLIB_MIN_LEN..=PNG_IMAGE_FILTER1_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageFilter3ZlibSpan
                    && !(PNG_IMAGE_FILTER3_ZLIB_MIN_LEN..=PNG_IMAGE_FILTER3_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageFilter2Rows2ZlibSpan
                    && !(PNG_IMAGE_FILTER2_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_FILTER2_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageSubUpRows2ZlibSpan
                    && !(PNG_IMAGE_SUB_UP_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_SUB_UP_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageSubAvgRows2ZlibSpan
                    && !(PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageUpPaethRows2ZlibSpan
                    && !(PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageSubPaethRows2ZlibSpan
                    && !(PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageUpAvgRows2ZlibSpan
                    && !(PNG_IMAGE_UP_AVG_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_UP_AVG_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageAvgPaethRows2ZlibSpan
                    && !(PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageSubSubRows2ZlibSpan
                    && !(PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageAvgAvgRows2ZlibSpan
                    && !(PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImagePaethPaethRows2ZlibSpan
                    && !(PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageUpSubRows2ZlibSpan
                    && !(PNG_IMAGE_UP_SUB_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_UP_SUB_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageAvgSubRows2ZlibSpan
                    && !(PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImageAvgUpRows2ZlibSpan
                    && !(PNG_IMAGE_AVG_UP_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_AVG_UP_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImagePaethSubRows2ZlibSpan
                    && !(PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImagePaethUpRows2ZlibSpan
                    && !(PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if role == Role::PngImagePaethAvgRows2ZlibSpan
                    && !(PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_MAX_LEN)
                        .contains(&n)
                {
                    continue;
                }
                if (role == Role::Sub4Span || role.is_png_bpp4()) && n % SUB4_BPP != 0 {
                    continue;
                }
                result.extend(self.buffer_claims(role, n, fuel)?.1);
            }
        }
        let stream_goals = crate::stream_proof::enumerate_goals(self)?;
        let stream_paths = crate::stream_proof::prove_goals(self, &stream_goals, fuel)?;
        if stream_paths.len() != stream_goals.goals().len() {
            return Err(Diagnostic::error(
                Status::Error,
                "stream-proof",
                "proof path count differs from the structural stream goal count",
            ));
        }
        let mut stream_witnesses = crate::stream_proof::StreamWitnessHints::default();
        for (goal, path) in stream_goals.goals().iter().zip(&stream_paths) {
            let id = goal.obligation_id();
            if let Some(length) = goal.callee_length() {
                let offset = path.fact.callee_offset.ok_or_else(|| {
                    Diagnostic::error(
                        Status::Error,
                        "stream-proof",
                        "structural backedge lacks its checked callee path fact",
                    )
                })?;
                result.push(Obligation {
                    id: format!("{id}.callee"),
                    entry: goal.role(),
                    offset,
                    length: Some(length),
                    claim: Claim::Callee {
                        role: Role::UpCommit,
                    },
                });
            }
            if let Some(witness) = &path.witness {
                match witness {
                    crate::stream_proof::GeneratedStreamWitness::Wasm(witness) => {
                        stream_witnesses.push_wasm(id.clone(), witness);
                    }
                    crate::stream_proof::GeneratedStreamWitness::Native(witness) => {
                        stream_witnesses.push_native(id.clone(), witness);
                    }
                }
            }
            result.push(Obligation {
                id,
                entry: goal.role(),
                offset: path.fact.terminal_offset,
                length: None,
                claim: Claim::Transition {
                    lemma: goal.lemma(),
                    case: goal.case(),
                },
            });
        }
        Ok(DerivedObligations {
            obligations: result,
            stream_witnesses,
        })
    }

    pub fn model_stream(&self, operations: Vec<crate::up::Operation>) -> Answer<serde_json::Value> {
        crate::stream_proof::model(self, operations)
    }

    pub fn model_input(&self, input: &Input, fuel: usize) -> Answer<Run<Json>> {
        let cap = self.capacity();
        let shape = |len, buffers: &[&[u8]]| {
            require(
                len <= cap && buffers.iter().all(|buffer| buffer.len() == cap),
                "input buffers or length exceed the model contract",
            )
        };
        let concrete = |role, len, input, previous, output| {
            self.run_with(
                role,
                arguments(role, len),
                Memory::concrete(len, input, previous, output),
                fuel,
            )
        };
        let bytes = |buffer: &[Byte]| buffer.iter().map(|byte| byte.constant).collect::<Vec<_>>();
        let stored_bytes = |buffer: &[StoredByte]| {
            buffer
                .iter()
                .map(|byte| byte.concrete().expect("concrete output byte"))
                .collect::<Vec<_>>()
        };
        let word = |value: ResultValue| {
            value
                .actual
                .as_ref()
                .and_then(Word::constant)
                .expect("concrete result")
        };
        let result = match input {
            Input::Add { a, b } => self
                .run_with(
                    Role::Add,
                    vec![Value::number(*a), Value::number(*b)],
                    Memory::concrete(0, &[], &[], &[]),
                    fuel,
                )
                .map(|value| json!({"value":word(value).to_string()})),
            Input::Copy {
                len,
                source,
                prior_output,
            } => {
                shape(*len, &[source, prior_output])?;
                concrete(Role::Copy, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::Custom {
                entry,
                len,
                source,
                previous,
                prior_output,
            } => {
                shape(*len, &[source, prior_output])?;
                concrete(*entry, *len, source, previous, prior_output).map(|value| {
                    let mut result = json!({"output":stored_bytes(&value.memory.output[..cap])});
                    // Integer-returning entries speak through eax, not
                    // memory: the width-32 exit value is part of the
                    // observable output whenever the contract declares
                    // it, so model executions surface it for corpus
                    // comparison exactly as they surface output bytes.
                    if let Role::Custom(name) = entry {
                        if crate::registry::entry(name)
                            .is_some_and(|entry| entry.spec.result_expr().is_some())
                        {
                            if let Some(value32) = value
                                .result32
                                .as_ref()
                                .and_then(|result| result.constant_value())
                            {
                                result["result"] = json!(value32);
                            }
                        }
                    }
                    result
                })
            }
            Input::Sub {
                len,
                source,
                prior_output,
            } => {
                require(cap == CAP, "Sub model requires the 64-byte profile")?;
                shape(*len, &[source, prior_output])?;
                concrete(Role::SubSpan, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::Sub4 {
                len,
                source,
                prior_output,
            } => {
                require(cap == CAP, "Sub4 model requires the 64-byte profile")?;
                require(*len % SUB4_BPP == 0, "sub4 length must be a multiple of 4")?;
                shape(*len, &[source, prior_output])?;
                concrete(Role::Sub4Span, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::Avg {
                len,
                source,
                previous,
                prior_output,
            } => {
                require(cap == CAP, "Average model requires the 64-byte profile")?;
                shape(*len, &[source, previous, prior_output])?;
                concrete(Role::AvgSpan, *len, source, previous, prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::Paeth {
                len,
                source,
                previous,
                prior_output,
            } => {
                require(cap == CAP, "Paeth model requires the 64-byte profile")?;
                shape(*len, &[source, previous, prior_output])?;
                concrete(Role::PaethSpan, *len, source, previous, prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::Avg4 {
                len,
                source,
                previous,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "Average bpp4 model requires the 64-byte profile",
                )?;
                require(*len % SUB4_BPP == 0, "avg4 length must be a multiple of 4")?;
                shape(*len, &[source, previous, prior_output])?;
                concrete(Role::Avg4Span, *len, source, previous, prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::Paeth4 {
                len,
                source,
                previous,
                prior_output,
            } => {
                require(cap == CAP, "Paeth bpp4 model requires the 64-byte profile")?;
                require(
                    *len % SUB4_BPP == 0,
                    "paeth4 length must be a multiple of 4",
                )?;
                shape(*len, &[source, previous, prior_output])?;
                concrete(Role::Paeth4Span, *len, source, previous, prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::Png2 {
                len,
                source,
                prior_output,
            } => {
                require(cap == CAP, "PNG two-row model requires the 64-byte profile")?;
                require(*len == PNG2_ROW_WIDTH, "png2 length must be exactly 16")?;
                shape(*len, &[source, prior_output])?;
                concrete(Role::Png2Span, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::Crc32 {
                len,
                source,
                prior_output,
            } => {
                require(cap == CAP, "CRC32 model requires the 64-byte profile")?;
                shape(*len, &[source, prior_output])?;
                concrete(Role::Crc32Span, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::Crc32Chunk {
                len,
                source,
                prior_output,
            } => {
                require(cap == CAP, "CRC32 chunk model requires the 64-byte profile")?;
                require(
                    (CRC32_CHUNK_TYPE_BYTES..=CAP).contains(len),
                    "crc32 chunk total length must be in 4..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(Role::Crc32ChunkSpan, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::ZlibStored {
                len,
                source,
                prior_output,
            } => {
                require(cap == CAP, "zlib stored model requires the 64-byte profile")?;
                require(
                    (ZLIB_STORED_MIN_LEN..=ZLIB_STORED_MAX_LEN).contains(len),
                    "zlib stored total length must be in 11..=27",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(Role::ZlibStoredSpan, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::Zlib2 {
                len,
                source,
                prior_output,
            } => {
                require(cap == CAP, "zlib2 model requires the 64-byte profile")?;
                require(
                    (ZLIB2_MIN_LEN..=ZLIB2_MAX_LEN).contains(len),
                    "zlib2 total length must be in 24..=32",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(Role::Zlib2Span, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngIdat {
                len,
                source,
                prior_output,
            } => {
                require(cap == CAP, "png idat model requires the 64-byte profile")?;
                require(
                    (PNG_IDAT_MIN_LEN..=PNG_IDAT_MAX_LEN).contains(len),
                    "png idat total length must be in 12..=28",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(Role::PngIdatSpan, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngZlib {
                len,
                source,
                prior_output,
            } => {
                require(cap == CAP, "png zlib model requires the 64-byte profile")?;
                require(
                    (PNG_ZLIB_MIN_LEN..=PNG_ZLIB_MAX_LEN).contains(len),
                    "png zlib total length must be in 23..=39",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(Role::PngZlibSpan, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngZlib2 {
                len,
                source,
                prior_output,
            } => {
                require(cap == CAP, "png zlib2 model requires the 64-byte profile")?;
                require(
                    (PNG_ZLIB2_MIN_LEN..=PNG_ZLIB2_MAX_LEN).contains(len),
                    "png zlib2 total length must be in 36..=44",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(Role::PngZlib2Span, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngZlibSplit {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png zlib split model requires the 64-byte profile",
                )?;
                require(
                    (PNG_ZLIB_SPLIT_MIN_LEN..=PNG_ZLIB_SPLIT_MAX_LEN).contains(len),
                    "png zlib split total length must be in 36..=51",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(Role::PngZlibSplitSpan, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngZlib3 {
                len,
                source,
                prior_output,
            } => {
                require(cap == CAP, "png zlib3 model requires the 64-byte profile")?;
                require(
                    (PNG_ZLIB3_MIN_LEN..=PNG_ZLIB3_MAX_LEN).contains(len),
                    "png zlib3 total length must be in 47..=63",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(Role::PngZlib3Span, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngZlib4 {
                len,
                source,
                prior_output,
            } => {
                require(cap == CAP, "png zlib4 model requires the 64-byte profile")?;
                require(
                    (PNG_ZLIB4_MIN_LEN..=PNG_ZLIB4_MAX_LEN).contains(len),
                    "png zlib4 total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(Role::PngZlib4Span, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageZlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_ZLIB_MIN_LEN..=PNG_IMAGE_ZLIB_MAX_LEN).contains(len),
                    "png image zlib total length must be in 58..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(Role::PngImageZlibSpan, *len, source, &[], prior_output)
                    .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageFilter1Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image filter1 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_FILTER1_ZLIB_MIN_LEN..=PNG_IMAGE_FILTER1_ZLIB_MAX_LEN).contains(len),
                    "png image filter1 zlib total length must be in 58..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImageFilter1ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageFilter3Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image filter3 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_FILTER3_ZLIB_MIN_LEN..=PNG_IMAGE_FILTER3_ZLIB_MAX_LEN).contains(len),
                    "png image filter3 zlib total length must be in 58..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImageFilter3ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageFilter2Rows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image filter2 rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_FILTER2_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_FILTER2_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image filter2 rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImageFilter2Rows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageSubUpRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image sub up rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_SUB_UP_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_SUB_UP_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image sub up rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImageSubUpRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageSubAvgRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image sub avg rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image sub avg rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImageSubAvgRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageUpPaethRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image up paeth rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image up paeth rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImageUpPaethRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageSubPaethRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image sub paeth rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image sub paeth rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImageSubPaethRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageUpAvgRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image up avg rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_UP_AVG_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_UP_AVG_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image up avg rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImageUpAvgRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageAvgPaethRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image avg paeth rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image avg paeth rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImageAvgPaethRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageSubSubRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image sub sub rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image sub sub rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImageSubSubRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageAvgAvgRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image avg avg rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image avg avg rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImageAvgAvgRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImagePaethPaethRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image paeth paeth rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image paeth paeth rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImagePaethPaethRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageUpSubRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image up sub rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_UP_SUB_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_UP_SUB_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image up sub rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImageUpSubRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageAvgSubRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image avg sub rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image avg sub rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImageAvgSubRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImageAvgUpRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image avg up rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_AVG_UP_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_AVG_UP_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image avg up rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImageAvgUpRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImagePaethSubRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image paeth sub rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image paeth sub rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImagePaethSubRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImagePaethUpRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image paeth up rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image paeth up rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImagePaethUpRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::PngImagePaethAvgRows2Zlib {
                len,
                source,
                prior_output,
            } => {
                require(
                    cap == CAP,
                    "png image paeth avg rows2 zlib model requires the 64-byte profile",
                )?;
                require(
                    (PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_MIN_LEN
                        ..=PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_MAX_LEN)
                        .contains(len),
                    "png image paeth avg rows2 zlib total length must be in 60..=64",
                )?;
                shape(*len, &[source, prior_output])?;
                concrete(
                    Role::PngImagePaethAvgRows2ZlibSpan,
                    *len,
                    source,
                    &[],
                    prior_output,
                )
                .map(|value| json!({"output":stored_bytes(&value.memory.output[..cap])}))
            }
            Input::Up {
                len,
                filtered,
                previous,
                prior_output,
                commit,
            } => {
                require(cap == CAP, "Up model requires the P1 profile")?;
                shape(*len, &[filtered, previous, prior_output])?;
                let role = if *commit {
                    Role::UpCommit
                } else {
                    Role::UpSpan
                };
                if *commit && let Err(error) = self.check_up_callees(*len, fuel) {
                    return Ok(Err(error));
                }
                concrete(role, *len, filtered, previous, prior_output).map(|value| {
                    json!({"output":stored_bytes(&value.memory.output), "previous":bytes(&value.memory.previous)})
                })
            }
            Input::ProcessEntry => {
                require(
                    matches!(self, Self::Native(entries) if entries.contains_key(&Role::Start)),
                    "model has no Linux process entry",
                )?;
                concrete(Role::Start, 0, &[], &[], &[]).map(|value| json!({"status":word(value)}))
            }
            Input::WasiStdout { errno } => {
                require(
                    matches!(self, Self::Wasm(entries) if entries.contains_key(&Role::WasiStart)),
                    "model has no WASI stdout command entry",
                )?;
                let mut memory = Memory::concrete(0, &[], &[], &[]);
                memory.wasi_errno = Some(*errno);
                self.run_with(Role::WasiStart, Vec::new(), memory, fuel)
                    .map(|value| {
                        json!({
                            "errno": errno.get(),
                            "host_events": value.wasi_outcome().host_events,
                            "termination": value.termination,
                            "nwritten": "unobserved"
                        })
                    })
            }
        };
        Ok(result)
    }

    pub fn model_copy(&self, len: usize, input: &[u8], output: &[u8]) -> Run<Vec<u8>> {
        Ok(
            self.run(Role::Copy, len, FUEL)?.memory.output[..self.capacity()]
                .iter()
                .map(|byte| {
                    byte.eval(input, &[], output)
                        .expect("validated buffer shape")
                })
                .collect(),
        )
    }

    pub fn model_up(
        &self,
        role: Role,
        len: usize,
        input: &[u8],
        previous: &[u8],
        output: &[u8],
    ) -> Run<(Vec<u8>, Vec<u8>)> {
        if role == Role::UpCommit {
            self.check_up_callees(len, FUEL)?;
        }
        let value = self.run(role, len, FUEL)?.memory;
        let output_values = value
            .output
            .iter()
            .map(|byte| {
                byte.eval(input, previous, output)
                    .expect("validated buffer shape")
            })
            .collect();
        let previous_values = value
            .previous
            .iter()
            .map(|byte| {
                byte.eval(input, previous, output)
                    .expect("validated buffer shape")
            })
            .collect();
        Ok((output_values, previous_values))
    }

    fn check_up_callees(&self, len: usize, fuel: usize) -> Run<()> {
        for callee in [Role::Copy, Role::UpSpan] {
            for item in self.buffer_claims(callee, len, fuel)?.1 {
                if let Claim::Byte { actual, expected } = item.claim
                    && actual != expected
                {
                    return Err(Diagnostic::machine(
                        Status::Refuted,
                        "callee-correctness",
                        callee,
                        item.offset,
                        len,
                        "the actual callee violates the composition premise",
                    ));
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn atom(region: Region, index: usize) -> Byte {
        Byte::from_region(region, index)
    }

    fn multi_atom_byte() -> Byte {
        atom(Region::Input, 0)
            .combine(&atom(Region::Previous, 2), false)
            .combine(&atom(Region::Output, 5), false)
            .combine(&Byte::literal(7), false)
    }

    #[test]
    fn multi_atom_byte_terms_are_canonical_and_order_independent() {
        // Construction order must not matter: the same three-atom sum built in
        // a permuted order is structurally equal and serializes identically.
        let forward = multi_atom_byte();
        let permuted = atom(Region::Output, 5)
            .combine(&Byte::literal(7), false)
            .combine(&atom(Region::Input, 0), false)
            .combine(&atom(Region::Previous, 2), false);
        assert_eq!(forward, permuted);
        assert_eq!(forward.atoms().count(), 3);
        assert_eq!(
            serde_json::to_vec(&forward).unwrap(),
            serde_json::to_vec(&permuted).unwrap()
        );
        // The canonical serialization is sorted by atom with no null padding.
        let serialized = serde_json::to_value(&forward).unwrap();
        assert_eq!(
            serialized,
            json!({
                "width": 8,
                "constant": 7,
                "terms": [
                    [{"region":"input","index":0},1],
                    [{"region":"previous","index":2},1],
                    [{"region":"output","index":5},1],
                ]
            })
        );
        let reparsed: Byte = serde_json::from_value(serialized).unwrap();
        assert_eq!(reparsed, forward);
        // A permuted or duplicated wire encoding canonicalizes to the same value.
        let shuffled: Byte = serde_json::from_value(json!({
            "width": 8,
            "constant": 7,
            "terms": [
                [{"region":"output","index":5},1],
                [{"region":"input","index":0},1],
                [{"region":"input","index":0},0],
                [{"region":"previous","index":2},1],
            ]
        }))
        .unwrap();
        assert_eq!(shuffled, forward);
        // A wrong width is rejected rather than misinterpreted.
        assert!(
            serde_json::from_value::<Byte>(json!({"width":64,"constant":0,"terms":[]})).is_err()
        );
    }

    #[test]
    fn coefficient_cancellation_canonicalizes_terms() {
        let x = atom(Region::Input, 3);
        let y = atom(Region::Previous, 4);
        // x + y - y is structurally x, not x with a zero-coefficient residue.
        assert_eq!(x.combine(&y, false).combine(&y, true), x);
        // Byte coefficients wrap modulo 2^8: 256 coincident unit terms cancel.
        let mut acc = Byte::literal(0);
        for _ in 0..256 {
            acc = acc.combine(&x, false);
        }
        assert_eq!(acc, Byte::literal(0));
        // Word cancellation is likewise structural.
        let difference = Word::sum().combine(&Word::a(), true, u64::MAX);
        assert_eq!(difference, Word::b());
        let negated = Word::literal(0).combine(&Word::a(), true, u64::MAX);
        assert_eq!(
            negated.combine(&Word::a(), false, u64::MAX),
            Word::literal(0)
        );
        assert!(Word::literal(0).is_zero());
        assert!(!negated.is_zero());
    }

    #[test]
    fn word_arithmetic_wraps_at_width_boundaries() {
        let max = Word::literal(u64::MAX);
        let one = Word::literal(1);
        assert_eq!(max.combine(&one, false, u64::MAX).constant(), Some(0));
        assert_eq!(
            Word::literal(0).combine(&one, true, u64::MAX).constant(),
            Some(u64::MAX)
        );
        assert_eq!(Word::sum().evaluate(u64::MAX, 1), 0);
        assert_eq!(Word::sum().evaluate(u64::MAX, u64::MAX), u64::MAX - 1);
        // Coefficient multiplication wraps modulo 2^64.
        let twice = Word::a().combine(&Word::a(), false, u64::MAX);
        assert_eq!(twice.evaluate(1 << 63, 0), 0);
        // The 32-bit mask applies once to the combined constant and coefficients.
        let masked = max.combine(&Word::literal(2), false, u32::MAX as u64);
        assert_eq!(masked.constant(), Some(1));
        let wide =
            Word::literal(u32::MAX as u64 + 1).combine(&Word::literal(0), false, u32::MAX as u64);
        assert_eq!(wide.constant(), Some(0));
    }

    /// Drive a hand-built native program through the machine: the branch
    /// observes ZF after the width-sensitive instruction sequence, and the
    /// taken path stores a different output byte than the fallthrough.
    fn branch_repro(steps: &[(usize, native::Op, usize)]) -> u8 {
        let mut code = BTreeMap::new();
        for (pc, op, next) in steps {
            code.insert(*pc, (op.clone(), *next));
        }
        let mut program = BTreeMap::new();
        program.insert(Role::Copy, code);
        let result = native_run(
            &program,
            Role::Copy,
            vec![Value::Pointer(Region::Output, 0)],
            Memory::new(1),
            64,
        )
        .expect("the repro programs terminate cleanly");
        let inputs = [0u8; CAP];
        result.memory.output[0]
            .affine()
            .expect("stored byte stays affine")
            .eval(&inputs, &inputs, &inputs)
            .expect("the stored output byte is a decided constant")
    }

    #[test]
    fn inc32_and_dec32_wrap_at_bit31_and_zero_extend() {
        use native::Op::*;
        let a = Reg::A as usize;
        let _ = a;
        // mov eax, 0xffffffff; inc eax; jz zero
        // Hardware: the low half wraps to zero, so the branch is taken and
        // byte 2 is stored.  The width-64 misreading would fall through to
        // byte 1.
        let inc = [
            (0, Imm(Reg::A, 0xffffffff), 1),
            (1, Inc32(Reg::A), 2),
            (2, Jump(true, 10), 3),
            (3, Imm(Reg::A, 1), 4),
            (4, Store, 5),
            (5, Ret, 5),
            (10, Imm(Reg::A, 2), 11),
            (11, Store, 12),
            (12, Ret, 12),
        ];
        assert_eq!(branch_repro(&inc), 2, "inc eax wraps to zero");
        // mov eax, 0; dec eax; inc rax; jz zero
        // Hardware: the 32-bit decrement zero-extends, so rax is
        // 0x00000000ffffffff; the width-64 increment reaches 0x100000000,
        // nonzero, and the branch is not taken (byte 1).  The width-64
        // misreading of the decrement wraps the increment to exactly zero
        // and takes the branch (byte 2).
        let dec = [
            (0, Imm(Reg::A, 0), 1),
            (1, Dec32(Reg::A), 2),
            (2, Inc64(Reg::A), 3),
            (3, Jump(true, 10), 4),
            (4, Imm(Reg::A, 1), 5),
            (5, Store, 6),
            (6, Ret, 6),
            (10, Imm(Reg::A, 2), 11),
            (11, Store, 12),
            (12, Ret, 12),
        ];
        assert_eq!(branch_repro(&dec), 1, "dec eax zero-extends nonzero");
        // The width-64 operations themselves are unchanged: inc rax on the
        // same input keeps bit 32 and stays nonzero.
        let wide = [
            (0, Imm(Reg::A, 0xffffffff), 1),
            (1, Inc64(Reg::A), 2),
            (2, Jump(true, 10), 3),
            (3, Imm(Reg::A, 1), 4),
            (4, Store, 5),
            (5, Ret, 5),
            (10, Imm(Reg::A, 2), 11),
            (11, Store, 12),
            (12, Ret, 12),
        ];
        assert_eq!(branch_repro(&wide), 1, "inc rax keeps bit 32");
    }

    /// Run a hand-built native program with the given register arguments,
    /// returning either the machine error or the final memory.
    fn run_repro(
        steps: &[(usize, native::Op, usize)],
        arguments: Vec<Value>,
    ) -> Result<ResultValue, Diagnostic> {
        run_repro_as(steps, arguments, Role::Copy)
    }

    /// A custom-entry fixture role for execution-driven certification
    /// tests: custom entries execute every decoded instruction through the
    /// exact bitvector models with no role-level scoping, which makes the
    /// fixture the honest vehicle for certifying instruction semantics as
    /// the machine actually executes them.  Registration is idempotent
    /// across tests because structurally identical re-registration is
    /// accepted.
    fn exec_fixture_role() -> Role {
        let spec_text = "length 1..=1
abi output-input-len
output[0] = trunc8(const32(0))
";
        let package = crate::registry::CustomPackage {
            name: "amber-exec-fixture",
            entries: vec![crate::registry::CustomEntry {
                name: "exec_fixture",
                contract: "exec.fixture.v1",
                spec: crate::spec::parse_spec(spec_text).expect("fixture spec parses"),
                spec_text: spec_text.to_string(),
                native_forms: Vec::new(),
                wasm_forms: Vec::new(),
            }],
            targets: vec![crate::common::Target::Native],
        };
        crate::registry::register_package(package).expect("fixture registers");
        Role::Custom("exec_fixture")
    }

    /// A custom-entry fixture whose specification declares a scratch arena:
    /// `scratch len` places a read-write arena of len bytes immediately past
    /// the input region.  The machine must execute artifact accesses there
    /// through input-bank pointer arithmetic past len, with the output
    /// region's write-initializes / read-requires-initialization discipline.
    fn scratch_fixture_role() -> Role {
        let spec_text = "length 4..=4
abi output-input-len
scratch len
output[0] = trunc8(const32(0))
";
        let package = crate::registry::CustomPackage {
            name: "amber-scratch-fixture",
            entries: vec![crate::registry::CustomEntry {
                name: "scratch_fixture",
                contract: "scratch.fixture.v1",
                spec: crate::spec::parse_spec(spec_text).expect("fixture spec parses"),
                spec_text: spec_text.to_string(),
                native_forms: Vec::new(),
                wasm_forms: Vec::new(),
            }],
            targets: vec![crate::common::Target::Native],
        };
        crate::registry::register_package(package).expect("fixture registers");
        Role::Custom("scratch_fixture")
    }

    fn native_steps(
        role: Role,
        steps: &[(usize, native::Op, usize)],
        arguments: Vec<Value>,
        len: usize,
    ) -> Result<ResultValue, Diagnostic> {
        let mut code = BTreeMap::new();
        for (pc, op, next) in steps {
            code.insert(*pc, (op.clone(), *next));
        }
        let mut program = BTreeMap::new();
        program.insert(role, code);
        native_run(&program, role, arguments, Memory::new(len), 64)
    }

    #[test]
    fn scratch_memory_executes_write_then_read() {
        use native::Op::*;
        let role = scratch_fixture_role();
        // rdi = output, rsi = input, rdx = len = 4.  The program forms the
        // scratch base by input-pointer arithmetic past len, stores a byte,
        // clobbers rax, reads the byte back, and returns it - the result is
        // exactly the roundtripped value, so a broken scratch memory cannot
        // pass vacuously.
        // The read-back byte is stored into output[0]: observing it in the
        // final memory proves the whole roundtrip - a broken scratch memory
        // cannot pass vacuously because rax is clobbered before the load.
        let roundtrip = [
            (0, Mov(Reg::R8, Reg::S), 1),
            (1, Add64(Reg::R8, Reg::N), 2),
            (2, Mov(Reg::R9, Reg::D), 3),
            (3, Mov(Reg::D, Reg::R8), 4),
            (4, Imm(Reg::A, 42), 5),
            (5, Store, 6),
            (6, Imm(Reg::A, 0), 7),
            (
                7,
                LoadByte {
                    to: Reg::A,
                    base: Reg::D,
                    displacement: 0,
                },
                8,
            ),
            (8, Mov(Reg::D, Reg::R9), 9),
            (9, Store, 10),
            (10, Ret, 10),
        ];
        let args = vec![
            Value::Pointer(Region::Output, 0),
            Value::Pointer(Region::Input, 0),
            Value::number(4),
        ];
        let outcome = native_steps(role, &roundtrip, args.clone(), 4);
        let value = outcome
            .unwrap_or_else(|error| panic!("scratch roundtrip must execute: {}", error.message));
        assert_eq!(
            value.memory.output[0].concrete(),
            Some(42),
            "the read-back byte must be the written byte"
        );
        // The scratch arena retains the written byte independently.
        assert_eq!(
            value.memory.scratch[0].concrete(),
            Some(42),
            "the scratch arena must hold the written byte"
        );
        // Writes across the whole arena classify: the last scratch byte is
        // input[len + scratch_len - 1]; one past it is outside the arena.
        let last_byte = [
            (0, Mov(Reg::R8, Reg::S), 1),
            (1, Add64(Reg::R8, Reg::N), 2),
            (2, Mov(Reg::D, Reg::R8), 3),
            (3, Imm(Reg::A, 7), 4),
            (4, StoreDisp(3), 5),
            (5, Ret, 5),
        ];
        assert!(
            native_steps(role, &last_byte, args.clone(), 4).is_ok(),
            "the final scratch byte must be writable"
        );
        let past_end = [
            (0, Mov(Reg::R8, Reg::S), 1),
            (1, Add64(Reg::R8, Reg::N), 2),
            (2, Add64(Reg::R8, Reg::N), 3),
            (3, Mov(Reg::D, Reg::R8), 4),
            (4, Imm(Reg::A, 7), 5),
            (5, Store, 6),
            (6, Ret, 6),
        ];
        let error = native_steps(role, &past_end, args.clone(), 4)
            .err()
            .expect("writes past the scratch arena must fault");
        assert!(
            error.message.contains("outside"),
            "unexpected diagnostic: {}",
            error.message
        );
    }

    #[test]
    fn scratch_read_before_write_faults() {
        use native::Op::*;
        let role = scratch_fixture_role();
        let read_first = [
            (0, Mov(Reg::R8, Reg::S), 1),
            (1, Add64(Reg::R8, Reg::N), 2),
            (2, Mov(Reg::D, Reg::R8), 3),
            (
                3,
                LoadByte {
                    to: Reg::A,
                    base: Reg::D,
                    displacement: 0,
                },
                4,
            ),
            (4, Ret, 4),
        ];
        let args = vec![
            Value::Pointer(Region::Output, 0),
            Value::Pointer(Region::Input, 0),
            Value::number(4),
        ];
        let error = native_steps(role, &read_first, args, 4)
            .err()
            .expect("scratch read before initialization must fault");
        assert!(
            error
                .message
                .contains("scratch byte read before initialization"),
            "unexpected diagnostic: {}",
            error.message
        );
    }

    #[test]
    fn input_region_writes_stay_rejected_with_scratch_present() {
        use native::Op::*;
        let role = scratch_fixture_role();
        // The input bank itself is read-only even when the specification
        // declares scratch: only the arena past len reclassifies.
        let write_input = [
            (0, Mov(Reg::D, Reg::S), 1),
            (1, Imm(Reg::A, 1), 2),
            (2, Store, 3),
            (3, Ret, 3),
        ];
        let args = vec![
            Value::Pointer(Region::Output, 0),
            Value::Pointer(Region::Input, 0),
            Value::number(4),
        ];
        assert!(
            native_steps(role, &write_input, args, 4).is_err(),
            "writes into the input region must stay rejected"
        );
    }

    #[test]
    fn pointer_subtraction_yields_the_same_region_distance() {
        use native::Op::*;
        // Same-region pointer difference: the value-mediated countdown shape
        // - two cursors into one bank subtract to their exact distance.
        // rdi = cursor, rsi = cursor, rdx = output: the difference's low
        // byte lands in output[0], observable in the final memory exactly.
        let subtract = [
            (0, Sub64(Reg::D, Reg::S), 1),
            (1, Mov(Reg::A, Reg::D), 2),
            (2, Mov(Reg::D, Reg::N), 3),
            (3, Store, 4),
            (4, Ret, 4),
        ];
        let outcome = run_repro_as(
            &subtract,
            vec![
                Value::Pointer(Region::Input, 19),
                Value::Pointer(Region::Input, 3),
                Value::Pointer(Region::Output, 0),
            ],
            exec_fixture_role(),
        );
        let value = outcome.unwrap_or_else(|error| {
            panic!(
                "same-region pointer subtraction must execute: {}",
                error.message
            )
        });
        assert_eq!(
            value.memory.output[0].concrete(),
            Some(16),
            "the difference is exactly the cursor distance"
        );
        // Wrapping is exact modular arithmetic when the second cursor is
        // further in - matching the hardware's full-width subtraction.
        let backwards = run_repro_as(
            &subtract,
            vec![
                Value::Pointer(Region::Input, 3),
                Value::Pointer(Region::Input, 19),
                Value::Pointer(Region::Output, 0),
            ],
            exec_fixture_role(),
        );
        let value = backwards.expect("wrapping pointer subtraction is exact");
        assert_eq!(
            value.memory.output[0].concrete(),
            Some((3u8).wrapping_sub(19)),
            "the wrapped difference matches modular arithmetic in the low byte"
        );
        // Cross-region subtraction is meaningless and refused.
        let crossed = run_repro_as(
            &subtract,
            vec![
                Value::Pointer(Region::Input, 19),
                Value::Pointer(Region::Output, 3),
                Value::Pointer(Region::Output, 0),
            ],
            exec_fixture_role(),
        );
        let error = crossed
            .err()
            .expect("cross-region pointer subtraction must fault");
        assert!(
            error.message.contains("across regions"),
            "unexpected diagnostic: {}",
            error.message
        );
        // Pointer addition is meaningless and refused.
        let add = [
            (0, Add64(Reg::D, Reg::S), 1),
            (1, Mov(Reg::A, Reg::D), 2),
            (2, Mov(Reg::D, Reg::N), 3),
            (3, Store, 4),
            (4, Ret, 4),
        ];
        let outcome = run_repro_as(
            &add,
            vec![
                Value::Pointer(Region::Input, 19),
                Value::Pointer(Region::Input, 3),
                Value::Pointer(Region::Output, 0),
            ],
            exec_fixture_role(),
        );
        assert!(outcome.is_err(), "addition of two pointers must fault");
    }

    #[test]
    fn scratch_classification_through_callee_composition() {
        use native::Op::*;
        // The copysum shape: a caller whose spec declares scratch passes a
        // cursor into the arena as the callee's output pointer, and the
        // callee - whose own spec declares no scratch - writes through it.
        // The arena physically exists because the ROOT entry's memory layout
        // says so, so classification must answer from the root entry's spec.
        let caller_spec = "length 4..=4
abi output-input-len
scratch len
output[0] = trunc8(const32(0))
";
        let callee_spec = "length 4..=4
abi output-input-len
output[0..4] = input
";
        let package = crate::registry::CustomPackage {
            name: "amber-scratch-compose-fixture",
            entries: vec![
                crate::registry::CustomEntry {
                    name: "scratch_compose_caller",
                    contract: "scratch.compose.caller.v1",
                    spec: crate::spec::parse_spec(caller_spec).expect("caller spec parses"),
                    spec_text: caller_spec.to_string(),
                    native_forms: Vec::new(),
                    wasm_forms: Vec::new(),
                },
                crate::registry::CustomEntry {
                    name: "scratch_compose_callee",
                    contract: "scratch.compose.callee.v1",
                    spec: crate::spec::parse_spec(callee_spec).expect("callee spec parses"),
                    spec_text: callee_spec.to_string(),
                    native_forms: Vec::new(),
                    wasm_forms: Vec::new(),
                },
            ],
            targets: vec![crate::common::Target::Native],
        };
        crate::registry::register_package(package).expect("fixture registers");
        let caller = Role::Custom("scratch_compose_caller");
        let callee = Role::Custom("scratch_compose_callee");
        // Caller at pc 0: form the scratch base input+len in rdi, call the
        // callee at pc 100, then return what the composition produced.
        // Callee at pc 100: store a byte through rdi - physically the
        // caller's scratch arena - and return.
        let caller_steps = [
            (0, Mov(Reg::R8, Reg::S), 1),
            (1, Add64(Reg::R8, Reg::N), 2),
            (2, Mov(Reg::D, Reg::R8), 3),
            (3, Call(100), 4),
            // Back in the caller: the scratch bytes the callee wrote are
            // initialized memory for the caller exactly as if it had
            // written them itself - the arena is one physical object.
            (4, Mov(Reg::R8, Reg::S), 5),
            (5, Add64(Reg::R8, Reg::N), 6),
            (
                6,
                LoadByte {
                    to: Reg::A,
                    base: Reg::R8,
                    displacement: 0,
                },
                7,
            ),
            (7, Mov(Reg::R9, Reg::D), 8),
            (8, Mov(Reg::D, Reg::R8), 9),
            (
                9,
                LoadByte {
                    to: Reg::A,
                    base: Reg::D,
                    displacement: 0,
                },
                10,
            ),
            (10, Mov(Reg::D, Reg::R9), 11),
            (11, Ret, 11),
        ];
        let callee_steps = [
            (100, Imm(Reg::A, 42), 101),
            (101, Store, 102),
            (102, Inc64(Reg::D), 103),
            (103, Imm(Reg::A, 43), 104),
            (104, Store, 105),
            (105, Ret, 105),
        ];
        let mut caller_code = BTreeMap::new();
        for (pc, op, next) in caller_steps {
            caller_code.insert(pc, (op.clone(), next));
        }
        let mut callee_code = BTreeMap::new();
        for (pc, op, next) in callee_steps {
            callee_code.insert(pc, (op.clone(), next));
        }
        let mut program = BTreeMap::new();
        program.insert(caller, caller_code);
        program.insert(callee, callee_code);
        let args = vec![
            Value::Pointer(Region::Output, 0),
            Value::Pointer(Region::Input, 0),
            Value::number(4),
        ];
        let outcome = native_run(&program, caller, args, Memory::new(4), 64);
        let value = outcome.unwrap_or_else(|error| {
            panic!(
                "the callee's write into the caller's scratch arena must execute: {}",
                error.message
            )
        });
        assert_eq!(
            value.memory.scratch[0].concrete(),
            Some(42),
            "the callee's byte must land in the scratch arena"
        );
        assert_eq!(
            value.memory.scratch[1].concrete(),
            Some(43),
            "cursor arithmetic inside the arena must keep working in the callee"
        );
    }

    #[test]
    fn input_slack_reads_past_capacity_fault_instead_of_panicking() {
        use native::Op::*;
        // A specification may declare slack carrying the readable input
        // extent past the CAP-sized physical memory at large lengths:
        // length 64 with slack 4 reads input[64], which no array holds.
        // The machine must fault the access honestly - never panic on array
        // indexing - because every memory bank is exactly CAP bytes.
        let spec_text = "length 64..=64
abi input-len
input slack 4
result u32 = const32(0)
";
        let package = crate::registry::CustomPackage {
            name: "amber-slack-capacity-fixture",
            entries: vec![crate::registry::CustomEntry {
                name: "slack_capacity_fixture",
                contract: "slack.capacity.fixture.v1",
                spec: crate::spec::parse_spec(spec_text).expect("fixture spec parses"),
                spec_text: spec_text.to_string(),
                native_forms: Vec::new(),
                wasm_forms: Vec::new(),
            }],
            targets: vec![crate::common::Target::Native],
        };
        crate::registry::register_package(package).expect("fixture registers");
        let role = Role::Custom("slack_capacity_fixture");
        // Form input+len in r8 and read one byte past the CAP boundary.
        let steps = [
            (0, Mov(Reg::R8, Reg::D), 1),
            (1, Add64(Reg::R8, Reg::S), 2),
            (
                2,
                LoadByte {
                    to: Reg::A,
                    base: Reg::R8,
                    displacement: 0,
                },
                3,
            ),
            (3, Ret, 3),
        ];
        let mut code = BTreeMap::new();
        code.insert(
            role,
            steps
                .into_iter()
                .map(|(pc, op, next)| (pc, (op, next)))
                .collect(),
        );
        let memory = Memory::new(64);
        let outcome = native_run(&code, role, arguments(role, 64), memory, 10_000);
        let error = match outcome {
            Err(error) => error,
            Ok(_) => panic!("reading past the physical capacity must fault"),
        };
        assert!(
            error.message.contains("approved") || error.message.contains("capacity"),
            "the fault must be an honest memory-discipline refusal: {}",
            error.message
        );
    }

    #[test]
    fn length_past_capacity_is_refused_at_execution_start() {
        use native::Op::*;
        // Every memory bank is exactly CAP bytes: a length past capacity
        // cannot even represent the input object, so execution must refuse
        // up front.  Otherwise a trivial artifact reading only early bytes
        // completes a witness that silently dropped input bytes [CAP, len),
        // and one reading late bytes faults mid-stream with a message that
        // never names the real problem.
        let role = exec_fixture_role();
        let steps = [
            (
                0,
                LoadByte {
                    to: Reg::A,
                    base: Reg::S,
                    displacement: 0,
                },
                1,
            ),
            (1, Ret, 1),
        ];
        let mut code = BTreeMap::new();
        code.insert(
            role,
            steps
                .into_iter()
                .map(|(pc, op, next)| (pc, (op, next)))
                .collect(),
        );
        let outcome = native_run(
            &code,
            role,
            arguments(role, CAP + 1),
            Memory::new(CAP + 1),
            64,
        );
        let error = match outcome {
            Err(error) => error,
            Ok(_) => panic!("length past capacity must refuse execution"),
        };
        assert!(
            error.message.contains("capacity"),
            "the refusal must name the capacity boundary: {}",
            error.message
        );
        // The boundary itself stays executable: length exactly CAP is the
        // largest witness the memory can represent.
        let outcome = native_run(&code, role, arguments(role, CAP), Memory::new(CAP), 64);
        assert!(
            outcome.is_ok(),
            "length exactly CAP must execute: {:?}",
            outcome.err().map(|d| d.message)
        );
    }

    #[test]
    fn scratch_larger_than_capacity_is_refused_at_execution_start() {
        use native::Op::*;
        // `scratch len*2` at length 64 declares a 128-byte arena, which the
        // CAP-byte scratch memory cannot hold.  Silently resolving the size
        // to zero would fence every arena access off with a message about
        // output prefixes and input writes that never names the real
        // problem - refuse at execution start instead.
        let spec_text = "length 64..=64
abi output-input-len
scratch len*2
output[0] = trunc8(const32(0))
";
        let package = crate::registry::CustomPackage {
            name: "amber-oversize-scratch-fixture",
            entries: vec![crate::registry::CustomEntry {
                name: "oversize_scratch_fixture",
                contract: "oversize.scratch.fixture.v1",
                spec: crate::spec::parse_spec(spec_text).expect("fixture spec parses"),
                spec_text: spec_text.to_string(),
                native_forms: Vec::new(),
                wasm_forms: Vec::new(),
            }],
            targets: vec![crate::common::Target::Native],
        };
        crate::registry::register_package(package).expect("fixture registers");
        let role = Role::Custom("oversize_scratch_fixture");
        let steps = [(0, Ret, 0)];
        let mut code = BTreeMap::new();
        code.insert(
            role,
            steps
                .into_iter()
                .map(|(pc, op, next)| (pc, (op, next)))
                .collect(),
        );
        let outcome = native_run(&code, role, arguments(role, 64), Memory::new(64), 64);
        let error = match outcome {
            Err(error) => error,
            Ok(_) => panic!("an arena the memory cannot hold must refuse execution"),
        };
        assert!(
            error.message.contains("scratch") && error.message.contains("capacity"),
            "the refusal must name the scratch arena and the capacity boundary: {}",
            error.message
        );
    }

    #[test]
    fn input_and_scratch_reads_coexist_through_one_region() {
        use native::Op::*;
        // One execution reads an input byte below len and a scratch byte past
        // len through the same input bank: input[0] into output[0], the
        // scratch roundtrip into output[1].  The region split is exactly
        // positional - neither access disturbs the other's discipline.
        let spec_text = "length 4..=4
abi output-input-len
scratch len
output[0] = trunc8(const32(0))
output[1] = trunc8(const32(0))
";
        let package = crate::registry::CustomPackage {
            name: "amber-scratch-mixed-fixture",
            entries: vec![crate::registry::CustomEntry {
                name: "scratch_mixed_fixture",
                contract: "scratch.mixed.fixture.v1",
                spec: crate::spec::parse_spec(spec_text).expect("fixture spec parses"),
                spec_text: spec_text.to_string(),
                native_forms: Vec::new(),
                wasm_forms: Vec::new(),
            }],
            targets: vec![crate::common::Target::Native],
        };
        crate::registry::register_package(package).expect("fixture registers");
        let mixed = [
            // input[0] -> output[0] through rsi directly.
            (
                0,
                LoadByte {
                    to: Reg::A,
                    base: Reg::S,
                    displacement: 0,
                },
                1,
            ),
            (1, Store, 2),
            // scratch base in r8, write then read back, land in output[1].
            (2, Mov(Reg::R8, Reg::S), 3),
            (3, Add64(Reg::R8, Reg::N), 4),
            (4, Mov(Reg::R9, Reg::D), 5),
            (5, Mov(Reg::D, Reg::R8), 6),
            (6, Imm(Reg::A, 99), 7),
            (7, Store, 8),
            (8, Imm(Reg::A, 0), 9),
            (
                9,
                LoadByte {
                    to: Reg::A,
                    base: Reg::D,
                    displacement: 0,
                },
                10,
            ),
            (10, Mov(Reg::D, Reg::R9), 11),
            (11, StoreDisp(1), 12),
            (12, Ret, 12),
        ];
        let args = vec![
            Value::Pointer(Region::Output, 0),
            Value::Pointer(Region::Input, 0),
            Value::number(4),
        ];
        let outcome = native_steps(Role::Custom("scratch_mixed_fixture"), &mixed, args, 4);
        let value = outcome.unwrap_or_else(|error| {
            panic!("mixed input/scratch execution must run: {}", error.message)
        });
        // output[0] is the input byte - symbolic in this execution, so the
        // check is semantic: under a concrete input bank it must evaluate to
        // that bank's first byte, while output[1] is exactly the concrete
        // roundtripped scratch byte.
        assert_eq!(
            value.memory.output[1].concrete(),
            Some(99),
            "the scratch roundtrip byte must survive mixed execution"
        );
        let input = [77u8, 0, 0, 0];
        assert_eq!(
            value.memory.output[0].eval(&input, &[], &[]),
            Some(77),
            "output[0] must be exactly the input byte semantically"
        );
        // And the input byte read must not have initialized or disturbed
        // any scratch cell.
        assert!(
            value.memory.scratch_initialized[1..]
                .iter()
                .all(|flag| !*flag),
            "only the written scratch cell may be initialized"
        );
    }

    #[test]
    fn scratch_access_requires_the_declaration() {
        use native::Op::*;
        // The plain execution fixture declares no scratch arena: the same
        // input-past-len store must fault rather than silently classify.
        let role = exec_fixture_role();
        let store = [
            (0, Mov(Reg::R8, Reg::S), 1),
            (1, Add64(Reg::R8, Reg::N), 2),
            (2, Mov(Reg::D, Reg::R8), 3),
            (3, Imm(Reg::A, 42), 4),
            (4, Store, 5),
            (5, Ret, 5),
        ];
        let args = vec![
            Value::Pointer(Region::Output, 0),
            Value::Pointer(Region::Input, 0),
            Value::number(1),
        ];
        assert!(
            native_steps(role, &store, args, 1).is_err(),
            "scratch-range writes without the declaration must fault"
        );
    }

    fn run_repro_as(
        steps: &[(usize, native::Op, usize)],
        arguments: Vec<Value>,
        role: Role,
    ) -> Result<ResultValue, Diagnostic> {
        let mut code = BTreeMap::new();
        for (pc, op, next) in steps {
            code.insert(*pc, (op.clone(), *next));
        }
        let mut program = BTreeMap::new();
        program.insert(role, code);
        let len = arguments
            .iter()
            .filter_map(|value| match value {
                Value::Pointer(Region::Input, offset) => Some(offset + 1),
                _ => None,
            })
            .max()
            .unwrap_or(1);
        native_run(&program, role, arguments, Memory::new(len), 64)
    }

    #[test]
    fn wide_byte_upper_bits_are_not_invented_by_width32_conversions() {
        // WideByte is the low-byte residue of width-32 arithmetic: the low
        // eight bits are exact, while the upper bits are unknown.  A zero
        // residue therefore does not mean the machine value is zero.  Byte
        // stores may observe the residue, but width-32/64 bitvector
        // conversions and zero-extension must fail closed rather than
        // inventing zero upper bits.
        let wide = Value::WideByte(Byte::literal(0));
        assert_eq!(
            wide.byte().expect("the low byte residue is exact"),
            Byte::literal(0)
        );
        assert!(
            wide.bitvector32().is_err(),
            "width-32 conversion must not invent upper bits"
        );
        assert!(
            wide.bitvector64().is_err(),
            "width-64 conversion must not invent upper bits"
        );
        assert!(
            wide.zero_extend_byte().is_err(),
            "zero-extension must not invent upper bits"
        );
    }

    #[test]
    fn shr64_uses_the_full_width_and_six_bit_count() {
        use native::Op::*;
        let execute = |initial: u64, count: u8| {
            let program = [
                (0, Shr64(Reg::C, count), 1),
                (1, Mov(Reg::A, Reg::C), 2),
                (2, Store, 3),
                (3, Ret, 3),
            ];
            let result = run_repro_as(
                &program,
                vec![
                    Value::Pointer(Region::Output, 0),
                    Value::Pointer(Region::Input, 0),
                    Value::number(0),
                    Value::BitVector(Box::new(Bv::const64(initial))),
                ],
                exec_fixture_role(),
            )
            .expect("the shift repro executes");
            result.memory.output[0]
                .bitvector()
                .expect("shift output is a bitvector")
                .constant_value()
        };
        assert_eq!(
            execute(1, 32),
            Some(0),
            "shr64 by 32 must not wrap the count to zero as a width-32 shift does"
        );
        assert_eq!(
            execute(1u64 << 32, 32),
            Some(1),
            "shr64 must preserve upper-half bits instead of truncating to width 32"
        );
        assert_eq!(
            execute(1u64 << 32, 96),
            Some(1),
            "the x86 count uses the low six bits: 96 is the same data shift as 32"
        );
    }

    #[test]
    fn wasm_byte_arithmetic_cannot_leak_width32_upper_bits_into_control() {
        use crate::wasm::Op::*;
        // A width-32 counterexample shape: `(input + 256) - input` is 256
        // on real Wasm even though its low byte is zero.  The affine byte
        // slice may track that low byte for stores, but `i32.eqz` observes
        // the whole width-32 value.  This execution must fail closed: the
        // low-byte-zero residue is not a full-width zero constant, and any
        // conversion that treated it as one would invert the branch.
        let ops = [
            Get(1),
            Load8(0),
            I32Const(256),
            I32Add,
            Get(1),
            Load8(0),
            I32Sub,
            I32Eqz,
            Set(2),
            I32Const(1),
            Get(2),
            I32Sub,
            Get(1),
            Load8(0),
            I32Add,
            Set(2),
            Get(0),
            Get(2),
            Store8(0),
            Return,
        ];
        let code: Vec<_> = ops
            .into_iter()
            .enumerate()
            .map(|(at, op)| crate::wasm::Instruction { offset: at, op })
            .collect();
        let outcome = wasm_run(
            &code,
            Role::Copy,
            arguments(Role::Copy, 1),
            Memory::new(1),
            64,
        );
        let error = match outcome {
            Err(error) => error,
            Ok(_) => panic!("width-32 byte overflow must not become a control constant"),
        };
        assert!(
            error.message.contains("unmodeled"),
            "the failure must refuse the unrepresented upper bits: {}",
            error.message
        );
    }

    #[test]
    fn wasm_memory_offsets_are_thirty_three_bit_mathematical_addresses() {
        use crate::wasm::Op::*;
        // input+1 plus the unsigned offset 0xffffffff is the 33-bit
        // effective address 0x1_0000_0000 in WebAssembly, not input+0 after
        // a signed or wrapping reinterpretation.  The access must fault
        // rather than reading input[0].
        let ops = [
            Get(1),
            I32Const(1),
            I32Add,
            Load8(u32::MAX),
            Set(2),
            Get(0),
            Get(2),
            Store8(0),
            Return,
        ];
        let code: Vec<_> = ops
            .into_iter()
            .enumerate()
            .map(|(at, op)| crate::wasm::Instruction { offset: at, op })
            .collect();
        let outcome = wasm_run(
            &code,
            Role::Copy,
            arguments(Role::Copy, 1),
            Memory::new(1),
            64,
        );
        let error = match outcome {
            Err(error) => error,
            Ok(_) => panic!("a 33-bit effective address must not wrap into the input region"),
        };
        assert!(
            error.message.contains("outside"),
            "the failure must be the memory boundary, not a missing opcode: {}",
            error.message
        );
    }

    #[test]
    fn wasm_memory_stores_use_the_same_widened_effective_address() {
        use crate::wasm::Op::*;
        // Initialize output[1] legitimately, then attempt the same byte
        // store through output+1 with static offset 0xffffffff.  The real
        // effective address is 0x1_0000_0000 and traps; a signed/wrapping
        // reinterpretation would overwrite output[0] and complete.
        let ops = [
            Get(0),
            I32Const(1),
            I32Add,
            Get(1),
            Load8(0),
            Store8(0),
            Get(0),
            I32Const(1),
            I32Add,
            Get(1),
            Load8(0),
            Store8(u32::MAX),
            Return,
        ];
        let code: Vec<_> = ops
            .into_iter()
            .enumerate()
            .map(|(at, op)| crate::wasm::Instruction { offset: at, op })
            .collect();
        let outcome = wasm_run(
            &code,
            Role::Copy,
            arguments(Role::Copy, 2),
            Memory::new(2),
            64,
        );
        assert!(
            outcome.is_err(),
            "a widened out-of-bounds store must not overwrite the output prefix"
        );
    }

    #[test]
    fn narrow_pointer_arithmetic_is_refused_not_mismodelled() {
        use native::Op::*;
        // inc edi on an output pointer: the hardware zeroes the upper half
        // of the full address, so the region base cannot survive.  The
        // model must refuse rather than keep a base+offset that the real
        // execution does not have — the reviewer's repro segfaulted on
        // Linux while the old model verified a store through it.
        let narrow = [(0, Inc32(Reg::D), 1), (1, Ret, 1)];
        let outcome = run_repro(&narrow, vec![Value::Pointer(Region::Output, 0)]);
        let error = match outcome {
            Err(error) => error,
            Ok(_) => panic!("32-bit pointer arithmetic is unsupported"),
        };
        assert!(
            error.message.contains("abstract pointer"),
            "unexpected diagnostic: {}",
            error.message
        );
        // The width-64 forms keep working: inc rdi / dec rdi roundtrip
        // back onto the original pointer, and the store lands exactly
        // where the output contract expects it.
        let wide = [
            (0, Inc64(Reg::D), 1),
            (1, Dec64(Reg::D), 2),
            (2, Imm(Reg::A, 1), 3),
            (3, Store, 4),
            (4, Ret, 4),
        ];
        let outcome = run_repro(&wide, vec![Value::Pointer(Region::Output, 0)]);
        assert!(
            outcome.is_ok(),
            "64-bit pointer arithmetic must keep working: {:?}",
            outcome.err().map(|d| d.message)
        );
        // dec edi is equally refused.
        let narrow_dec = [(0, Dec32(Reg::D), 1), (1, Ret, 1)];
        assert!(run_repro(&narrow_dec, vec![Value::Pointer(Region::Output, 0)]).is_err());
    }

    #[test]
    fn dec32_of_input_dependent_bitvector_uses_the_width32_algebra() {
        use native::Op::*;
        // movzx eax, byte [rsi]; dec eax; mov byte [rdi], al — the
        // reviewer's repro.  The decrement of an input-dependent bitvector
        // previously fell into the affine path and died as unsupported
        // even though the algebra can express it exactly.
        let input_dependent = Value::BitVector(Box::new(
            Bv::atom8(Region::Input, 0)
                .zext32()
                .expect("byte zero-extends"),
        ));
        let program = [
            (0, Dec32(Reg::C), 1),
            (1, Mov32(Reg::A, Reg::C), 2),
            (2, Store, 3),
            (3, Ret, 3),
        ];
        let result = run_repro(
            &program,
            vec![
                Value::Pointer(Region::Output, 0),
                Value::Pointer(Region::Input, 0),
                Value::number(0),
                input_dependent,
            ],
        );
        let Ok(result) = result else {
            panic!(
                "dec eax of an input byte must not be unsupported: {:?}",
                result.err().map(|d| d.message)
            );
        };
        // The stored byte evaluates input-by-input exactly like the
        // hardware: byte - 1 wrapping at width 32, low byte observed.
        let byte = result.memory.output[0]
            .bitvector()
            .expect("bitvector output");
        for (x, expected) in [(0u8, 255u8), (1, 0), (127, 126), (128, 127), (255, 254)] {
            let input = [x; CAP];
            let lanes = byte.eval_all(&input, &input, &input).expect("decided");
            assert_eq!(
                *lanes.last().expect("root node") as u8,
                expected,
                "input {x}"
            );
        }
    }

    /// Execution-driven certified refinement: the machine ACTUALLY executes
    /// a hand-built program (inc of a zero-extended input byte, low byte
    /// stored), and the resulting output bitvector is bridged into the shared
    /// bitvector world and certified identical to the sail-x86 inc semantics
    /// composed the same way.  Unlike the construction-replication
    /// certificates in bitsbridge, NOTHING here is replicated: the arithmetic
    /// under certification is whatever the machine's dispatch, value algebra,
    /// and store path actually produced.
    #[test]
    fn executed_inc32_then_store_refines_to_sail_inc_semantics() {
        use native::Op::*;
        let input_dependent = Value::BitVector(Box::new(
            Bv::atom8(Region::Input, 0)
                .zext32()
                .expect("byte zero-extends"),
        ));
        let program = [
            (0, Inc32(Reg::C), 1),
            (1, Mov32(Reg::A, Reg::C), 2),
            (2, Store, 3),
            (3, Ret, 3),
        ];
        let result = run_repro(
            &program,
            vec![
                Value::Pointer(Region::Output, 0),
                Value::Pointer(Region::Input, 0),
                Value::number(0),
                input_dependent,
            ],
        )
        .expect("the program terminates");
        let byte = result.memory.output[0]
            .bitvector()
            .expect("bitvector output");

        // Bridge the machine-computed output into the shared bitvector world.
        let mut bv = crate::bv::Bvx::new();
        let machine_side = {
            let mut bridge = crate::bitsbridge::BitsBridge::new(&mut bv);
            bridge.translate(&byte).expect("output translates")
        };
        // Sail reference: the same input byte (the bridge names atoms
        // atom_<region>_<index>, so this is the same variable), zero-extended
        // to width 32, incremented by the sail semantics, low 8 bits taken.
        let x8 = bv.var("atom_input_0", 8);
        let x32 = bv.zext(x8, 24);
        let cf_in = bv.var("cf_in", 1);
        let out = crate::isa_x86::inc(&mut bv, 32, x32, cf_in);
        let low8 = bv.extract(out.result, 7, 0);
        crate::refine::prove_identical(&mut bv, machine_side, low8)
            .expect("executed output refines to sail inc semantics");
    }

    /// The same execution-driven refinement for a wider composition: add two
    /// zero-extended input bytes at width 32, shift right one, add a third -
    /// the shape of the PNG Average predictor step - certified against the
    /// sail add and shift semantics composed identically.
    #[test]
    fn executed_avg_step_refines_to_composed_sail_semantics() {
        use native::Op::*;
        let byte0 = Value::BitVector(Box::new(
            Bv::atom8(Region::Input, 0).zext32().expect("zext"),
        ));
        let byte1 = Value::BitVector(Box::new(
            Bv::atom8(Region::Input, 1).zext32().expect("zext"),
        ));
        // c = in0 + in1; c = c >> 1; a = c (width-32 move); store low byte.
        let program = [
            (0, Add32(Reg::C, Reg::N), 1),
            (1, Shr32(Reg::C, 1), 2),
            (2, Mov32(Reg::A, Reg::C), 3),
            (3, Store, 4),
            (4, Ret, 4),
        ];
        let result = run_repro_as(
            &program,
            vec![
                Value::Pointer(Region::Output, 0),
                Value::Pointer(Region::Input, 0),
                byte0,
                byte1,
            ],
            Role::AvgSpan,
        );
        let Ok(result) = result else {
            panic!(
                "the average-shaped step must execute: {:?}",
                result.err().map(|d| d.message)
            );
        };
        let byte = result.memory.output[0]
            .bitvector()
            .expect("bitvector output");
        let mut bv = crate::bv::Bvx::new();
        let machine_side = {
            let mut bridge = crate::bitsbridge::BitsBridge::new(&mut bv);
            bridge.translate(&byte).expect("output translates")
        };
        let x8 = bv.var("atom_input_0", 8);
        let y8 = bv.var("atom_input_1", 8);
        let x32 = bv.zext(x8, 24);
        let y32 = bv.zext(y8, 24);
        let sum = crate::isa_x86::add(&mut bv, 32, x32, y32);
        let one = bv.constant(32, 1);
        // The sail shift semantics is parameterized by count; the machine's
        // Shr32(reg, 1) is exactly count 1, certified separately in refine.
        let shifted = bv.lshr(sum.result, one);
        let low8 = bv.extract(shifted, 7, 0);
        crate::refine::prove_identical(&mut bv, machine_side, low8)
            .expect("executed average step refines to composed sail semantics");
    }

    /// The flagship execution-driven correspondence: the machine executes
    /// cmp plus cmovae through its own internal construction (ule32 of the
    /// operands in machine order, then a dataflow select), and the stored
    /// output is certified against the sail-x86 carry-flag reading of the
    /// same comparison.  This is the chain every cmovae in the artifact
    /// vocabulary actually executes, certified end to end with no
    /// replication: cmp's condition construction, cmov's select, and the
    /// store path all come from the machine's own dispatch.
    #[test]
    fn executed_cmp_cmovae_refines_to_sail_carry_semantics() {
        use native::Op::*;
        let byte0 = Value::BitVector(Box::new(
            Bv::atom8(Region::Input, 0).zext32().expect("zext"),
        ));
        let byte1 = Value::BitVector(Box::new(
            Bv::atom8(Region::Input, 1).zext32().expect("zext"),
        ));
        // a = 0; b = 1; cmp n, c; cmovae a, b; store al.  Arguments land
        // in D,S,N,C order, so N is byte0 and C is byte1: cmp n, c
        // subtracts byte1 from byte0, the borrow sets CF exactly when
        // byte0 <u byte1, and cmovae copies when CF is clear - the output
        // is 1 when byte0 >=u byte1 and 0 otherwise.
        let program = [
            (0, Imm(Reg::A, 0), 1),
            (1, Imm(Reg::B, 1), 2),
            (2, Cmp32(Reg::N, Reg::C), 3),
            (
                3,
                Cmov32(native::CmovCondition::AboveEqual, Reg::A, Reg::B),
                4,
            ),
            (4, Store, 5),
            (5, Ret, 5),
        ];
        let result = run_repro(
            &program,
            vec![
                Value::Pointer(Region::Output, 0),
                Value::Pointer(Region::Input, 0),
                byte0,
                byte1,
            ],
        );
        let Ok(result) = result else {
            panic!(
                "cmp/cmovae must execute: {:?}",
                result.err().map(|d| d.message)
            );
        };
        let byte = result.memory.output[0]
            .bitvector()
            .expect("bitvector output");
        let mut bv = crate::bv::Bvx::new();
        let machine_side = {
            let mut bridge = crate::bitsbridge::BitsBridge::new(&mut bv);
            bridge.translate(&byte).expect("output translates")
        };
        // Sail reference: subtract the bytes at width 32, read the carry
        // flag, select 1 when carry is clear.  The sail sub semantics is
        // exactly what the hardware cmp computes.
        let x8 = bv.var("atom_input_0", 8);
        let y8 = bv.var("atom_input_1", 8);
        let x32 = bv.zext(x8, 24);
        let y32 = bv.zext(y8, 24);
        let sub = crate::isa_x86::sub(&mut bv, 32, x32, y32);
        let one32 = bv.constant(32, 1);
        let zero32 = bv.constant(32, 0);
        let cf_clear = bv.not(sub.flags.cf);
        let selected = bv.ite(cf_clear, one32, zero32);
        let low8 = bv.extract(selected, 7, 0);
        crate::refine::prove_identical(&mut bv, machine_side, low8)
            .expect("executed cmp/cmovae refines to sail carry semantics");
    }

    /// Execution-driven refinement through the actual memory subsystem:
    /// the program loads a byte from input memory with the zero-extending
    /// load, increments it, and stores the low byte.  The certificate covers
    /// the load path, the zero extension, the increment arithmetic, and the
    /// store path as the machine actually wires them - the input byte enters
    /// through Memory's symbolic atoms rather than an injected register
    /// value.
    #[test]
    fn executed_load_inc_store_refines_to_sail_through_memory() {
        use native::Op::*;
        let program = [
            (
                0,
                LoadByte {
                    to: Reg::C,
                    base: Reg::S,
                    displacement: 0,
                },
                1,
            ),
            (1, Inc32(Reg::C), 2),
            (2, Mov32(Reg::A, Reg::C), 3),
            (3, Store, 4),
            (4, Ret, 4),
        ];
        let result = run_repro_as(
            &program,
            vec![
                Value::Pointer(Region::Output, 0),
                Value::Pointer(Region::Input, 0),
            ],
            Role::PaethSpan,
        );
        let Ok(result) = result else {
            panic!(
                "load/inc/store must execute: {:?}",
                result.err().map(|d| d.message)
            );
        };
        let byte = result.memory.output[0]
            .bitvector()
            .expect("bitvector output");
        let mut bv = crate::bv::Bvx::new();
        let machine_side = {
            let mut bridge = crate::bitsbridge::BitsBridge::new(&mut bv);
            bridge.translate(&byte).expect("output translates")
        };
        let x8 = bv.var("atom_input_0", 8);
        let x32 = bv.zext(x8, 24);
        let cf_in = bv.var("cf_in", 1);
        let out = crate::isa_x86::inc(&mut bv, 32, x32, cf_in);
        let low8 = bv.extract(out.result, 7, 0);
        crate::refine::prove_identical(&mut bv, machine_side, low8)
            .expect("executed load/inc/store refines to sail through memory");
    }

    /// The Paeth absolute-difference core, execution-driven: the machine
    /// runs the actual artifact idiom - subtract, test for sign, negate a
    /// copy, cmovs - and the stored output is certified against an
    /// INDEPENDENT reference form of absolute difference (the unsigned
    /// min/max subtraction, which shares no structure with the sign-bit
    /// idiom).  The certificate covers the machine's sub/test/neg/cmov
    /// chain as it actually executes, and the idiom-level mathematics is
    /// the same content the compositional bitsbridge certificates carry,
    /// now validated through the machine's own dispatch.
    #[test]
    fn executed_absdiff_idiom_refines_to_independent_reference() {
        use native::Op::*;
        let byte0 = Value::BitVector(Box::new(
            Bv::atom8(Region::Input, 0).zext32().expect("zext"),
        ));
        let byte1 = Value::BitVector(Box::new(
            Bv::atom8(Region::Input, 1).zext32().expect("zext"),
        ));
        // n = x - y; b = n; neg b; test n; cmovs n, b; store low byte.
        // N holds byte0 and C byte1 (arguments land in D,S,N,C order).
        // The test must come after the negation: NEG writes the sign flag
        // on hardware, so the machine correctly invalidates the cmov
        // condition there, and the artifact order re-tests the difference
        // immediately before the cmov.
        let program = [
            (0, Sub32(Reg::N, Reg::C), 1),
            (1, Mov32(Reg::B, Reg::N), 2),
            (2, Neg32(Reg::B), 3),
            (3, Test32(Reg::N), 4),
            (4, Cmov32(native::CmovCondition::Sign, Reg::N, Reg::B), 5),
            (5, Mov32(Reg::A, Reg::N), 6),
            (6, Store, 7),
            (7, Ret, 7),
        ];
        let result = run_repro_as(
            &program,
            vec![
                Value::Pointer(Region::Output, 0),
                Value::Pointer(Region::Input, 0),
                byte0,
                byte1,
            ],
            Role::PaethSpan,
        );
        let Ok(result) = result else {
            panic!(
                "absdiff idiom must execute: {:?}",
                result.err().map(|d| d.message)
            );
        };
        let byte = result.memory.output[0]
            .bitvector()
            .expect("bitvector output");
        let mut bv = crate::bv::Bvx::new();
        let machine_side = {
            let mut bridge = crate::bitsbridge::BitsBridge::new(&mut bv);
            bridge.translate(&byte).expect("output translates")
        };
        // Independent reference: |x - y| = if x <u y then y - x else x - y,
        // sharing no structure with the sign-bit idiom under test.
        let x8 = bv.var("atom_input_0", 8);
        let y8 = bv.var("atom_input_1", 8);
        let x32 = bv.zext(x8, 24);
        let y32 = bv.zext(y8, 24);
        let x_lt_y = bv.ult(x32, y32);
        let xy = crate::isa_x86::sub(&mut bv, 32, x32, y32);
        let yx = crate::isa_x86::sub(&mut bv, 32, y32, x32);
        let absdiff = bv.ite(x_lt_y, yx.result, xy.result);
        let low8 = bv.extract(absdiff, 7, 0);
        crate::refine::prove_identical(&mut bv, machine_side, low8)
            .expect("executed absdiff idiom refines to the independent reference");
    }

    /// Batch execution-driven coverage of the remaining artifact arithmetic
    /// vocabulary: dec, xor, and-imm, not.  Each program executes through
    /// native_run and the stored byte is certified against the sail-level
    /// semantics.  Pure logical instructions use the bitvector primitives
    /// directly as their reference - bitwise xor/and/not ARE the sail
    /// semantics for the result value - while dec goes through isa_x86.
    #[test]
    fn executed_dec_xor_and_not_refine_to_sail_semantics() {
        use native::Op::*;
        let byte0 = || {
            Value::BitVector(Box::new(
                Bv::atom8(Region::Input, 0).zext32().expect("zext"),
            ))
        };
        let byte1 = || {
            Value::BitVector(Box::new(
                Bv::atom8(Region::Input, 1).zext32().expect("zext"),
            ))
        };
        let args = || {
            vec![
                Value::Pointer(Region::Output, 0),
                Value::Pointer(Region::Input, 0),
                byte0(),
                byte1(),
            ]
        };
        let extract = |result: &ResultValue| {
            result.memory.output[0]
                .bitvector()
                .expect("bitvector output")
                .clone()
        };
        // dec: same shape as the inc certificate.
        let dec_program = [
            (0, Dec32(Reg::N), 1),
            (1, Mov32(Reg::A, Reg::N), 2),
            (2, Store, 3),
            (3, Ret, 3),
        ];
        let result = run_repro(&dec_program, args()).expect("dec executes");
        let mut bv = crate::bv::Bvx::new();
        let machine_side = {
            let mut bridge = crate::bitsbridge::BitsBridge::new(&mut bv);
            bridge.translate(&extract(&result)).expect("translates")
        };
        let x8 = bv.var("atom_input_0", 8);
        let x32 = bv.zext(x8, 24);
        let cf_in = bv.var("cf_in", 1);
        let out = crate::isa_x86::dec(&mut bv, 32, x32, cf_in);
        let low8 = bv.extract(out.result, 7, 0);
        crate::refine::prove_identical(&mut bv, machine_side, low8)
            .expect("executed dec refines to sail dec");

        // xor of two input bytes.
        let xor_program = [
            (0, Xor32(Reg::N, Reg::C), 1),
            (1, Mov32(Reg::A, Reg::N), 2),
            (2, Store, 3),
            (3, Ret, 3),
        ];
        let result = run_repro_as(&xor_program, args(), exec_fixture_role()).expect("xor executes");
        let mut bv = crate::bv::Bvx::new();
        let machine_side = {
            let mut bridge = crate::bitsbridge::BitsBridge::new(&mut bv);
            bridge.translate(&extract(&result)).expect("translates")
        };
        let x8 = bv.var("atom_input_0", 8);
        let x32 = bv.zext(x8, 24);
        let y8 = bv.var("atom_input_1", 8);
        let y32 = bv.zext(y8, 24);
        let xored = bv.xor(x32, y32);
        let low8 = bv.extract(xored, 7, 0);
        crate::refine::prove_identical(&mut bv, machine_side, low8)
            .expect("executed xor refines to bitwise xor");

        // and with the immediate mask 0x0f.
        let and_program = [
            (0, And32Imm(Reg::N, 0x0f), 1),
            (1, Mov32(Reg::A, Reg::N), 2),
            (2, Store, 3),
            (3, Ret, 3),
        ];
        let result = run_repro_as(&and_program, args(), exec_fixture_role()).expect("and executes");
        let mut bv = crate::bv::Bvx::new();
        let machine_side = {
            let mut bridge = crate::bitsbridge::BitsBridge::new(&mut bv);
            bridge.translate(&extract(&result)).expect("translates")
        };
        let x8 = bv.var("atom_input_0", 8);
        let x32 = bv.zext(x8, 24);
        let mask = bv.constant(32, 0x0f);
        let masked = bv.and(x32, mask);
        let low8 = bv.extract(masked, 7, 0);
        crate::refine::prove_identical(&mut bv, machine_side, low8)
            .expect("executed and-imm refines to bitwise and");

        // not of an input byte.
        let not_program = [
            (0, Not32(Reg::N), 1),
            (1, Mov32(Reg::A, Reg::N), 2),
            (2, Store, 3),
            (3, Ret, 3),
        ];
        let result = run_repro_as(&not_program, args(), exec_fixture_role()).expect("not executes");
        let mut bv = crate::bv::Bvx::new();
        let machine_side = {
            let mut bridge = crate::bitsbridge::BitsBridge::new(&mut bv);
            bridge.translate(&extract(&result)).expect("translates")
        };
        let x8 = bv.var("atom_input_0", 8);
        let x32 = bv.zext(x8, 24);
        let negated = bv.not(x32);
        let low8 = bv.extract(negated, 7, 0);
        crate::refine::prove_identical(&mut bv, machine_side, low8)
            .expect("executed not refines to bitwise not");
    }

    /// The test/cmovnz chain execution-driven: output is 1 when the input
    /// byte is nonzero and 0 when it is zero - the machine's own
    /// nonzero32 construction feeding the dataflow select, certified
    /// against the sail-level zero comparison.
    #[test]
    fn executed_test_cmovnz_refines_to_sail_zero_semantics() {
        use native::Op::*;
        let byte0 = Value::BitVector(Box::new(
            Bv::atom8(Region::Input, 0).zext32().expect("zext"),
        ));
        // a = 0; b = 1; test n; cmovnz a, b; store al.
        let program = [
            (0, Imm(Reg::A, 0), 1),
            (1, Imm(Reg::B, 1), 2),
            (2, Test32(Reg::N), 3),
            (3, Cmov32(native::CmovCondition::Nonzero, Reg::A, Reg::B), 4),
            (4, Store, 5),
            (5, Ret, 5),
        ];
        let result = run_repro(
            &program,
            vec![
                Value::Pointer(Region::Output, 0),
                Value::Pointer(Region::Input, 0),
                byte0,
            ],
        )
        .expect("test/cmovnz executes");
        let byte = result.memory.output[0]
            .bitvector()
            .expect("bitvector output");
        let mut bv = crate::bv::Bvx::new();
        let machine_side = {
            let mut bridge = crate::bitsbridge::BitsBridge::new(&mut bv);
            bridge.translate(&byte).expect("translates")
        };
        let x8 = bv.var("atom_input_0", 8);
        let x32 = bv.zext(x8, 24);
        let zero32 = bv.constant(32, 0);
        let one32 = bv.constant(32, 1);
        let is_zero = bv.eq(x32, zero32);
        let selected = bv.ite(is_zero, zero32, one32);
        let low8 = bv.extract(selected, 7, 0);
        crate::refine::prove_identical(&mut bv, machine_side, low8)
            .expect("executed test/cmovnz refines to sail zero semantics");
    }

    /// Push/pop ordering execution-driven: a value pushed and popped back
    /// must round-trip exactly - the machine's abstract stack discipline is
    /// the same ordering the sail-level pushpop semantics were
    /// hardware-validated for.  The certificate covers the composition as
    /// executed: push, pop into a different register, store the low byte.
    /// The popped register cannot be callee-saved (the return discipline
    /// requires those to stay unspecified), so the round trip lands in N.
    #[test]
    fn executed_push_pop_roundtrip_refines_to_identity() {
        use native::Op::*;
        let byte0 = Value::BitVector(Box::new(
            Bv::atom8(Region::Input, 0).zext32().expect("zext"),
        ));
        // push c; pop n; a = n; store - with byte0 in C.
        let program = [
            (0, Push(Reg::C), 1),
            (1, Pop(Reg::N), 2),
            (2, Mov32(Reg::A, Reg::N), 3),
            (3, Store, 4),
            (4, Ret, 4),
        ];
        let result = run_repro_as(
            &program,
            vec![
                Value::Pointer(Region::Output, 0),
                Value::Pointer(Region::Input, 0),
                Value::number(0),
                byte0,
            ],
            exec_fixture_role(),
        );
        let Ok(result) = result else {
            panic!(
                "push/pop round trip must execute: {:?}",
                result.err().map(|d| d.message)
            );
        };
        let byte = result.memory.output[0]
            .bitvector()
            .expect("bitvector output");
        let mut bv = crate::bv::Bvx::new();
        let machine_side = {
            let mut bridge = crate::bitsbridge::BitsBridge::new(&mut bv);
            bridge.translate(&byte).expect("translates")
        };
        // Reference: the identity - the input byte itself.
        let x8 = bv.var("atom_input_0", 8);
        crate::refine::prove_identical(&mut bv, machine_side, x8)
            .expect("push/pop round trip refines to identity");
    }

    /// Translate an affine machine Byte into the shared bitvector world:
    /// constant plus sum of coefficient-times-atom terms, all at width 8,
    /// where wrapping is exactly the mod-256 arithmetic the affine
    /// algebra implements.  Coefficient multiplication is constant
    /// multiplication, built as a shift-add composition over the
    /// coefficient's set bits - exact modular multiplication at width 8.
    /// Atom variables share the bitsbridge naming so translations compose
    /// with the nonlinear fragment's variables.
    fn affine_byte_to_bvx(bv: &mut crate::bv::Bvx, byte: &Byte) -> crate::bv::Ref {
        let mut acc = bv.constant(8, u64::from(byte.constant));
        for (atom, coefficient) in byte.terms.iter().copied() {
            let region = match atom.region {
                Region::Input => "input",
                Region::Previous => "previous",
                Region::Output => "output",
                Region::Scratch => "scratch",
            };
            let name = format!("atom_{region}_{}", atom.index);
            let x = bv.var(&name, 8);
            let mut term: Option<crate::bv::Ref> = None;
            for bit in 0..8u32 {
                if coefficient & (1 << bit) == 0 {
                    continue;
                }
                let shifted = if bit == 0 {
                    x
                } else {
                    let amount = bv.constant(8, u64::from(bit));
                    bv.shl(x, amount)
                };
                term = Some(match term {
                    None => shifted,
                    Some(prev) => bv.add(prev, shifted),
                });
            }
            if let Some(term) = term {
                acc = bv.add(acc, term);
            }
        }
        acc
    }

    /// The affine byte-addition fragment, execution-driven: the PNG up/sub
    /// filter arithmetic runs through the affine representation (Load under
    /// an additive role produces affine bytes, AddByte combines them), and
    /// the stored output byte is certified against the sail width-8
    /// addition of the same input bytes.  This closes the last uncertified
    /// scalar arithmetic fragment: the affine algebra is exact by
    /// construction, and now the execution of its operations is certified
    /// against sail semantics end to end.
    #[test]
    fn executed_addbyte_refines_to_sail_width8_addition() {
        use native::Op::*;
        // a = mem[s]; a = a + mem[n]; store - the shape of the PNG
        // up/sub filter byte arithmetic.
        // len 2 follows the input read at index 1, so the return
        // discipline requires both output prefix bytes initialized: the
        // same sum is stored at positions 0 and 1, and position 0 is the
        // one certified.
        let program = [
            (0, Load, 1),
            (1, AddByte, 2),
            (2, Store, 3),
            (3, StoreDisp(1), 4),
            (4, Ret, 4),
        ];
        let result = run_repro(
            &program,
            vec![
                Value::Pointer(Region::Output, 0),
                Value::Pointer(Region::Input, 0),
                Value::Pointer(Region::Input, 1),
            ],
        );
        let Ok(result) = result else {
            panic!(
                "affine byte addition must execute: {:?}",
                result.err().map(|d| d.message)
            );
        };
        let byte = result.memory.output[0]
            .affine()
            .expect("affine output byte")
            .clone();
        let mut bv = crate::bv::Bvx::new();
        let machine_side = affine_byte_to_bvx(&mut bv, &byte);
        let x8 = bv.var("atom_input_0", 8);
        let y8 = bv.var("atom_input_1", 8);
        let sum = crate::isa_x86::add(&mut bv, 8, x8, y8);
        crate::refine::prove_identical(&mut bv, machine_side, sum.result)
            .expect("executed affine byte addition refines to sail width-8 addition");
    }

    #[test]
    fn nonlinear_bitwise_and_is_rejected_but_constant_masks_are_linear() {
        let x = Value::Byte(Byte::from_region(Region::Input, 0));
        let y = Value::Byte(Byte::from_region(Region::Input, 1));
        let error = x.bitwise_and(&y).unwrap_err();
        assert!(error.contains("nonlinear"), "{error}");
        let masked = x.bitwise_and(&Value::number(1)).unwrap();
        let replicated = masked.bitwise_negate().unwrap();
        let Value::Bits32(replicated) = replicated else {
            panic!("zero-one negation produces a replicated bit word");
        };
        assert!(replicated.constant_value().is_none());
        let error = x.bitwise_negate().unwrap_err();
        assert!(error.contains("nonlinear"), "{error}");
    }

    #[test]
    fn multi_atom_byte_evaluation_is_modular() {
        let byte = multi_atom_byte();
        let input = [3u8; CAP];
        let previous = [251u8; CAP];
        let output = [255u8; CAP];
        // 7 + 3 + 251 + 255 = 516 = 4 mod 256.
        assert_eq!(byte.eval(&input, &previous, &output), Some(4));
        // Atoms outside the supplied banks evaluate to a missing byte.
        assert_eq!(byte.eval(&[], &previous, &output), None);
    }
}
