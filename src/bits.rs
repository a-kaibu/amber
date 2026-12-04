use crate::{common::CAP, machine::Region};
use serde::{Deserialize, Serialize, ser::SerializeTuple};

/// Number of independently addressable bits in each 64-byte memory region.
const REGION_BITS: usize = CAP * 8;
const BITSPACE_BITS: usize = 3 * REGION_BITS;
const BITSPACE_WORDS: usize = BITSPACE_BITS / 64;

/// One Boolean memory-input atom. The canonical ordering is the derived
/// lexicographic order of region, byte index, and bit index. Bit zero is the
/// least significant bit of its byte. Indexes are deliberately limited to the
/// physical 64-byte model used by this proof slice.
#[derive(Debug, Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
pub struct BitAtom {
    pub region: Region,
    pub index: usize,
    pub bit: u8,
}

impl BitAtom {
    pub fn new(region: Region, index: usize, bit: u8) -> Option<Self> {
        (index < CAP && bit < 8).then_some(Self { region, index, bit })
    }

    fn position(self) -> usize {
        (self.region as usize) * REGION_BITS + self.index * 8 + self.bit as usize
    }

    fn at_position(position: usize) -> Self {
        let region = match position / REGION_BITS {
            0 => Region::Input,
            1 => Region::Previous,
            _ => Region::Output,
        };
        let local = position % REGION_BITS;
        Self {
            region,
            index: local / 8,
            bit: (local % 8) as u8,
        }
    }
}

impl Serialize for BitAtom {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        // A tuple rather than a verbose object keeps large CRC evidence within
        // the fixed wire bound while preserving the explicit region/index/bit
        // schema and deterministic ordering.
        let mut tuple = serializer.serialize_tuple(3)?;
        tuple.serialize_element(&self.region)?;
        tuple.serialize_element(&self.index)?;
        tuple.serialize_element(&self.bit)?;
        tuple.end()
    }
}

impl<'de> Deserialize<'de> for BitAtom {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let (region, index, bit) = <(Region, usize, u8)>::deserialize(deserializer)?;
        Self::new(region, index, bit).ok_or_else(|| {
            serde::de::Error::custom("bit atom outside the 64-byte, 8-bit memory model")
        })
    }
}

/// A GF(2)-affine Boolean term: a constant bit plus the XOR of a canonical
/// set of memory atoms. Membership is represented as a fixed bitset indexed
/// in the same canonical order as `BitAtom`, so duplicate insertion cancels
/// and semantic equality is structural equality.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub struct BitTerm {
    constant: bool,
    words: [u64; BITSPACE_WORDS],
}

impl Default for BitTerm {
    fn default() -> Self {
        Self::zero()
    }
}

#[derive(Serialize)]
struct BitTermWire<'a> {
    constant: bool,
    xor: &'a [BitAtom],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OwnedBitTermWire {
    constant: bool,
    xor: Vec<BitAtom>,
}

impl Serialize for BitTerm {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let atoms: Vec<_> = self.atoms().collect();
        BitTermWire {
            constant: self.constant,
            xor: &atoms,
        }
        .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for BitTerm {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let wire = OwnedBitTermWire::deserialize(deserializer)?;
        let mut term = Self::constant(wire.constant);
        for atom in wire.xor {
            term.xor_atom(atom);
        }
        Ok(term)
    }
}

impl BitTerm {
    pub fn zero() -> Self {
        Self {
            constant: false,
            words: [0; BITSPACE_WORDS],
        }
    }

    pub fn constant(constant: bool) -> Self {
        Self {
            constant,
            words: [0; BITSPACE_WORDS],
        }
    }

    pub fn atom(atom: BitAtom) -> Self {
        let mut term = Self::zero();
        term.xor_atom(atom);
        term
    }

    fn xor_atom(&mut self, atom: BitAtom) {
        let position = atom.position();
        self.words[position / 64] ^= 1u64 << (position % 64);
    }

    pub fn xor_assign(&mut self, rhs: &Self) {
        self.constant ^= rhs.constant;
        for (left, right) in self.words.iter_mut().zip(rhs.words) {
            *left ^= right;
        }
    }

    pub fn xored(&self, rhs: &Self) -> Self {
        let mut result = *self;
        result.xor_assign(rhs);
        result
    }

    pub fn is_zero(&self) -> bool {
        !self.constant && self.words.iter().all(|word| *word == 0)
    }

    pub fn constant_value(&self) -> Option<bool> {
        (self.words.iter().all(|word| *word == 0)).then_some(self.constant)
    }

    /// Referenced atoms in canonical order.
    pub fn atoms(&self) -> impl Iterator<Item = BitAtom> + '_ {
        (0..BITSPACE_BITS).filter_map(|position| {
            (self.words[position / 64] & (1u64 << (position % 64)) != 0)
                .then(|| BitAtom::at_position(position))
        })
    }

    pub fn atom_count(&self) -> usize {
        self.words
            .iter()
            .map(|word| word.count_ones() as usize)
            .sum()
    }

    pub fn eval(&self, input: &[u8], previous: &[u8], output: &[u8]) -> Option<bool> {
        let mut value = self.constant;
        for atom in self.atoms() {
            let bank = match atom.region {
                Region::Input => input,
                Region::Previous => previous,
                Region::Output => output,
            };
            value ^= (bank.get(atom.index)? >> atom.bit) & 1 != 0;
        }
        Some(value)
    }
}

/// Eight GF(2)-affine lanes representing one byte, least significant lane
/// first. The serialized form is explicitly width tagged.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct BitByte {
    lanes: [BitTerm; 8],
}

#[derive(Serialize)]
struct BitByteWire<'a> {
    width: u8,
    lanes: &'a [BitTerm; 8],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OwnedBitByteWire {
    width: u8,
    lanes: [BitTerm; 8],
}

impl Serialize for BitByte {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        BitByteWire {
            width: 8,
            lanes: &self.lanes,
        }
        .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for BitByte {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let wire = OwnedBitByteWire::deserialize(deserializer)?;
        if wire.width != 8 {
            return Err(serde::de::Error::custom(
                "GF(2) byte expression width must be 8",
            ));
        }
        Ok(Self { lanes: wire.lanes })
    }
}

impl BitByte {
    pub fn constant(byte: u8) -> Self {
        Self {
            lanes: std::array::from_fn(|bit| BitTerm::constant((byte >> bit) & 1 != 0)),
        }
    }

    pub fn atom_byte(region: Region, index: usize) -> Self {
        Self {
            lanes: std::array::from_fn(|bit| {
                BitTerm::atom(BitAtom::new(region, index, bit as u8).expect("in-range bit"))
            }),
        }
    }

    pub fn lane(&self, bit: usize) -> &BitTerm {
        &self.lanes[bit]
    }

    pub fn lanes(&self) -> &[BitTerm; 8] {
        &self.lanes
    }

    pub fn atoms(&self) -> impl Iterator<Item = BitAtom> + '_ {
        self.lanes.iter().flat_map(BitTerm::atoms)
    }

    pub fn xor_assign(&mut self, rhs: &Self) {
        for (left, right) in self.lanes.iter_mut().zip(&rhs.lanes) {
            left.xor_assign(right);
        }
    }

    pub fn eval(&self, input: &[u8], previous: &[u8], output: &[u8]) -> Option<u8> {
        let mut byte = 0;
        for (bit, lane) in self.lanes.iter().enumerate() {
            byte |= u8::from(lane.eval(input, previous, output)?) << bit;
        }
        Some(byte)
    }

    pub fn constant_value(&self) -> Option<u8> {
        let mut byte = 0;
        for (bit, lane) in self.lanes.iter().enumerate() {
            byte |= u8::from(lane.constant_value()?) << bit;
        }
        Some(byte)
    }

    pub fn atom_count(&self) -> usize {
        self.lanes.iter().map(BitTerm::atom_count).sum()
    }
}

/// Thirty-two GF(2)-affine lanes used internally for exact core-Wasm i32 and
/// narrow x86-64 32-bit bitwise operations.
#[derive(Debug, Clone, Eq, PartialEq)]
pub(crate) struct BitWord {
    lanes: [BitTerm; 32],
}

impl BitWord {
    pub(crate) fn constant(word: u32) -> Self {
        Self {
            lanes: std::array::from_fn(|bit| BitTerm::constant((word >> bit) & 1 != 0)),
        }
    }

    pub(crate) fn from_byte(byte: &BitByte) -> Self {
        let mut lanes = [BitTerm::zero(); 32];
        lanes[..8].copy_from_slice(byte.lanes());
        Self { lanes }
    }

    pub(crate) fn constant_value(&self) -> Option<u32> {
        let mut word = 0;
        for (bit, lane) in self.lanes.iter().enumerate() {
            word |= u32::from(lane.constant_value()?) << bit;
        }
        Some(word)
    }

    pub(crate) fn xor_assign(&mut self, rhs: &Self) {
        for (left, right) in self.lanes.iter_mut().zip(&rhs.lanes) {
            left.xor_assign(right);
        }
    }

    pub(crate) fn xor_constant(&mut self, constant: u32) {
        for (bit, lane) in self.lanes.iter_mut().enumerate() {
            if (constant >> bit) & 1 != 0 {
                lane.xor_assign(&BitTerm::constant(true));
            }
        }
    }

    pub(crate) fn and_constant(&mut self, mask: u32) {
        for (bit, lane) in self.lanes.iter_mut().enumerate() {
            if (mask >> bit) & 1 == 0 {
                *lane = BitTerm::zero();
            }
        }
    }

    pub(crate) fn anded_constant(mut self, mask: u32) -> Self {
        self.and_constant(mask);
        self
    }

    /// Exact logical right shift. The caller passes the WebAssembly/x86
    /// already width-limited count; counts are modulo 32 at the operation
    /// boundary before this function is used.
    pub(crate) fn shift_right_logical(&mut self, shift: u32) {
        let shift = (shift % 32) as usize;
        if shift == 0 {
            return;
        }
        for lane in 0..32 {
            self.lanes[lane] = if lane + shift < 32 {
                self.lanes[lane + shift]
            } else {
                BitTerm::zero()
            };
        }
    }

    /// If this word is numerically either zero or one, return its low Boolean
    /// term. This is the exact precondition under which two's-complement
    /// negation is the GF(2)-linear replication operation used by tableless
    /// CRC update networks.
    pub(crate) fn zero_one_bit(&self) -> Option<BitTerm> {
        self.lanes[1..]
            .iter()
            .all(BitTerm::is_zero)
            .then(|| self.lanes[0])
    }

    pub(crate) fn replicate(bit: BitTerm) -> Self {
        Self { lanes: [bit; 32] }
    }

    pub(crate) fn low_byte(&self) -> BitByte {
        let mut lanes = [BitTerm::zero(); 8];
        lanes.copy_from_slice(&self.lanes[..8]);
        BitByte { lanes }
    }
}

/// Structural GF(2) obligation for the PNG/IEEE reflected CRC32 of the first
/// `len` input bytes. The polynomial is 0xEDB88320, the initial state is
/// 0xffffffff, the final state is XORed with 0xffffffff, and the result lanes
/// are exposed as four little-endian bytes. This recurrence is the same
/// tableless linear xor/shift network admitted in the machine model; no lookup
/// table or unmodeled nonlinear multiplication is involved.
pub fn crc32_output(len: usize) -> [BitByte; 4] {
    assert!(len <= CAP, "CRC32 contract length exceeds 64 bytes");
    const POLY: u32 = 0xedb8_8320;
    let mut crc = BitWord::constant(0xffff_ffff);
    for index in 0..len {
        crc.xor_assign(&BitWord::from_byte(&BitByte::atom_byte(
            Region::Input,
            index,
        )));
        for _ in 0..8 {
            let low = crc.lanes[0];
            crc.shift_right_logical(1);
            for (bit, lane) in crc.lanes.iter_mut().enumerate() {
                if (POLY >> bit) & 1 != 0 {
                    lane.xor_assign(&low);
                }
            }
        }
    }
    crc.xor_constant(0xffff_ffff);
    std::array::from_fn(|byte| {
        let mut lanes = [BitTerm::zero(); 8];
        lanes.copy_from_slice(&crc.lanes[byte * 8..byte * 8 + 8]);
        BitByte { lanes }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn bit_terms_are_canonical_and_deterministic() {
        let a = BitAtom::new(Region::Input, 3, 2).unwrap();
        let b = BitAtom::new(Region::Previous, 1, 7).unwrap();
        let c = BitAtom::new(Region::Output, 0, 0).unwrap();
        let mut term = BitTerm::constant(true);
        term.xor_atom(c);
        term.xor_atom(a);
        term.xor_atom(b);
        term.xor_atom(b); // duplicate membership cancels in GF(2)
        assert_eq!(term.atoms().collect::<Vec<_>>(), vec![a, c]);
        let serialized = serde_json::to_value(term).unwrap();
        assert_eq!(
            serialized,
            json!({
                "constant": true,
                "xor": [["input", 3, 2], ["output", 0, 0]],
            })
        );
        assert_eq!(serde_json::from_value::<BitTerm>(serialized).unwrap(), term);
        let shuffled = serde_json::from_value::<BitTerm>(json!({
            "constant": true,
            "xor": [["output", 0, 0], ["input", 3, 2], ["previous", 1, 7], ["previous", 1, 7]],
        }))
        .unwrap();
        assert_eq!(shuffled, term);
        assert!(
            serde_json::from_value::<BitTerm>(json!({
                "constant": false,
                "xor": [["input", 64, 0]],
            }))
            .is_err()
        );
        assert!(
            serde_json::from_value::<BitByte>(json!({
                "width": 32,
                "lanes": [],
            }))
            .is_err()
        );
    }

    #[test]
    fn bitwise_lane_operations_are_linear() {
        let input = BitWord::from_byte(&BitByte::atom_byte(Region::Input, 2));
        let mut shifted = input.clone();
        shifted.shift_right_logical(1);
        assert_eq!(shifted.constant_value(), None);
        let input_bytes = [0x80u8; CAP];
        let empty = [0u8; CAP];
        assert_eq!(
            shifted.low_byte().eval(&input_bytes, &empty, &empty),
            Some(0x40)
        );

        let zero_one = input.clone().anded_constant(1);
        assert!(zero_one.zero_one_bit().is_some());
        let replicated = BitWord::replicate(zero_one.zero_one_bit().unwrap());
        assert_eq!(replicated.constant_value(), None);
        // bit 0 of input[2]=1 is one, so its replicated negation is all ones.
        let low_bit_set = [1u8; CAP];
        assert_eq!(
            replicated.low_byte().eval(&low_bit_set, &empty, &empty),
            Some(0xff)
        );
        assert!(input.zero_one_bit().is_none());
    }

    fn eval_crc(len: usize, source: &[u8]) -> [u8; 4] {
        let empty = [0u8; CAP];
        let mut padded = [0u8; CAP];
        padded[..source.len()].copy_from_slice(source);
        let output = crc32_output(len);
        std::array::from_fn(|index| {
            output[index]
                .eval(&padded, &empty, &empty)
                .expect("input atoms are in range")
        })
    }

    #[test]
    fn crc32_terms_match_known_ieee_vectors() {
        assert_eq!(eval_crc(0, &[]), [0, 0, 0, 0]);
        // zlib.crc32(b"123456789") == 0xcbf43926, stored little-endian.
        assert_eq!(eval_crc(9, b"123456789"), [0x26, 0x39, 0xf4, 0xcb]);
        assert_eq!(eval_crc(1, b"a"), [0x43, 0xbe, 0xb7, 0xe8]);
    }

    #[test]
    fn crc32_late_output_bytes_have_dense_input_bit_support() {
        let empty = crc32_output(0);
        assert!(empty.iter().all(|byte| byte.atom_count() == 0));
        let full = crc32_output(64);
        let memberships: Vec<_> = full.iter().map(BitByte::atom_count).collect();
        assert_eq!(memberships, [2003, 1958, 2013, 2015]);
        for byte in full {
            for lane in byte.lanes() {
                assert!(lane.atom_count() >= 239);
            }
        }
    }
}
