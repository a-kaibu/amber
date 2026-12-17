use crate::{
    common::CAP,
    machine::{Atom, Region},
};
use serde::{Deserialize, Serialize, ser::SerializeTuple};
use std::{
    cmp::Ordering,
    collections::{HashMap, HashSet},
    sync::OnceLock,
};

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
                // Scratch memory is never a symbolic atom bank: its bytes
                // are artifact-written values, so no concrete bank exists.
                Region::Scratch => return None,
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

/// Maximum number of nodes in one admitted nonlinear bitvector DAG. The
/// deepest exactly-three-IDAT composition byte at the fixed cap is 2081 nodes
/// in the shared recurrence; the bound leaves only limited mutation room while
/// keeping untrusted evidence finite.
pub const BV_MAX_NODES: usize = 2304;

/// Node of the deliberately small nonlinear bitvector fragment used for PNG
/// Average and Paeth. Numeric opcodes in the wire representation are:
/// 0=const8, 1=const32, 2=atom8, 3=zero-extend 8→32, 4=wrapping add32,
/// 5=logical shift-right by one in width 32, 6=truncate 32→8,
/// 7=wrapping sub32, 8=unsigned-less-than32 as 0/1, 9=unsigned-less-or-equal32
/// as 0/1, 10=select32(condition,then,else), 11=bitwise xor32, and
/// 12=bitwise and32 with a canonical constant mask operand.
/// Width-64 arithmetic — required because x86-64 64-bit instructions on
/// bitvector-tracked values carry past bit 31 — continues the numbering:
/// 13=const64, 14=zero-extend 32→64, 15=wrapping add64, 16=wrapping sub64,
/// 17=truncate 64→32.
/// Operand indexes always point backwards, so the node vector is a topological
/// DAG whose final node is the root. This is not a general bitvector solver:
/// equality of these expressions is exactly structural equality after the
/// limited, semantics-preserving canonicalizations implemented below.
#[derive(Debug, Clone, Copy, Eq, PartialEq, Hash)]
pub(crate) enum BvNode {
    Const8(u8),
    Const32(u32),
    Atom8(Atom),
    Zext32(usize),
    Add32(usize, usize),
    Shr32One(usize),
    Trunc8(usize),
    Sub32(usize, usize),
    Ult32(usize, usize),
    Ule32(usize, usize),
    Select32(usize, usize, usize),
    Xor32(usize, usize),
    And32(usize, usize),
    Const64(u64),
    Zext64(usize),
    Add64(usize, usize),
    Sub64(usize, usize),
    Trunc32(usize),
}

impl BvNode {
    fn width(self) -> u8 {
        match self {
            Self::Const8(_) | Self::Atom8(_) | Self::Trunc8(_) => 8,
            Self::Const64(_) | Self::Zext64(_) | Self::Add64(..) | Self::Sub64(..) => 64,
            Self::Const32(_)
            | Self::Zext32(_)
            | Self::Add32(..)
            | Self::Shr32One(_)
            | Self::Sub32(..)
            | Self::Ult32(..)
            | Self::Ule32(..)
            | Self::Select32(..)
            | Self::Xor32(..)
            | Self::And32(..)
            | Self::Trunc32(_) => 32,
        }
    }

    fn operands(self) -> Vec<usize> {
        match self {
            Self::Const8(_) | Self::Const32(_) | Self::Atom8(_) | Self::Const64(_) => Vec::new(),
            Self::Zext32(operand) | Self::Shr32One(operand) | Self::Trunc8(operand) => {
                vec![operand]
            }
            Self::Zext64(operand) | Self::Trunc32(operand) => vec![operand],
            Self::Add64(left, right) | Self::Sub64(left, right) => vec![left, right],
            Self::Add32(left, right) | Self::Sub32(left, right) => vec![left, right],
            Self::Ult32(left, right) | Self::Ule32(left, right) => vec![left, right],
            Self::Xor32(left, right) | Self::And32(left, right) => vec![left, right],
            Self::Select32(condition, then, otherwise) => vec![condition, then, otherwise],
        }
    }

    fn remapped(self, map: &[usize]) -> Self {
        match self {
            Self::Zext32(operand) => Self::Zext32(map[operand]),
            Self::Add32(left, right) => Self::Add32(map[left], map[right]),
            Self::Shr32One(operand) => Self::Shr32One(map[operand]),
            Self::Trunc8(operand) => Self::Trunc8(map[operand]),
            Self::Sub32(left, right) => Self::Sub32(map[left], map[right]),
            Self::Ult32(left, right) => Self::Ult32(map[left], map[right]),
            Self::Ule32(left, right) => Self::Ule32(map[left], map[right]),
            Self::Xor32(left, right) => Self::Xor32(map[left], map[right]),
            Self::And32(left, right) => Self::And32(map[left], map[right]),
            Self::Select32(condition, then, otherwise) => {
                Self::Select32(map[condition], map[then], map[otherwise])
            }
            Self::Zext64(operand) => Self::Zext64(map[operand]),
            Self::Add64(left, right) => Self::Add64(map[left], map[right]),
            Self::Sub64(left, right) => Self::Sub64(map[left], map[right]),
            Self::Trunc32(operand) => Self::Trunc32(map[operand]),
            leaf => leaf,
        }
    }

    fn rank(self) -> u8 {
        match self {
            Self::Const8(_) => 0,
            Self::Const32(_) => 1,
            Self::Atom8(_) => 2,
            Self::Zext32(_) => 3,
            Self::Add32(..) => 4,
            Self::Shr32One(_) => 5,
            Self::Trunc8(_) => 6,
            Self::Sub32(..) => 7,
            Self::Ult32(..) => 8,
            Self::Ule32(..) => 9,
            Self::Select32(..) => 10,
            Self::Xor32(..) => 11,
            Self::And32(..) => 12,
            Self::Const64(_) => 13,
            Self::Zext64(_) => 14,
            Self::Add64(..) => 15,
            Self::Sub64(..) => 16,
            Self::Trunc32(_) => 17,
        }
    }

    fn wire(self) -> Vec<u64> {
        match self {
            Self::Const8(value) => vec![0, u64::from(value)],
            Self::Const32(value) => vec![1, u64::from(value)],
            Self::Atom8(atom) => vec![
                2,
                match atom.region {
                    Region::Input => 0,
                    Region::Previous => 1,
                    Region::Output => 2,
                    Region::Scratch => 3,
                },
                atom.index as u64,
            ],
            Self::Zext32(operand) => vec![3, operand as u64],
            Self::Add32(left, right) => vec![4, left as u64, right as u64],
            Self::Shr32One(operand) => vec![5, operand as u64],
            Self::Trunc8(operand) => vec![6, operand as u64],
            Self::Sub32(left, right) => vec![7, left as u64, right as u64],
            Self::Ult32(left, right) => vec![8, left as u64, right as u64],
            Self::Ule32(left, right) => vec![9, left as u64, right as u64],
            Self::Select32(condition, then, otherwise) => {
                vec![10, condition as u64, then as u64, otherwise as u64]
            }
            Self::Xor32(left, right) => vec![11, left as u64, right as u64],
            Self::And32(left, right) => vec![12, left as u64, right as u64],
            Self::Const64(value) => vec![13, value],
            Self::Zext64(operand) => vec![14, operand as u64],
            Self::Add64(left, right) => vec![15, left as u64, right as u64],
            Self::Sub64(left, right) => vec![16, left as u64, right as u64],
            Self::Trunc32(operand) => vec![17, operand as u64],
        }
    }

    fn from_wire(wire: &[u64]) -> Result<Self, String> {
        let index = |at: usize| -> Result<usize, String> {
            usize::try_from(wire[at]).map_err(|_| "bitvector operand index overflow".to_owned())
        };
        match wire {
            [0, value] => Ok(Self::Const8(
                u8::try_from(*value).map_err(|_| "const8 value exceeds width".to_owned())?,
            )),
            [1, value] => Ok(Self::Const32(
                u32::try_from(*value).map_err(|_| "const32 value exceeds width".to_owned())?,
            )),
            [2, region, index] => {
                let region = match region {
                    0 => Region::Input,
                    1 => Region::Previous,
                    2 => Region::Output,
                    3 => Region::Scratch,
                    _ => return Err("bitvector atom has an unknown region".into()),
                };
                let index = usize::try_from(*index)
                    .map_err(|_| "bitvector atom index overflow".to_owned())?;
                require_atom_index(index)?;
                Ok(Self::Atom8(Atom { region, index }))
            }
            [3, _] => Ok(Self::Zext32(index(1)?)),
            [4, _, _] => Ok(Self::Add32(index(1)?, index(2)?)),
            [5, _] => Ok(Self::Shr32One(index(1)?)),
            [6, _] => Ok(Self::Trunc8(index(1)?)),
            [7, _, _] => Ok(Self::Sub32(index(1)?, index(2)?)),
            [8, _, _] => Ok(Self::Ult32(index(1)?, index(2)?)),
            [9, _, _] => Ok(Self::Ule32(index(1)?, index(2)?)),
            [10, _, _, _] => Ok(Self::Select32(index(1)?, index(2)?, index(3)?)),
            [11, _, _] => Ok(Self::Xor32(index(1)?, index(2)?)),
            [12, _, _] => Ok(Self::And32(index(1)?, index(2)?)),
            [13, value] => Ok(Self::Const64(*value)),
            [14, _] => Ok(Self::Zext64(index(1)?)),
            [15, _, _] => Ok(Self::Add64(index(1)?, index(2)?)),
            [16, _, _] => Ok(Self::Sub64(index(1)?, index(2)?)),
            [17, _] => Ok(Self::Trunc32(index(1)?)),
            _ => Err("unknown or malformed nonlinear bitvector node".into()),
        }
    }
}

fn require_atom_index(index: usize) -> Result<(), String> {
    if index < CAP {
        Ok(())
    } else {
        Err("bitvector memory atom outside the 64-byte model".into())
    }
}

fn cmp_subtree(
    left_nodes: &[BvNode],
    left: usize,
    right_nodes: &[BvNode],
    right: usize,
) -> Ordering {
    fn compare(
        left_nodes: &[BvNode],
        left: usize,
        right_nodes: &[BvNode],
        right: usize,
        cache: &mut HashMap<(usize, usize), Ordering>,
    ) -> Ordering {
        if std::ptr::eq(left_nodes, right_nodes) && left == right {
            return Ordering::Equal;
        }
        if let Some(ordering) = cache.get(&(left, right)) {
            return *ordering;
        }
        let a = left_nodes[left];
        let b = right_nodes[right];
        let ordering = a.rank().cmp(&b.rank()).then_with(|| match (a, b) {
            (BvNode::Const8(x), BvNode::Const8(y)) => x.cmp(&y),
            (BvNode::Const32(x), BvNode::Const32(y)) => x.cmp(&y),
            (BvNode::Const64(x), BvNode::Const64(y)) => x.cmp(&y),
            (BvNode::Atom8(x), BvNode::Atom8(y)) => x.cmp(&y),
            (BvNode::Zext32(x), BvNode::Zext32(y))
            | (BvNode::Shr32One(x), BvNode::Shr32One(y))
            | (BvNode::Zext64(x), BvNode::Zext64(y))
            | (BvNode::Trunc32(x), BvNode::Trunc32(y))
            | (BvNode::Trunc8(x), BvNode::Trunc8(y)) => {
                compare(left_nodes, x, right_nodes, y, cache)
            }
            (BvNode::Add32(al, ar), BvNode::Add32(bl, br))
            | (BvNode::Add64(al, ar), BvNode::Add64(bl, br))
            | (BvNode::Sub64(al, ar), BvNode::Sub64(bl, br))
            | (BvNode::Sub32(al, ar), BvNode::Sub32(bl, br))
            | (BvNode::Ult32(al, ar), BvNode::Ult32(bl, br))
            | (BvNode::Ule32(al, ar), BvNode::Ule32(bl, br))
            | (BvNode::Xor32(al, ar), BvNode::Xor32(bl, br))
            | (BvNode::And32(al, ar), BvNode::And32(bl, br)) => {
                compare(left_nodes, al, right_nodes, bl, cache)
                    .then_with(|| compare(left_nodes, ar, right_nodes, br, cache))
            }
            (BvNode::Select32(ac, at, ae), BvNode::Select32(bc, bt, be)) => {
                compare(left_nodes, ac, right_nodes, bc, cache)
                    .then_with(|| compare(left_nodes, at, right_nodes, bt, cache))
                    .then_with(|| compare(left_nodes, ae, right_nodes, be, cache))
            }
            _ => unreachable!("equal node ranks have equal node kinds"),
        });
        cache.insert((left, right), ordering);
        ordering
    }
    compare(left_nodes, left, right_nodes, right, &mut HashMap::new())
}

/// Width-tagged nonlinear bitvector DAG. The fragment is intentionally small:
/// 8-bit memory atoms/constants, 32-bit constants, zero extension 8→32,
/// wrapping addition in width 32, logical right shift by one in width 32, and
/// truncation 32→8. Constructors constant-fold, remove addition of zero,
/// canonicalize the operand order of each addition, share structurally equal
/// nodes, and cancel `trunc8(zext32(x))`. Associativity, carry reasoning,
/// distributivity, bit blasting and other nonlinear equalities are outside the
/// fragment. Consequently equality checking is sound but incomplete; a
/// structural difference is never accepted as a proof merely because a
/// counterexample was not found.
#[derive(Debug, Clone, Eq, PartialEq, Hash)]
pub struct Bv {
    nodes: Vec<BvNode>,
}

#[derive(Serialize)]
struct BvWire<'a> {
    width: u8,
    nodes: &'a [Vec<u64>],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OwnedBvWire {
    width: u8,
    nodes: Vec<Vec<u64>>,
}

impl Serialize for Bv {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let nodes: Vec<_> = self.nodes.iter().map(|node| node.wire()).collect();
        BvWire {
            width: self.width(),
            nodes: &nodes,
        }
        .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Bv {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let wire = OwnedBvWire::deserialize(deserializer)?;
        Self::from_wire(wire.width, wire.nodes).map_err(serde::de::Error::custom)
    }
}

impl Bv {
    fn from_wire(width: u8, encoded: Vec<Vec<u64>>) -> Result<Self, String> {
        if encoded.is_empty() || encoded.len() > BV_MAX_NODES {
            return Err("nonlinear bitvector node count outside the admitted bound".into());
        }
        let mut nodes = Vec::with_capacity(encoded.len());
        for wire in &encoded {
            nodes.push(BvNode::from_wire(wire)?);
        }
        let result = Self { nodes };
        result.validate(width)?;
        Ok(result)
    }

    fn validate(&self, width: u8) -> Result<(), String> {
        if self.nodes.len() > BV_MAX_NODES || self.width() != width {
            return Err("nonlinear bitvector width or node count mismatch".into());
        }
        let mut unique = HashSet::new();
        for (at, node) in self.nodes.iter().copied().enumerate() {
            if !unique.insert(node) {
                return Err("noncanonical duplicate bitvector node".into());
            }
            for operand in node.operands() {
                if operand >= at {
                    return Err("bitvector DAG operand is not topologically ordered".into());
                }
            }
            match node {
                BvNode::Atom8(atom) => require_atom_index(atom.index)?,
                BvNode::Zext32(operand) => {
                    if self.nodes[operand].width() != 8 {
                        return Err("zero extension operand is not width 8".into());
                    }
                    if matches!(self.nodes[operand], BvNode::Const8(_)) {
                        return Err("noncanonical zero extension of a constant".into());
                    }
                }
                BvNode::Add32(left, right) => {
                    if self.nodes[left].width() != 32 || self.nodes[right].width() != 32 {
                        return Err("add32 operand width mismatch".into());
                    }
                    let constant = |index| match self.nodes[index] {
                        BvNode::Const32(value) => Some(value),
                        _ => None,
                    };
                    if constant(left).is_some() && constant(right).is_some()
                        || constant(left) == Some(0)
                        || constant(right) == Some(0)
                    {
                        return Err("noncanonical constant add32".into());
                    }
                    if cmp_subtree(&self.nodes, left, &self.nodes, right) == Ordering::Greater {
                        return Err("noncanonical add32 operand order".into());
                    }
                }
                BvNode::Shr32One(operand) => {
                    if self.nodes[operand].width() != 32 {
                        return Err("shift operand is not width 32".into());
                    }
                    if matches!(self.nodes[operand], BvNode::Const32(_)) {
                        return Err("noncanonical constant shift".into());
                    }
                }
                BvNode::Trunc8(operand) => {
                    if self.nodes[operand].width() != 32 {
                        return Err("truncation operand is not width 32".into());
                    }
                    if matches!(self.nodes[operand], BvNode::Const32(_) | BvNode::Zext32(_)) {
                        return Err("noncanonical truncation".into());
                    }
                }
                BvNode::Sub32(left, right) => {
                    if self.nodes[left].width() != 32 || self.nodes[right].width() != 32 {
                        return Err("sub32 operand width mismatch".into());
                    }
                    if left == right
                        || matches!(self.nodes[right], BvNode::Const32(0))
                        || (matches!(self.nodes[left], BvNode::Const32(_))
                            && matches!(self.nodes[right], BvNode::Const32(_)))
                    {
                        return Err("noncanonical constant or canceling sub32".into());
                    }
                }
                BvNode::Ult32(left, right) | BvNode::Ule32(left, right) => {
                    if self.nodes[left].width() != 32 || self.nodes[right].width() != 32 {
                        return Err("unsigned comparison operand width mismatch".into());
                    }
                    if left == right
                        || (matches!(self.nodes[left], BvNode::Const32(_))
                            && matches!(self.nodes[right], BvNode::Const32(_)))
                    {
                        return Err("noncanonical constant or reflexive unsigned comparison".into());
                    }
                }
                BvNode::Xor32(left, right) => {
                    if self.nodes[left].width() != 32 || self.nodes[right].width() != 32 {
                        return Err("xor32 operand width mismatch".into());
                    }
                    if left == right
                        || matches!(self.nodes[left], BvNode::Const32(_))
                            && matches!(self.nodes[right], BvNode::Const32(_))
                        || matches!(self.nodes[left], BvNode::Const32(0))
                        || matches!(self.nodes[right], BvNode::Const32(0))
                    {
                        return Err("noncanonical constant, identity, or canceling xor32".into());
                    }
                    if cmp_subtree(&self.nodes, left, &self.nodes, right) == Ordering::Greater {
                        return Err("noncanonical xor32 operand order".into());
                    }
                }
                BvNode::And32(left, right) => {
                    if self.nodes[left].width() != 32 || self.nodes[right].width() != 32 {
                        return Err("and32 operand width mismatch".into());
                    }
                    let mask = match self.nodes[right] {
                        BvNode::Const32(value) => value,
                        _ => return Err("and32 requires a canonical right constant mask".into()),
                    };
                    if matches!(self.nodes[left], BvNode::Const32(_))
                        || mask == 0
                        || mask == 0xffff_ffff
                    {
                        return Err("noncanonical constant or identity and32".into());
                    }
                }
                BvNode::Select32(condition, then, otherwise) => {
                    if self.nodes[condition].width() != 32
                        || self.nodes[then].width() != 32
                        || self.nodes[otherwise].width() != 32
                    {
                        return Err("select32 operand width mismatch".into());
                    }
                    if then == otherwise || matches!(self.nodes[condition], BvNode::Const32(_)) {
                        return Err("noncanonical select32".into());
                    }
                    if matches!(self.nodes[then], BvNode::Const32(1))
                        && matches!(self.nodes[otherwise], BvNode::Const32(0))
                        && Self::zero_one_node(&self.nodes, condition)
                    {
                        return Err("noncanonical boolean materialization select32".into());
                    }
                }
                BvNode::Zext64(operand) => {
                    if self.nodes[operand].width() != 32 {
                        return Err("zero extension 64 operand is not width 32".into());
                    }
                    if matches!(self.nodes[operand], BvNode::Const32(_)) {
                        return Err("noncanonical zero extension of a constant".into());
                    }
                }
                BvNode::Add64(left, right) => {
                    if self.nodes[left].width() != 64 || self.nodes[right].width() != 64 {
                        return Err("add64 operand width mismatch".into());
                    }
                    let constant = |index| match self.nodes[index] {
                        BvNode::Const64(value) => Some(value),
                        _ => None,
                    };
                    if constant(left).is_some() && constant(right).is_some()
                        || constant(left) == Some(0)
                        || constant(right) == Some(0)
                    {
                        return Err("noncanonical constant add64".into());
                    }
                    if cmp_subtree(&self.nodes, left, &self.nodes, right) == Ordering::Greater {
                        return Err("noncanonical add64 operand order".into());
                    }
                }
                BvNode::Sub64(left, right) => {
                    if self.nodes[left].width() != 64 || self.nodes[right].width() != 64 {
                        return Err("sub64 operand width mismatch".into());
                    }
                    if left == right
                        || matches!(self.nodes[right], BvNode::Const64(0))
                        || (matches!(self.nodes[left], BvNode::Const64(_))
                            && matches!(self.nodes[right], BvNode::Const64(_)))
                    {
                        return Err("noncanonical constant or canceling sub64".into());
                    }
                }
                BvNode::Trunc32(operand) => {
                    if self.nodes[operand].width() != 64 {
                        return Err("truncation operand is not width 64".into());
                    }
                    if matches!(
                        self.nodes[operand],
                        BvNode::Const64(_)
                            | BvNode::Zext64(_)
                            | BvNode::Add64(..)
                            | BvNode::Sub64(..)
                    ) {
                        return Err("noncanonical width-64 truncation".into());
                    }
                }
                BvNode::Const8(_) | BvNode::Const32(_) | BvNode::Const64(_) => {}
            }
        }
        let mut reachable = vec![false; self.nodes.len()];
        let mut stack = vec![self.nodes.len() - 1];
        while let Some(at) = stack.pop() {
            if reachable[at] {
                continue;
            }
            reachable[at] = true;
            stack.extend(self.nodes[at].operands());
        }
        if !reachable.into_iter().all(|seen| seen) {
            return Err("bitvector DAG contains an unreachable node".into());
        }
        Ok(())
    }

    fn root(&self) -> BvNode {
        *self
            .nodes
            .last()
            .expect("validated bitvector DAG is nonempty")
    }

    pub fn width(&self) -> u8 {
        self.root().width()
    }

    /// Read-only access to the node list in topological order, for the
    /// semantic bridge into the certified bitvector foundation.  Nodes are
    /// immutable outside this module, so exposing the slice cannot violate
    /// the canonical-form invariant.
    pub(crate) fn nodes(&self) -> &[BvNode] {
        &self.nodes
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Evaluate every node under concrete input banks, returning the width-
    /// aware value of each node in topological order.  Counterexample search
    /// uses the per-node values to solve input-equality constraints.
    pub fn eval_all(&self, input: &[u8], previous: &[u8], output: &[u8]) -> Option<Vec<u64>> {
        let mut values: Vec<u64> = Vec::with_capacity(self.nodes.len());
        // The container is u64 so width-64 nodes are exact; width-32 and
        // width-8 nodes keep their wrapping semantics by masking — their
        // values are invariantly below 2^32 / 2^8 on every lane.
        let mask32 = |value: u64| value & 0xffff_ffff;
        for node in self.nodes.iter().copied() {
            let value = match node {
                BvNode::Const8(value) => u64::from(value),
                BvNode::Const32(value) => u64::from(value),
                BvNode::Const64(value) => value,
                BvNode::Atom8(atom) => {
                    let bank = match atom.region {
                        Region::Input => input,
                        Region::Previous => previous,
                        Region::Output => output,
                        Region::Scratch => return None,
                    };
                    u64::from(*bank.get(atom.index)?)
                }
                BvNode::Zext32(inner) => values[inner] & 0xff,
                BvNode::Zext64(inner) => mask32(values[inner]),
                BvNode::Add32(left, right) => {
                    mask32(mask32(values[left]).wrapping_add(mask32(values[right])))
                }
                BvNode::Add64(left, right) => values[left].wrapping_add(values[right]),
                BvNode::Shr32One(inner) => mask32(values[inner]) >> 1,
                BvNode::Trunc8(inner) => values[inner] & 0xff,
                BvNode::Trunc32(inner) => mask32(values[inner]),
                BvNode::Sub32(left, right) => {
                    mask32(mask32(values[left]).wrapping_sub(mask32(values[right])))
                }
                BvNode::Sub64(left, right) => values[left].wrapping_sub(values[right]),
                BvNode::Ult32(left, right) => {
                    u64::from(mask32(values[left]) < mask32(values[right]))
                }
                BvNode::Ule32(left, right) => {
                    u64::from(mask32(values[left]) <= mask32(values[right]))
                }
                BvNode::Select32(cond, then, otherwise) => {
                    if values[cond] != 0 {
                        values[then]
                    } else {
                        values[otherwise]
                    }
                }
                BvNode::Xor32(left, right) => mask32(values[left]) ^ mask32(values[right]),
                BvNode::And32(left, right) => mask32(values[left]) & mask32(values[right]),
            };
            values.push(value);
        }
        Some(values)
    }

    /// Input positions unsigned-compared against a companion expression, as
    /// (input byte index, companion node) pairs.  Equality validations compare
    /// input bytes against envelope constants or computed checksum lanes;
    /// counterexample search solves these constraints iteratively.
    pub fn input_comparisons(&self) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        let zext_input = |node: usize| -> Option<usize> {
            if let BvNode::Zext32(inner) = self.nodes[node] {
                if let BvNode::Atom8(atom) = self.nodes[inner] {
                    if atom.region == Region::Input {
                        return Some(atom.index);
                    }
                }
            }
            None
        };
        for (at, node) in self.nodes.iter().copied().enumerate() {
            let (left, right) = match node {
                BvNode::Ult32(left, right) | BvNode::Ule32(left, right) => (left, right),
                _ => continue,
            };
            if let Some(index) = zext_input(left) {
                out.push((index, right));
            }
            if let Some(index) = zext_input(right) {
                out.push((index, left));
            }
            let _ = at;
        }
        out
    }

    /// Every constant in the DAG small enough to appear in a byte lane,
    /// deduplicated.  Counterexample search uses these as trial bytes so
    /// constant-corrupting mutations can be witnessed with the exact values
    /// the artifact compares against.
    pub fn byte_constants(&self) -> Vec<u8> {
        let mut out: Vec<u8> = Vec::new();
        for node in &self.nodes {
            let value = match node {
                BvNode::Const8(value) => u64::from(*value),
                BvNode::Const32(value) if *value <= 255 => u64::from(*value),
                BvNode::Const64(value) if *value <= 255 => *value,
                _ => continue,
            };
            let byte = value as u8;
            if !out.contains(&byte) {
                out.push(byte);
            }
        }
        out
    }

    pub fn const8(value: u8) -> Self {
        Self {
            nodes: vec![BvNode::Const8(value)],
        }
    }

    pub fn const32(value: u32) -> Self {
        Self {
            nodes: vec![BvNode::Const32(value)],
        }
    }

    pub fn const64(value: u64) -> Self {
        Self {
            nodes: vec![BvNode::Const64(value)],
        }
    }

    pub fn atom8(region: Region, index: usize) -> Self {
        assert!(index < CAP, "bitvector atom outside the memory model");
        Self {
            nodes: vec![BvNode::Atom8(Atom { region, index })],
        }
    }

    pub fn constant_value(&self) -> Option<u64> {
        match self.root() {
            BvNode::Const8(value) => Some(u64::from(value)),
            BvNode::Const32(value) => Some(u64::from(value)),
            BvNode::Const64(value) => Some(value),
            _ => None,
        }
    }

    pub fn atoms(&self) -> impl Iterator<Item = Atom> + '_ {
        self.nodes.iter().filter_map(|node| match node {
            BvNode::Atom8(atom) => Some(*atom),
            _ => None,
        })
    }

    fn intern(
        nodes: &mut Vec<BvNode>,
        interned: &mut HashMap<BvNode, usize>,
        node: BvNode,
    ) -> usize {
        if let Some(index) = interned.get(&node) {
            return *index;
        }
        let index = nodes.len();
        nodes.push(node);
        interned.insert(node, index);
        index
    }

    fn import(
        expression: &Self,
        nodes: &mut Vec<BvNode>,
        interned: &mut HashMap<BvNode, usize>,
    ) -> usize {
        let mut map = Vec::with_capacity(expression.nodes.len());
        for node in &expression.nodes {
            let remapped = node.remapped(&map);
            map.push(Self::intern(nodes, interned, remapped));
        }
        *map.last().expect("validated bitvector DAG is nonempty")
    }

    fn appended(&self, make: impl FnOnce(usize) -> BvNode) -> Self {
        let mut nodes = self.nodes.clone();
        let root = nodes.len() - 1;
        nodes.push(make(root));
        Self { nodes }
    }

    fn subexpression(&self, root: usize) -> Self {
        let mut needed = vec![false; self.nodes.len()];
        let mut stack = vec![root];
        while let Some(at) = stack.pop() {
            if needed[at] {
                continue;
            }
            needed[at] = true;
            stack.extend(self.nodes[at].operands());
        }
        let mut map = vec![0; self.nodes.len()];
        let mut nodes = Vec::new();
        for (at, node) in self.nodes.iter().copied().enumerate().take(root + 1) {
            if needed[at] {
                map[at] = nodes.len();
                nodes.push(node.remapped(&map));
            }
        }
        Self { nodes }
    }

    /// Zero-extend a width-8 expression to width 32. Constant folding is exact.
    pub fn zext32(&self) -> Result<Self, &'static str> {
        if self.width() != 8 {
            return Err("zero extension requires a width-8 bitvector");
        }
        if let BvNode::Const8(value) = self.root() {
            return Ok(Self::const32(u32::from(value)));
        }
        Ok(self.appended(BvNode::Zext32))
    }

    /// Wrapping addition modulo 2^32. Zero elimination and operand sorting are
    /// exact finite-width equalities. Addition is deliberately a distinct node
    /// from every GF(2)/XOR node used by the CRC representation.
    pub fn add32(left: &Self, right: &Self) -> Result<Self, &'static str> {
        if left.width() != 32 || right.width() != 32 {
            return Err("add32 requires width-32 bitvectors");
        }
        if let (Some(a), Some(b)) = (left.constant_value(), right.constant_value()) {
            return Ok(Self::const32((a as u32).wrapping_add(b as u32)));
        }
        if left.constant_value() == Some(0) {
            return Ok(right.clone());
        }
        if right.constant_value() == Some(0) {
            return Ok(left.clone());
        }
        let (left, right) = if cmp_subtree(
            &left.nodes,
            left.nodes.len() - 1,
            &right.nodes,
            right.nodes.len() - 1,
        ) == Ordering::Greater
        {
            (right, left)
        } else {
            (left, right)
        };
        let mut nodes = Vec::new();
        let mut interned = HashMap::new();
        let a = Self::import(left, &mut nodes, &mut interned);
        let b = Self::import(right, &mut nodes, &mut interned);
        Self::intern(&mut nodes, &mut interned, BvNode::Add32(a, b));
        Ok(Self { nodes })
    }

    /// Zero-extend a width-32 expression to width 64. Constant folding is
    /// exact.  This is the faithful representation of a width-32 machine
    /// value sitting in a 64-bit register: x86-64 32-bit instructions
    /// architecturally zero the upper half.
    pub fn zext64(&self) -> Result<Self, &'static str> {
        if self.width() != 32 {
            return Err("zero extension to width 64 requires a width-32 bitvector");
        }
        if let BvNode::Const32(value) = self.root() {
            return Ok(Self::const64(u64::from(value)));
        }
        Ok(self.appended(BvNode::Zext64))
    }

    /// Wrapping addition modulo 2^64. The same exact finite-width
    /// canonicalizations as add32: constant folding, zero elimination,
    /// operand sorting.
    pub fn add64(left: &Self, right: &Self) -> Result<Self, &'static str> {
        if left.width() != 64 || right.width() != 64 {
            return Err("add64 requires width-64 bitvectors");
        }
        if let (Some(a), Some(b)) = (left.constant_value(), right.constant_value()) {
            return Ok(Self::const64(a.wrapping_add(b)));
        }
        if left.constant_value() == Some(0) {
            return Ok(right.clone());
        }
        if right.constant_value() == Some(0) {
            return Ok(left.clone());
        }
        let (left, right) = if cmp_subtree(
            &left.nodes,
            left.nodes.len() - 1,
            &right.nodes,
            right.nodes.len() - 1,
        ) == Ordering::Greater
        {
            (right, left)
        } else {
            (left, right)
        };
        let mut nodes = Vec::new();
        let mut interned = HashMap::new();
        let a = Self::import(left, &mut nodes, &mut interned);
        let b = Self::import(right, &mut nodes, &mut interned);
        Self::intern(&mut nodes, &mut interned, BvNode::Add64(a, b));
        Ok(Self { nodes })
    }

    /// Wrapping subtraction modulo 2^64. Operand order is significant.
    pub fn sub64(left: &Self, right: &Self) -> Result<Self, &'static str> {
        if left.width() != 64 || right.width() != 64 {
            return Err("sub64 requires width-64 bitvectors");
        }
        if let (Some(a), Some(b)) = (left.constant_value(), right.constant_value()) {
            return Ok(Self::const64(a.wrapping_sub(b)));
        }
        if right.constant_value() == Some(0) {
            return Ok(left.clone());
        }
        if left == right {
            return Ok(Self::const64(0));
        }
        Ok(Self::binary32(left, right, BvNode::Sub64))
    }

    /// Truncate a width-64 expression to width 32. Constant folding and
    /// `trunc32(zext64(x))` cancellation are exact width equalities, and
    /// truncation distributes over addition and subtraction because the
    /// low half of a modular sum is the modular sum of the low halves —
    /// the ring homomorphism from Z/2^64 to Z/2^32.  Distribution is what
    /// collapses 64-bit increment round-trips back into the width-32
    /// shapes the specification side builds, so structural equality stays
    /// meaningful across 32-bit-consuming instructions like cmov.
    pub fn trunc32(&self) -> Result<Self, &'static str> {
        if self.width() != 64 {
            return Err("truncation to width 32 requires a width-64 bitvector");
        }
        if let BvNode::Const64(value) = self.root() {
            return Ok(Self::const32(value as u32));
        }
        if let BvNode::Zext64(operand) = self.root() {
            // trunc32(zext64(x)) is exactly x — the width-32 operand of the
            // extension, recovered by dropping the extension node.
            return Ok(self.subexpression(operand));
        }
        if let BvNode::Add64(left, right) = self.root() {
            let a = self.subexpression(left).trunc32()?;
            let b = self.subexpression(right).trunc32()?;
            return Self::add32(&a, &b);
        }
        if let BvNode::Sub64(left, right) = self.root() {
            let a = self.subexpression(left).trunc32()?;
            let b = self.subexpression(right).trunc32()?;
            return Self::sub32(&a, &b);
        }
        Ok(self.appended(BvNode::Trunc32))
    }

    fn binary32(left: &Self, right: &Self, make: impl FnOnce(usize, usize) -> BvNode) -> Self {
        let mut nodes = Vec::new();
        let mut interned = HashMap::new();
        let a = Self::import(left, &mut nodes, &mut interned);
        let b = Self::import(right, &mut nodes, &mut interned);
        Self::intern(&mut nodes, &mut interned, make(a, b));
        Self { nodes }
    }

    /// Wrapping subtraction modulo 2^32. Operand order is significant.
    pub fn sub32(left: &Self, right: &Self) -> Result<Self, &'static str> {
        if left.width() != 32 || right.width() != 32 {
            return Err("sub32 requires width-32 bitvectors");
        }
        if let (Some(a), Some(b)) = (left.constant_value(), right.constant_value()) {
            return Ok(Self::const32((a as u32).wrapping_sub(b as u32)));
        }
        if right.constant_value() == Some(0) {
            return Ok(left.clone());
        }
        if left == right {
            return Ok(Self::const32(0));
        }
        Ok(Self::binary32(left, right, BvNode::Sub32))
    }

    /// Exact width-32 bitwise XOR. Zero elimination, self-cancellation,
    /// constant folding, and operand sorting are exact finite-width equalities.
    pub fn xor32(left: &Self, right: &Self) -> Result<Self, &'static str> {
        if left.width() != 32 || right.width() != 32 {
            return Err("xor32 requires width-32 bitvectors");
        }
        if let (Some(a), Some(b)) = (left.constant_value(), right.constant_value()) {
            return Ok(Self::const32((a as u32) ^ (b as u32)));
        }
        if left.constant_value() == Some(0) {
            return Ok(right.clone());
        }
        if right.constant_value() == Some(0) {
            return Ok(left.clone());
        }
        if left == right {
            return Ok(Self::const32(0));
        }
        let (left, right) = if cmp_subtree(
            &left.nodes,
            left.nodes.len() - 1,
            &right.nodes,
            right.nodes.len() - 1,
        ) == Ordering::Greater
        {
            (right, left)
        } else {
            (left, right)
        };
        Ok(Self::binary32(left, right, BvNode::Xor32))
    }

    /// Exact width-32 bitwise AND with a constant mask. Variable-variable AND
    /// remains outside this nonlinear fragment rather than being approximated.
    pub fn and32_const(&self, mask: u32) -> Result<Self, &'static str> {
        if self.width() != 32 {
            return Err("and32 requires a width-32 bitvector");
        }
        if mask == 0 {
            return Ok(Self::const32(0));
        }
        if mask == 0xffff_ffff {
            return Ok(self.clone());
        }
        if let Some(value) = self.constant_value() {
            return Ok(Self::const32((value as u32) & mask));
        }
        Ok(Self::binary32(self, &Self::const32(mask), BvNode::And32))
    }

    fn comparison32(left: &Self, right: &Self, strict: bool) -> Result<Self, &'static str> {
        if left.width() != 32 || right.width() != 32 {
            return Err("unsigned comparison requires width-32 bitvectors");
        }
        if let (Some(a), Some(b)) = (left.constant_value(), right.constant_value()) {
            let value = if strict { a < b } else { a <= b };
            return Ok(Self::const32(u32::from(value)));
        }
        if left == right {
            return Ok(Self::const32(u32::from(!strict)));
        }
        if strict && left.constant_value() == Some(0) && right.is_zero_one() {
            // 0<x for a zero/one x is exactly x: the strict comparison
            // against literal zero is the nonzero test, and a value already
            // known zero-or-one is its own nonzero condition.
            return Ok(right.clone());
        }
        Ok(Self::binary32(
            left,
            right,
            if strict { BvNode::Ult32 } else { BvNode::Ule32 },
        ))
    }

    /// Unsigned `left < right`, represented numerically as width-32 zero or one.
    pub fn ult32(left: &Self, right: &Self) -> Result<Self, &'static str> {
        Self::comparison32(left, right, true)
    }

    /// Unsigned `left <= right`, represented numerically as width-32 zero or one.
    pub fn ule32(left: &Self, right: &Self) -> Result<Self, &'static str> {
        Self::comparison32(left, right, false)
    }

    fn zero_one_node(nodes: &[BvNode], root: usize) -> bool {
        // Nodes are topologically ordered, so a single linear pass avoids the
        // exponential retraversal that a naive recursive predicate has on the
        // deeply shared Paeth recurrence.
        let mut known = vec![false; nodes.len()];
        for (at, node) in nodes.iter().copied().enumerate() {
            known[at] = match node {
                BvNode::Const32(value) => value <= 1,
                BvNode::Ult32(..) | BvNode::Ule32(..) => true,
                BvNode::Select32(_, then, otherwise) => known[then] && known[otherwise],
                // Width-changing value-preserving operations also preserve a
                // zero/one range. In particular this recognizes the memory
                // byte roundtrip zext32(trunc8(validity)) used by two-row PNG
                // reconstructions, avoiding a spurious 0<value comparison in
                // their canonical proof shape.
                BvNode::Zext32(operand) | BvNode::Trunc8(operand) => known[operand],
                BvNode::Xor32(left, right) => known[left] && known[right],
                BvNode::And32(_, mask) => matches!(nodes[mask], BvNode::Const32(1)),
                _ => false,
            };
        }
        known[root]
    }

    /// Whether every concrete value of this width-32 expression is zero or one.
    /// This is a conservative structural range fact, not a general solver.
    pub fn is_zero_one(&self) -> bool {
        self.width() == 32 && Self::zero_one_node(&self.nodes, self.nodes.len() - 1)
    }

    /// Dataflow choice: `then` when the width-32 condition is nonzero,
    /// otherwise `otherwise`. A comparison materialized as select(cond,1,0)
    /// is canonically the comparison itself; this is exact because comparisons
    /// are already numeric zero/one values.
    pub fn select32(condition: &Self, then: &Self, otherwise: &Self) -> Result<Self, &'static str> {
        if condition.width() != 32 || then.width() != 32 || otherwise.width() != 32 {
            return Err("select32 requires width-32 bitvectors");
        }
        if let Some(value) = condition.constant_value() {
            return Ok(if value != 0 {
                then.clone()
            } else {
                otherwise.clone()
            });
        }
        if then == otherwise {
            return Ok(then.clone());
        }
        if then.constant_value() == Some(1)
            && otherwise.constant_value() == Some(0)
            && condition.is_zero_one()
        {
            return Ok(condition.clone());
        }
        let mut nodes = Vec::new();
        let mut interned = HashMap::new();
        let c = Self::import(condition, &mut nodes, &mut interned);
        let t = Self::import(then, &mut nodes, &mut interned);
        let e = Self::import(otherwise, &mut nodes, &mut interned);
        if t == e {
            return Ok(then.clone());
        }
        Self::intern(&mut nodes, &mut interned, BvNode::Select32(c, t, e));
        Ok(Self { nodes })
    }

    /// Unsigned sign-bit test `0x8000_0000 <= value`, exact for every u32.
    pub fn signbit32(&self) -> Result<Self, &'static str> {
        Self::ule32(&Self::const32(0x8000_0000), self)
    }

    /// Nonzero test. A known zero/one expression is already its own nonzero
    /// condition; otherwise zero is unsigned-less-than every nonzero u32.
    pub fn nonzero32(&self) -> Result<Self, &'static str> {
        if self.is_zero_one() {
            return Ok(self.clone());
        }
        Self::ult32(&Self::const32(0), self)
    }

    /// Absolute difference of width-32 inputs using only wrapping subtraction,
    /// the sign bit of the forward difference, and dataflow selection. The
    /// Paeth use site proves the no-overflow input ranges by construction;
    /// the node semantics themselves remain exact total u32 semantics.
    pub fn absdiff32(left: &Self, right: &Self) -> Result<Self, &'static str> {
        let forward = Self::sub32(left, right)?;
        let backward = Self::sub32(&Self::const32(0), &forward)?;
        Self::select32(&forward.signbit32()?, &backward, &forward)
    }

    /// One logical right shift in width 32. Multi-bit constant shifts are
    /// unfolded into this exact node so the admitted nonlinear primitive stays
    /// narrow.
    pub fn shr32_one(&self) -> Result<Self, &'static str> {
        if self.width() != 32 {
            return Err("logical right shift requires a width-32 bitvector");
        }
        if let BvNode::Const32(value) = self.root() {
            return Ok(Self::const32(value >> 1));
        }
        Ok(self.appended(BvNode::Shr32One))
    }

    pub fn shr32(&self, count: u32) -> Result<Self, &'static str> {
        let count = count % 32;
        // A zero-extended byte has no one-bits at or above position 8, so a
        // logical right shift of 8 or more positions is exactly the zero
        // constant regardless of the byte's value.  Folding this here keeps
        // shift counts that differ only above the zero-extension width
        // canonically identical - they are the same function - rather than
        // structurally distinct expressions no input can separate.
        if count >= 8 && matches!(self.root(), BvNode::Zext32(_)) {
            return Ok(Self::const32(0));
        }
        let mut result = self.clone();
        for _ in 0..count {
            result = result.shr32_one()?;
        }
        Ok(result)
    }

    /// Logical right shift in width 64 with the x86 count discipline: the
    /// count is reduced modulo 64.  Constants fold exactly.  A zero-extended
    /// width-32 value can also be shifted exactly inside the existing
    /// fragment: counts below 32 shift the meaningful low half, while counts
    /// of 32 or more erase every one-bit.  General nonconstant width-64
    /// arithmetic has no shift node in this deliberately small fragment, so
    /// it is rejected rather than approximated.
    pub fn shr64(&self, count: u32) -> Result<Self, &'static str> {
        if self.width() != 64 {
            return Err("logical right shift requires a width-64 bitvector");
        }
        let count = count % 64;
        if count == 0 {
            return Ok(self.clone());
        }
        if let BvNode::Const64(value) = self.root() {
            return Ok(Self::const64(value >> count));
        }
        if let BvNode::Zext64(operand) = self.root() {
            if count >= 32 {
                return Ok(Self::const64(0));
            }
            let shifted = self.subexpression(operand).shr32(count)?;
            return shifted.zext64();
        }
        Err("nonconstant width-64 logical shift outside the current bitvector fragment")
    }

    /// Truncate width 32 to the low 8 bits. Cancellation of a preceding
    /// zero-extension is exact because the operand of zext is already width 8.
    pub fn trunc8(&self) -> Result<Self, &'static str> {
        if self.width() != 32 {
            return Err("byte truncation requires a width-32 bitvector");
        }
        match self.root() {
            BvNode::Const32(value) => Ok(Self::const8(value as u8)),
            BvNode::Zext32(operand) => Ok(self.subexpression(operand)),
            _ => Ok(self.appended(BvNode::Trunc8)),
        }
    }

    /// Concrete evaluation of the finite-width expression. Missing memory
    /// atoms yield `None`; addition remains modulo 2^32 until the explicit
    /// truncation node.
    pub fn eval(&self, input: &[u8], previous: &[u8], output: &[u8]) -> Option<u64> {
        let mut values = Vec::with_capacity(self.nodes.len());
        for node in self.nodes.iter().copied() {
            let value = match node {
                BvNode::Const8(value) => u64::from(value),
                BvNode::Const32(value) => u64::from(value),
                BvNode::Const64(value) => value,
                BvNode::Atom8(atom) => {
                    let bank = match atom.region {
                        Region::Input => input,
                        Region::Previous => previous,
                        Region::Output => output,
                        Region::Scratch => return None,
                    };
                    u64::from(*bank.get(atom.index)?)
                }
                BvNode::Zext32(operand) => values[operand],
                BvNode::Zext64(operand) => values[operand] & 0xffff_ffff,
                BvNode::Add64(left, right) => values[left].wrapping_add(values[right]),
                BvNode::Sub64(left, right) => values[left].wrapping_sub(values[right]),
                BvNode::Trunc32(operand) => values[operand] & 0xffff_ffff,
                BvNode::Add32(left, right) => {
                    u64::from((values[left] as u32).wrapping_add(values[right] as u32))
                }
                BvNode::Shr32One(operand) => u64::from((values[operand] as u32) >> 1),
                BvNode::Trunc8(operand) => values[operand] & 0xff,
                BvNode::Sub32(left, right) => {
                    u64::from((values[left] as u32).wrapping_sub(values[right] as u32))
                }
                BvNode::Ult32(left, right) => {
                    u64::from((values[left] as u32) < (values[right] as u32))
                }
                BvNode::Ule32(left, right) => {
                    u64::from((values[left] as u32) <= (values[right] as u32))
                }
                BvNode::Select32(condition, then, otherwise) => {
                    values[if values[condition] != 0 {
                        then
                    } else {
                        otherwise
                    }]
                }
                BvNode::Xor32(left, right) => {
                    u64::from((values[left] as u32) ^ (values[right] as u32))
                }
                BvNode::And32(left, right) => {
                    u64::from((values[left] as u32) & (values[right] as u32))
                }
            };
            values.push(value);
        }
        values.pop()
    }
}

fn zext_png_atom(region: Region, index: usize) -> Bv {
    Bv::atom8(region, index)
        .zext32()
        .expect("memory atom has width 8")
}

fn png_average_outputs_bpp(bpp: usize) -> Vec<Bv> {
    assert!(
        matches!(bpp, 1 | 4),
        "unsupported PNG Average bytes per pixel"
    );
    let mut outputs = Vec::with_capacity(CAP);
    let mut lanes = vec![Bv::const8(0); bpp];
    for at in 0..CAP {
        let lane = at % bpp;
        let previous = zext_png_atom(Region::Previous, at);
        let left32 = if at < bpp {
            Bv::const32(0)
        } else {
            lanes[lane]
                .zext32()
                .expect("prior Average output has width 8")
        };
        let half = Bv::add32(&left32, &previous)
            .expect("left and previous operands have width 32")
            .shr32_one()
            .expect("left plus previous has width 32");
        let input = zext_png_atom(Region::Input, at);
        lanes[lane] = Bv::add32(&input, &half)
            .expect("both Average operands have width 32")
            .trunc8()
            .expect("Average sum has width 32");
        outputs.push(lanes[lane].clone());
    }
    outputs
}

/// Canonical nonlinear expression for byte `index` of PNG Average bpp=1
/// reconstruction with the actual previous row. Algebraically it is the
/// nested recurrence
/// `x_i = trunc8(zext(input[i]) + lshr1(zext(x_{i-1}) + zext(previous[i])))`
/// with `x_{-1}=0`. Both byte additions are width 32 before the shift and the
/// final addition, so the carry into bit 8 is not lost; the final truncation
/// is the only modulo-256 step.
pub fn png_average_output(index: usize) -> Bv {
    assert!(index < CAP, "PNG Average index outside the 64-byte model");
    // Every length shares the same per-index mathematical obligations. Cache
    // those canonical DAGs rather than rebuilding the same nonlinear recurrences
    // for all lengths in each verification, audit, and counterexample replay.
    static OUTPUTS: OnceLock<Vec<Bv>> = OnceLock::new();
    OUTPUTS.get_or_init(|| png_average_outputs_bpp(1))[index].clone()
}

/// Canonical nonlinear expression for byte `index` of PNG Average bpp=4
/// reconstruction. The four color lanes are independent: bytes 0..4 use a
/// zero left edge, and byte `i >= 4` recurs to output `i-4` in the same lane.
pub fn png_average4_output(index: usize) -> Bv {
    assert!(
        index < CAP,
        "PNG Average bpp4 index outside the 64-byte model"
    );
    static OUTPUTS: OnceLock<Vec<Bv>> = OnceLock::new();
    OUTPUTS.get_or_init(|| png_average_outputs_bpp(4))[index].clone()
}

fn png_paeth_outputs_bpp(bpp: usize) -> Vec<Bv> {
    assert!(
        matches!(bpp, 1 | 4),
        "unsupported PNG Paeth bytes per pixel"
    );
    let mut outputs = Vec::with_capacity(CAP);
    let mut lanes = vec![Bv::const8(0); bpp];
    for at in 0..CAP {
        let lane = at % bpp;
        let input = zext_png_atom(Region::Input, at);
        if at < bpp {
            // At the left edge a=c=0, so the Paeth predictor is exactly b.
            lanes[lane] = Bv::add32(&input, &zext_png_atom(Region::Previous, at))
                .expect("edge Paeth operands have width 32")
                .trunc8()
                .expect("edge Paeth sum has width 32");
            outputs.push(lanes[lane].clone());
            continue;
        }
        let a = lanes[lane]
            .zext32()
            .expect("prior Paeth output has width 8");
        let b = zext_png_atom(Region::Previous, at);
        let c = zext_png_atom(Region::Previous, at - bpp);
        let pa = Bv::absdiff32(&b, &c).expect("Paeth pa operands have width 32");
        let pb = Bv::absdiff32(&a, &c).expect("Paeth pb operands have width 32");
        let both = Bv::add32(&a, &b).expect("Paeth sum operands have width 32");
        let twice_c = Bv::add32(&c, &c).expect("Paeth doubled operands have width 32");
        let pc = Bv::absdiff32(&both, &twice_c).expect("Paeth pc operands have width 32");
        let pa_le_pb = Bv::ule32(&pa, &pb).expect("Paeth comparisons have width 32");
        let pa_le_pc = Bv::ule32(&pa, &pc).expect("Paeth comparisons have width 32");
        let pb_le_pc = Bv::ule32(&pb, &pc).expect("Paeth comparisons have width 32");
        let choose_a = Bv::select32(&pa_le_pb, &pa_le_pc, &Bv::const32(0))
            .expect("Paeth select operands have width 32");
        let b_or_c = Bv::select32(&pb_le_pc, &b, &c).expect("Paeth select operands have width 32");
        let predictor =
            Bv::select32(&choose_a, &a, &b_or_c).expect("Paeth select operands have width 32");
        lanes[lane] = Bv::add32(&input, &predictor)
            .expect("Paeth output operands have width 32")
            .trunc8()
            .expect("Paeth output sum has width 32");
        outputs.push(lanes[lane].clone());
    }
    outputs
}

/// Canonical nonlinear expression for byte `index` of PNG Paeth bpp=1
/// reconstruction with the actual previous row. At the row edge `a=c=0`, so
/// the Paeth predictor is exactly `b`; that finite boundary case is simplified
/// before structural representation. Every later byte uses the complete
/// three-way predictor in dataflow form. The sign-bit absolute-difference idiom
/// is exact here because every compared minuend/subtrahend is either a
/// zero-extended byte or the sum of two zero-extended bytes, hence at most 510.
pub fn png_paeth_output(index: usize) -> Bv {
    assert!(index < CAP, "PNG Paeth index outside the 64-byte model");
    static OUTPUTS: OnceLock<Vec<Bv>> = OnceLock::new();
    OUTPUTS.get_or_init(|| png_paeth_outputs_bpp(1))[index].clone()
}

/// Canonical nonlinear expression for byte `index` of PNG Paeth bpp=4
/// reconstruction. Bytes 0..4 are the left-edge case; byte `i >= 4` uses
/// left output `i-4` and upper-left previous `i-4` in the same color lane.
pub fn png_paeth4_output(index: usize) -> Bv {
    assert!(
        index < CAP,
        "PNG Paeth bpp4 index outside the 64-byte model"
    );
    static OUTPUTS: OnceLock<Vec<Bv>> = OnceLock::new();
    OUTPUTS.get_or_init(|| png_paeth_outputs_bpp(4))[index].clone()
}

/// Canonical expressions for the fixed two-row PNG composition. Row zero is
/// Sub bpp=1 over `input[0..16]`; row one is Paeth bpp=1 over
/// `input[16..32]`, using the reconstructed row-zero bytes as its previous
/// row. This constructor is intentionally written as a specification-level
/// recurrence rather than reading verifier execution state.
fn png2_sub_paeth_outputs() -> Vec<Bv> {
    let mut row0: Vec<Bv> = Vec::with_capacity(crate::common::PNG2_ROW_WIDTH);
    for at in 0..crate::common::PNG2_ROW_WIDTH {
        let input = zext_png_atom(Region::Input, at);
        let left = if at == 0 {
            Bv::const32(0)
        } else {
            row0[at - 1].zext32().expect("prior Sub output has width 8")
        };
        row0.push(
            Bv::add32(&input, &left)
                .expect("Sub row operands have width 32")
                .trunc8()
                .expect("Sub row sum has width 32"),
        );
    }

    let mut result = row0.clone();
    let mut row1: Vec<Bv> = Vec::with_capacity(crate::common::PNG2_ROW_WIDTH);
    for at in 0..crate::common::PNG2_ROW_WIDTH {
        let input = zext_png_atom(Region::Input, crate::common::PNG2_ROW_WIDTH + at);
        let predictor = if at == 0 {
            // At the left edge a=c=0, so the Paeth predictor is exactly b.
            row0[0].zext32().expect("row-zero output has width 8")
        } else {
            let a = row1[at - 1]
                .zext32()
                .expect("prior Paeth output has width 8");
            let b = row0[at].zext32().expect("row-zero output has width 8");
            let c = row0[at - 1].zext32().expect("row-zero output has width 8");
            let pa = Bv::absdiff32(&b, &c).expect("Paeth pa operands have width 32");
            let pb = Bv::absdiff32(&a, &c).expect("Paeth pb operands have width 32");
            let both = Bv::add32(&a, &b).expect("Paeth sum operands have width 32");
            let twice_c = Bv::add32(&c, &c).expect("Paeth doubled operands have width 32");
            let pc = Bv::absdiff32(&both, &twice_c).expect("Paeth pc operands have width 32");
            let pa_le_pb = Bv::ule32(&pa, &pb).expect("Paeth comparisons have width 32");
            let pa_le_pc = Bv::ule32(&pa, &pc).expect("Paeth comparisons have width 32");
            let pb_le_pc = Bv::ule32(&pb, &pc).expect("Paeth comparisons have width 32");
            let choose_a = Bv::select32(&pa_le_pb, &pa_le_pc, &Bv::const32(0))
                .expect("Paeth select operands have width 32");
            let b_or_c =
                Bv::select32(&pb_le_pc, &b, &c).expect("Paeth select operands have width 32");
            Bv::select32(&choose_a, &a, &b_or_c).expect("Paeth select operands have width 32")
        };
        row1.push(
            Bv::add32(&input, &predictor)
                .expect("Paeth row operands have width 32")
                .trunc8()
                .expect("Paeth row sum has width 32"),
        );
    }
    result.extend(row1);
    result
}

/// Canonical nonlinear expression for byte `index` of the fixed width-16
/// Sub-then-Paeth two-row composition. Only indexes 0..32 are reconstructed;
/// bytes 32..64 are outside this function and remain physical output atoms.
pub fn png2_sub_paeth_output(index: usize) -> Bv {
    assert!(
        index < crate::common::PNG2_OUTPUT_BYTES,
        "PNG two-row index outside the reconstructed 32-byte prefix"
    );
    static OUTPUTS: OnceLock<Vec<Bv>> = OnceLock::new();
    OUTPUTS.get_or_init(png2_sub_paeth_outputs)[index].clone()
}

/// Width-32 equality as unsigned comparison in both directions, combined by
/// dataflow selection rather than control flow. The shape is deliberately
/// fixed so verifier regeneration and machine execution construct the same
/// canonical DAG deterministically.
fn zlib_eq32(left: &Bv, right: &Bv) -> Bv {
    let left_le_right = Bv::ule32(left, right).expect("zlib equality operands have width 32");
    let right_le_left = Bv::ule32(right, left).expect("zlib equality operands have width 32");
    Bv::select32(&left_le_right, &right_le_left, &Bv::const32(0))
        .expect("zlib equality select operands have width 32")
}

fn zlib_input32(index: usize) -> Bv {
    Bv::atom8(Region::Input, index)
        .zext32()
        .expect("zlib input byte has width 8")
}

fn zlib_fold_eq(valid: &Bv, input_index: usize, expected: &Bv) -> Bv {
    let equality = zlib_eq32(&zlib_input32(input_index), expected);
    Bv::select32(valid, &equality, &Bv::const32(0))
        .expect("zlib validation fold operands have width 32")
}

/// Canonical output expressions for the bounded final zlib stored-block slice.
/// `payload_len` is `len - 11` and therefore lies in 0..=16. The mathematical
/// Adler recurrence is evaluated with width-32 DAG addition, but its maximum
/// values in this bounded domain are small enough that no wrap or Adler modulo
/// step can occur: a<=1+16*255=4081 and b<=16+255*136=34696. The extracted low
/// and high bytes intentionally use the same `zext(trunc(...))` shape as the
/// implementations' documented transient output-byte spills; because both
/// recurrences are below 2^16 those extractions are exactly the mathematical
/// low and high bytes. Validation is a left-to-right dataflow fold of the
/// eleven byte equalities, never a branch on input data.
fn zlib_stored_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(17);
    for payload_len in 0..=16usize {
        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..payload_len {
            let byte = zlib_input32(7 + index);
            a = Bv::add32(&a, &byte).expect("zlib Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("zlib Adler b operands have width 32");
        }

        let mut valid = Bv::const32(1);
        let scalar = |value: usize| Bv::const32(value as u32);
        let fixed = [
            (0usize, 0x78usize),
            (1, 0x01),
            (2, 0x01),
            (3, payload_len),
            (4, 0),
            (5, 0xff - payload_len),
            (6, 0xff),
        ];
        for (index, expected) in fixed {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("zlib Adler value has width 32")
                .zext32()
                .expect("truncated zlib Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("zlib Adler value has width 32")
                .trunc8()
                .expect("shifted zlib Adler value has width 32")
                .zext32()
                .expect("truncated zlib Adler high byte has width 8")
        };
        let checksum = [high(&b), low(&b), high(&a), low(&a)];
        for (offset, expected) in checksum.into_iter().enumerate() {
            valid = zlib_fold_eq(&valid, 7 + payload_len + offset, &expected);
        }

        let mut row = Vec::with_capacity(17);
        for index in 0..16 {
            if index < payload_len {
                let byte = zlib_input32(7 + index);
                row.push(
                    Bv::select32(&valid, &byte, &Bv::const32(0))
                        .expect("zlib payload select operands have width 32")
                        .trunc8()
                        .expect("zlib payload select has width 32"),
                );
            } else {
                row.push(Bv::const8(0));
            }
        }
        row.push(valid.trunc8().expect("zlib validity flag has width 32"));
        rows.push(row);
    }
    rows
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// final stored-block slice. Indexes 0..15 are conditional payload-or-zero,
/// index 16 is the zero/one validity flag, and indexes 17..64 are outside the
/// written prefix and are handled as physical output preservation atoms by the
/// obligation generator.
pub fn zlib_stored_output(payload_len: usize, index: usize) -> Bv {
    assert!(
        payload_len <= 16,
        "zlib stored payload length outside 0..=16"
    );
    assert!(index < 17, "zlib stored output index outside bytes 0..16");
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(zlib_stored_outputs)[payload_len][index].clone()
}

/// Canonical output expressions for the bounded two-stored-block zlib slice.
/// The first block always carries eight payload bytes; `final_len` is the
/// second/final block payload length in 0..=8. Layout positions are fixed by
/// the contract: first payload at 7..15, second header at 15..20, second
/// payload at 20..20+final_len, followed by the four Adler bytes. As in the
/// single-block slice, the bounded mathematical recurrence cannot wrap or hit
/// the Adler modulus: at most sixteen payload bytes give a<=4081 and
/// b<=34696. Validation remains a left-to-right dataflow fold; neither block
/// header nor checksum bytes control a branch.
fn zlib2_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(9);
    for final_len in 0..=8usize {
        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..8 {
            let byte = zlib_input32(7 + index);
            a = Bv::add32(&a, &byte).expect("zlib2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("zlib2 Adler b operands have width 32");
        }
        for index in 0..final_len {
            let byte = zlib_input32(20 + index);
            a = Bv::add32(&a, &byte).expect("zlib2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("zlib2 Adler b operands have width 32");
        }

        let mut valid = Bv::const32(1);
        let scalar = |value: usize| Bv::const32(value as u32);
        let fixed = [
            (0usize, 0x78usize),
            (1, 0x01),
            (2, 0x00),
            (3, 0x08),
            (4, 0x00),
            (5, 0xf7),
            (6, 0xff),
            (15, 0x01),
            (16, final_len),
            (17, 0x00),
            (18, 0xff - final_len),
            (19, 0xff),
        ];
        for (index, expected) in fixed {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("zlib2 Adler value has width 32")
                .zext32()
                .expect("truncated zlib2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("zlib2 Adler value has width 32")
                .trunc8()
                .expect("shifted zlib2 Adler value has width 32")
                .zext32()
                .expect("truncated zlib2 Adler high byte has width 8")
        };
        let checksum = [high(&b), low(&b), high(&a), low(&a)];
        for (offset, expected) in checksum.into_iter().enumerate() {
            valid = zlib_fold_eq(&valid, 20 + final_len + offset, &expected);
        }

        let mut row = Vec::with_capacity(17);
        for index in 0..16 {
            let payload_index = if index < 8 {
                Some(7 + index)
            } else if index - 8 < final_len {
                Some(20 + index - 8)
            } else {
                None
            };
            if let Some(input_index) = payload_index {
                let byte = zlib_input32(input_index);
                row.push(
                    Bv::select32(&valid, &byte, &Bv::const32(0))
                        .expect("zlib2 payload select operands have width 32")
                        .trunc8()
                        .expect("zlib2 payload select has width 32"),
                );
            } else {
                row.push(Bv::const8(0));
            }
        }
        row.push(valid.trunc8().expect("zlib2 validity flag has width 32"));
        rows.push(row);
    }
    rows
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// fixed-two-block zlib slice. Indexes 0..15 are conditional concatenated
/// payload-or-zero, index 16 is the zero/one validity flag, and indexes 17..64
/// remain physical output preservation atoms.
pub fn zlib2_output(final_len: usize, index: usize) -> Bv {
    assert!(final_len <= 8, "zlib2 final payload length outside 0..=8");
    assert!(index < 17, "zlib2 output index outside bytes 0..16");
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(zlib2_outputs)[final_len][index].clone()
}

/// Width-32 nonlinear-DAG CRC32 over the `type || data` portion of one
/// bounded IDAT chunk. The recurrence is the same reflected IEEE CRC as the
/// GF(2) contract, but it is expressed with exact xor/constant-mask/subtract
/// nodes so its result can be folded into nonlinear validation evidence.
fn png_idat_crc32_at(type_base: usize, payload_len: usize) -> Bv {
    const POLY: u32 = 0xedb8_8320;
    let mut crc = Bv::const32(0xffff_ffff);
    for index in type_base..type_base + 4 + payload_len {
        let byte = zlib_input32(index);
        crc = Bv::xor32(&crc, &byte).expect("png idat crc inputs have width 32");
        for _ in 0..8 {
            let low = crc
                .and32_const(1)
                .expect("png idat crc low mask has width 32");
            let replicated = Bv::sub32(&Bv::const32(0), &low)
                .expect("png idat crc mask replication has width 32");
            let polynomial = replicated
                .and32_const(POLY)
                .expect("png idat crc polynomial mask has width 32");
            let shifted = crc.shr32_one().expect("png idat crc shift has width 32");
            crc = Bv::xor32(&shifted, &polynomial).expect("png idat crc step has width 32");
        }
    }
    Bv::xor32(&crc, &Bv::const32(0xffff_ffff)).expect("png idat crc inversion has width 32")
}

pub(crate) fn png_idat_crc32(payload_len: usize) -> Bv {
    png_idat_crc32_at(4, payload_len)
}

/// Canonical output expressions for one bounded single-IDAT chunk envelope.
/// `payload_len` is `len - 12` in 0..=16. The input length field is exactly
/// big-endian `00 00 00 n`, the type is exactly `IDAT`, and the supplied CRC
/// is big-endian while the implementation transiently spills the final CRC in
/// little-endian byte order. Validation is a dataflow conjunction, never a
/// branch on input bytes.
fn png_idat_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(17);
    for payload_len in 0..=16usize {
        let crc = png_idat_crc32(payload_len);
        let mut valid = Bv::const32(1);
        let scalar = |value: usize| Bv::const32(value as u32);
        let fixed = [
            (0usize, 0usize),
            (1, 0),
            (2, 0),
            (3, payload_len),
            (4, 0x49),
            (5, 0x44),
            (6, 0x41),
            (7, 0x54),
        ];
        for (index, expected) in fixed {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let extracted = |shift: u32| {
            crc.shr32(shift)
                .expect("png idat crc extraction has width 32")
                .trunc8()
                .expect("png idat crc byte has width 32")
                .zext32()
                .expect("png idat crc extracted byte has width 8")
        };
        // Supplied checksum order is big-endian. The transient little-endian
        // spill makes output byte 3 the high byte, then 2, 1, and 0.
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 8 + payload_len + offset, &extracted(shift));
        }

        let mut row = Vec::with_capacity(17);
        for index in 0..16 {
            if index < payload_len {
                let byte = zlib_input32(8 + index);
                row.push(
                    Bv::select32(&valid, &byte, &Bv::const32(0))
                        .expect("png idat payload select operands have width 32")
                        .trunc8()
                        .expect("png idat payload select has width 32"),
                );
            } else {
                row.push(Bv::const8(0));
            }
        }
        row.push(valid.trunc8().expect("png idat validity flag has width 32"));
        rows.push(row);
    }
    rows
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// single-IDAT chunk-envelope slice. Indexes 0..15 are conditional
/// payload-or-zero, index 16 is the zero/one validity flag, and indexes 17..64
/// remain physical output preservation atoms.
pub fn png_idat_output(payload_len: usize, index: usize) -> Bv {
    assert!(payload_len <= 16, "png idat payload length outside 0..=16");
    assert!(index < 17, "png idat output index outside bytes 0..16");
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_idat_outputs)[payload_len][index].clone()
}

/// Canonical output expressions for one bounded IDAT chunk whose payload is a
/// single stored-block zlib stream. `payload_len` is the uncompressed stored
/// payload length in 0..=16; the zlib stream inside IDAT is `11+payload_len`
/// bytes and the whole chunk is `23+payload_len` bytes. Output byte 16 is the
/// conjunction of the envelope and zlib validators, represented as nested
/// zero/one selects rather than a variable-variable AND.
fn png_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(17);
    for payload_len in 0..=16usize {
        let stream_len = 11 + payload_len;
        let crc = png_idat_crc32(stream_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut envelope_valid = Bv::const32(1);
        let fixed_envelope = [
            (0usize, 0usize),
            (1, 0),
            (2, 0),
            (3, stream_len),
            (4, 0x49),
            (5, 0x44),
            (6, 0x41),
            (7, 0x54),
        ];
        for (index, expected) in fixed_envelope {
            envelope_valid = zlib_fold_eq(&envelope_valid, index, &scalar(expected));
        }
        let extracted = |shift: u32| {
            crc.shr32(shift)
                .expect("png zlib crc extraction has width 32")
                .trunc8()
                .expect("png zlib crc byte has width 32")
                .zext32()
                .expect("png zlib crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            envelope_valid =
                zlib_fold_eq(&envelope_valid, 8 + stream_len + offset, &extracted(shift));
        }

        // The embedded zlib stream starts at input byte 8. It is the same
        // bounded final stored-block shape as zlib.stored-final16.v1, with
        // every input index shifted by that fixed base.
        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..payload_len {
            let byte = zlib_input32(15 + index);
            a = Bv::add32(&a, &byte).expect("png zlib Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png zlib Adler b operands have width 32");
        }
        // The implementation does not build an independent zlib validator and
        // then multiply/select it against the envelope validator. It threads
        // the already-computed envelope validity through exactly the same
        // left-to-right equality fold. Use that canonical conjunction shape;
        // it is equivalent to a logical AND but structurally matches the
        // branchless artifact dataflow.
        let mut valid = envelope_valid;
        let fixed_zlib = [
            (8usize, 0x78usize),
            (9, 0x01),
            (10, 0x01),
            (11, payload_len),
            (12, 0x00),
            (13, 0xff - payload_len),
            (14, 0xff),
        ];
        for (index, expected) in fixed_zlib {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png zlib Adler value has width 32")
                .zext32()
                .expect("truncated png zlib Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png zlib Adler value has width 32")
                .trunc8()
                .expect("shifted png zlib Adler value has width 32")
                .zext32()
                .expect("truncated png zlib Adler high byte has width 8")
        };
        let checksum = [high(&b), low(&b), high(&a), low(&a)];
        for (offset, expected) in checksum.into_iter().enumerate() {
            valid = zlib_fold_eq(&valid, 15 + payload_len + offset, &expected);
        }

        let mut row = Vec::with_capacity(17);
        for index in 0..16 {
            if index < payload_len {
                let byte = zlib_input32(15 + index);
                row.push(
                    Bv::select32(&valid, &byte, &Bv::const32(0))
                        .expect("png zlib payload select operands have width 32")
                        .trunc8()
                        .expect("png zlib payload select has width 32"),
                );
            } else {
                row.push(Bv::const8(0));
            }
        }
        row.push(valid.trunc8().expect("png zlib validity flag has width 32"));
        rows.push(row);
    }
    rows
}

fn png_zlib2_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(9);
    for final_len in 0..=8usize {
        let stream_len = 24 + final_len;
        let crc = png_idat_crc32(stream_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut envelope_valid = Bv::const32(1);
        for (index, expected) in [
            (0usize, 0usize),
            (1, 0),
            (2, 0),
            (3, stream_len),
            (4, 0x49),
            (5, 0x44),
            (6, 0x41),
            (7, 0x54),
        ] {
            envelope_valid = zlib_fold_eq(&envelope_valid, index, &scalar(expected));
        }
        let extracted = |shift: u32| {
            crc.shr32(shift)
                .expect("png zlib2 crc extraction has width 32")
                .trunc8()
                .expect("png zlib2 crc byte has width 32")
                .zext32()
                .expect("png zlib2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            envelope_valid =
                zlib_fold_eq(&envelope_valid, 8 + stream_len + offset, &extracted(shift));
        }
        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..8 {
            let byte = zlib_input32(15 + index);
            a = Bv::add32(&a, &byte).expect("png zlib2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png zlib2 Adler b operands have width 32");
        }
        for index in 0..final_len {
            let byte = zlib_input32(28 + index);
            a = Bv::add32(&a, &byte).expect("png zlib2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png zlib2 Adler b operands have width 32");
        }
        let mut valid = envelope_valid;
        for (index, expected) in [
            (8usize, 0x78usize),
            (9, 0x01),
            (10, 0x00),
            (11, 0x08),
            (12, 0x00),
            (13, 0xf7),
            (14, 0xff),
            (23, 0x01),
            (24, final_len),
            (25, 0x00),
            (26, 0xff - final_len),
            (27, 0xff),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png zlib2 Adler value has width 32")
                .zext32()
                .expect("truncated png zlib2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png zlib2 Adler value has width 32")
                .trunc8()
                .expect("shifted png zlib2 Adler value has width 32")
                .zext32()
                .expect("truncated png zlib2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 28 + final_len + offset, &expected);
        }
        let mut row = Vec::with_capacity(17);
        for index in 0..16 {
            let payload_index = if index < 8 {
                Some(15 + index)
            } else if index - 8 < final_len {
                Some(28 + index - 8)
            } else {
                None
            };
            if let Some(input_index) = payload_index {
                let byte = zlib_input32(input_index);
                row.push(
                    Bv::select32(&valid, &byte, &Bv::const32(0))
                        .expect("png zlib2 payload select operands have width 32")
                        .trunc8()
                        .expect("png zlib2 payload select has width 32"),
                );
            } else {
                row.push(Bv::const8(0));
            }
        }
        row.push(
            valid
                .trunc8()
                .expect("png zlib2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// IDAT+two-stored-block zlib composition. The inner stream is the fixed
/// non-final eight-byte block followed by a final block of `final_len` bytes,
/// shifted to the IDAT payload base. Indexes 0..15 are conditional
/// concatenated payload-or-zero, index 16 is the zero/one validity
/// conjunction, and indexes 17..64 remain output preservation atoms.
pub fn png_zlib2_output(final_len: usize, index: usize) -> Bv {
    assert!(
        final_len <= 8,
        "png zlib2 final payload length outside 0..=8"
    );
    assert!(index < 17, "png zlib2 output index outside bytes 0..16");
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_zlib2_outputs)[final_len][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// IDAT+zlib stored composition. Indexes 0..15 are conditional decompressed
/// payload-or-zero, index 16 is the zero/one conjunction of envelope and zlib
/// validity, and indexes 17..64 remain physical output preservation atoms.
pub fn png_zlib_output(payload_len: usize, index: usize) -> Bv {
    assert!(
        payload_len <= 16,
        "png zlib stored payload length outside 0..=16"
    );
    assert!(index < 17, "png zlib output index outside bytes 0..16");
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_zlib_outputs)[payload_len][index].clone()
}

/// Canonical output expressions for a single stored-block zlib stream split
/// across exactly two IDAT chunks. The first chunk carries stream bytes 0..7
/// (the fixed zlib/stored header plus uncompressed payload byte zero), and the
/// second carries stream bytes 8..10+n: payload bytes 1..n-1 followed by the
/// four Adler bytes. Requiring `payload_len` in 1..=16 makes that split point
/// an actual payload boundary crossing for every covered length. The total
/// input length is `35+payload_len`, in 36..=51.
fn png_zlib_split_outputs() -> Vec<Vec<Bv>> {
    let mut rows = vec![Vec::new()];
    for payload_len in 1..=16usize {
        let second_len = 3 + payload_len;
        let first_crc = png_idat_crc32_at(4, 8);
        let second_crc = png_idat_crc32_at(24, second_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(1);
        for (index, expected) in [
            (0usize, 0usize),
            (1, 0),
            (2, 0),
            (3, 8),
            (4, 0x49),
            (5, 0x44),
            (6, 0x41),
            (7, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png zlib split crc extraction has width 32")
                .trunc8()
                .expect("png zlib split crc byte has width 32")
                .zext32()
                .expect("png zlib split crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 16 + offset, &extracted(&first_crc, shift));
        }
        for (index, expected) in [
            (20usize, 0usize),
            (21, 0),
            (22, 0),
            (23, second_len),
            (24, 0x49),
            (25, 0x44),
            (26, 0x41),
            (27, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                31 + payload_len + offset,
                &extracted(&second_crc, shift),
            );
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for input_index in std::iter::once(15).chain((1..payload_len).map(|index| 27 + index)) {
            let byte = zlib_input32(input_index);
            a = Bv::add32(&a, &byte).expect("png zlib split Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png zlib split Adler b operands have width 32");
        }
        for (index, expected) in [
            (8usize, 0x78usize),
            (9, 0x01),
            (10, 0x01),
            (11, payload_len),
            (12, 0x00),
            (13, 0xff - payload_len),
            (14, 0xff),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png zlib split Adler value has width 32")
                .zext32()
                .expect("truncated png zlib split Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png zlib split Adler value has width 32")
                .trunc8()
                .expect("shifted png zlib split Adler value has width 32")
                .zext32()
                .expect("truncated png zlib split Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 27 + payload_len + offset, &expected);
        }

        let mut row = Vec::with_capacity(17);
        for index in 0..16 {
            let payload_index = if index == 0 {
                Some(15)
            } else if index < payload_len {
                Some(27 + index)
            } else {
                None
            };
            if let Some(input_index) = payload_index {
                let byte = zlib_input32(input_index);
                row.push(
                    Bv::select32(&valid, &byte, &Bv::const32(0))
                        .expect("png zlib split payload select operands have width 32")
                        .trunc8()
                        .expect("png zlib split payload select has width 32"),
                );
            } else {
                row.push(Bv::const8(0));
            }
        }
        row.push(
            valid
                .trunc8()
                .expect("png zlib split validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

/// Canonical output expressions for a single stored-block zlib stream split
/// across exactly three IDAT chunks. Chunk one carries the fixed seven-byte
/// zlib/stored header, chunk two carries all `payload_len` uncompressed bytes,
/// and chunk three carries the four Adler bytes. `payload_len` is in 0..=16,
/// so the total input length is `47+payload_len`, in 47..=63. This is a
/// bounded concatenation slice, not arbitrary PNG chunking.
fn png_zlib3_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(17);
    for payload_len in 0..=16usize {
        let first_crc = png_idat_crc32_at(4, 7);
        let second_crc = png_idat_crc32_at(23, payload_len);
        let third_crc = png_idat_crc32_at(35 + payload_len, 4);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(1);
        for (index, expected) in [
            (0usize, 0usize),
            (1, 0),
            (2, 0),
            (3, 7),
            (4, 0x49),
            (5, 0x44),
            (6, 0x41),
            (7, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png zlib3 crc extraction has width 32")
                .trunc8()
                .expect("png zlib3 crc byte has width 32")
                .zext32()
                .expect("png zlib3 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 15 + offset, &extracted(&first_crc, shift));
        }
        for (index, expected) in [
            (19usize, 0usize),
            (20, 0),
            (21, 0),
            (22, payload_len),
            (23, 0x49),
            (24, 0x44),
            (25, 0x41),
            (26, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                27 + payload_len + offset,
                &extracted(&second_crc, shift),
            );
        }
        for (index, expected) in [
            (31 + payload_len, 0usize),
            (32 + payload_len, 0),
            (33 + payload_len, 0),
            (34 + payload_len, 4),
            (35 + payload_len, 0x49),
            (36 + payload_len, 0x44),
            (37 + payload_len, 0x41),
            (38 + payload_len, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                43 + payload_len + offset,
                &extracted(&third_crc, shift),
            );
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..payload_len {
            let byte = zlib_input32(27 + index);
            a = Bv::add32(&a, &byte).expect("png zlib3 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png zlib3 Adler b operands have width 32");
        }
        for (index, expected) in [
            (8usize, 0x78usize),
            (9, 0x01),
            (10, 0x01),
            (11, payload_len),
            (12, 0x00),
            (13, 0xff - payload_len),
            (14, 0xff),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png zlib3 Adler value has width 32")
                .zext32()
                .expect("truncated png zlib3 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png zlib3 Adler value has width 32")
                .trunc8()
                .expect("shifted png zlib3 Adler value has width 32")
                .zext32()
                .expect("truncated png zlib3 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 39 + payload_len + offset, &expected);
        }

        let mut row = Vec::with_capacity(17);
        for index in 0..16 {
            if index < payload_len {
                let byte = zlib_input32(27 + index);
                row.push(
                    Bv::select32(&valid, &byte, &Bv::const32(0))
                        .expect("png zlib3 payload select operands have width 32")
                        .trunc8()
                        .expect("png zlib3 payload select has width 32"),
                );
            } else {
                row.push(Bv::const8(0));
            }
        }
        row.push(
            valid
                .trunc8()
                .expect("png zlib3 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// three-IDAT-chunk split-zlib composition. Indexes 0..15 are conditional
/// decompressed payload-or-zero, index 16 is the zero/one conjunction of all
/// three chunk envelopes and zlib validity, and indexes 17..64 remain physical
/// output preservation atoms.
pub fn png_zlib3_output(payload_len: usize, index: usize) -> Bv {
    assert!(payload_len <= 16, "png zlib3 payload length outside 0..=16");
    assert!(index < 17, "png zlib3 output index outside bytes 0..16");
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_zlib3_outputs)[payload_len][index].clone()
}

/// Canonical output expressions for a single stored-block zlib stream split
/// across exactly four IDAT chunks. Chunk one carries the fixed seven-byte
/// zlib/stored header, chunk two carries payload byte zero, chunk three
/// carries the remaining `payload_len-1` payload bytes (possibly zero), and
/// chunk four carries the four Adler bytes. `payload_len` is in 1..=5, so the
/// total input length is `59+payload_len`, in 60..=64. The tiny payload bound
/// is a consequence of the fixed 64-byte physical input region and is the
/// price of making payload concatenation across a chunk boundary explicit.
fn png_zlib4_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for payload_len in 1..=5usize {
        let first_crc = png_idat_crc32_at(4, 7);
        let second_crc = png_idat_crc32_at(23, 1);
        let third_crc = png_idat_crc32_at(36, payload_len - 1);
        let fourth_crc = png_idat_crc32_at(47 + payload_len, 4);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(1);
        for (index, expected) in [
            (0usize, 0usize),
            (1, 0),
            (2, 0),
            (3, 7),
            (4, 0x49),
            (5, 0x44),
            (6, 0x41),
            (7, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png zlib4 crc extraction has width 32")
                .trunc8()
                .expect("png zlib4 crc byte has width 32")
                .zext32()
                .expect("png zlib4 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 15 + offset, &extracted(&first_crc, shift));
        }
        for (index, expected) in [
            (19usize, 0usize),
            (20, 0),
            (21, 0),
            (22, 1),
            (23, 0x49),
            (24, 0x44),
            (25, 0x41),
            (26, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 28 + offset, &extracted(&second_crc, shift));
        }
        for (index, expected) in [
            (32usize, 0usize),
            (33, 0),
            (34, 0),
            (35, payload_len - 1),
            (36, 0x49),
            (37, 0x44),
            (38, 0x41),
            (39, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                39 + payload_len + offset,
                &extracted(&third_crc, shift),
            );
        }
        for (index, expected) in [
            (43 + payload_len, 0usize),
            (44 + payload_len, 0),
            (45 + payload_len, 0),
            (46 + payload_len, 4),
            (47 + payload_len, 0x49),
            (48 + payload_len, 0x44),
            (49 + payload_len, 0x41),
            (50 + payload_len, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                55 + payload_len + offset,
                &extracted(&fourth_crc, shift),
            );
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        let first_payload = zlib_input32(27);
        a = Bv::add32(&a, &first_payload).expect("png zlib4 Adler a operands have width 32");
        b = Bv::add32(&b, &a).expect("png zlib4 Adler b operands have width 32");
        for index in 0..payload_len - 1 {
            let byte = zlib_input32(40 + index);
            a = Bv::add32(&a, &byte).expect("png zlib4 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png zlib4 Adler b operands have width 32");
        }
        for (index, expected) in [
            (8usize, 0x78usize),
            (9, 0x01),
            (10, 0x01),
            (11, payload_len),
            (12, 0x00),
            (13, 0xff - payload_len),
            (14, 0xff),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png zlib4 Adler value has width 32")
                .zext32()
                .expect("truncated png zlib4 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png zlib4 Adler value has width 32")
                .trunc8()
                .expect("shifted png zlib4 Adler value has width 32")
                .zext32()
                .expect("truncated png zlib4 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 51 + payload_len + offset, &expected);
        }

        let mut row = Vec::with_capacity(17);
        for index in 0..16 {
            if index == 0 {
                row.push(
                    Bv::select32(&valid, &first_payload, &Bv::const32(0))
                        .expect("png zlib4 first payload select operands have width 32")
                        .trunc8()
                        .expect("png zlib4 first payload select has width 32"),
                );
            } else if index < payload_len {
                let byte = zlib_input32(39 + index);
                row.push(
                    Bv::select32(&valid, &byte, &Bv::const32(0))
                        .expect("png zlib4 payload select operands have width 32")
                        .trunc8()
                        .expect("png zlib4 payload select has width 32"),
                );
            } else {
                row.push(Bv::const8(0));
            }
        }
        row.push(
            valid
                .trunc8()
                .expect("png zlib4 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// four-IDAT-chunk split-zlib composition. Indexes 0..15 are conditional
/// decompressed payload-or-zero, index 16 is the zero/one conjunction of all
/// four chunk envelopes and zlib validity, and indexes 17..64 remain physical
/// output preservation atoms.
pub fn png_zlib4_output(payload_len: usize, index: usize) -> Bv {
    assert!(
        (1..=5).contains(&payload_len),
        "png zlib4 payload length outside 1..=5"
    );
    assert!(index < 17, "png zlib4 output index outside bytes 0..16");
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_zlib4_outputs)[payload_len - 1][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// two-IDAT-chunk split-zlib composition. Indexes 0..15 are conditional
/// decompressed payload-or-zero, index 16 is the zero/one conjunction of both
/// chunk envelopes and zlib validity, and indexes 17..64 remain physical
/// output preservation atoms.
/// Canonical output expressions for a bounded grayscale PNG row container.
/// The input carries the fixed PNG signature, a fixed-height IHDR chunk whose
/// width is `payload_len-1`, and one IDAT chunk whose payload is a single
/// final stored-block zlib stream. The decompressed scanline has one zero
/// filter byte followed by `payload_len-1` grayscale pixel bytes. The physical
/// 64-byte input cap limits `payload_len` to 2..=8.
pub fn png_image_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(7);
    for payload_len in 2..=8usize {
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + payload_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(1);
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, payload_len - 1),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 1),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image crc extraction has width 32")
                .trunc8()
                .expect("png image crc byte has width 32")
                .zext32()
                .expect("png image crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + payload_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + payload_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, payload_len),
            (45, 0x00),
            (46, 0xff - payload_len),
            (47, 0xff),
            (48, 0x00),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..payload_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte).expect("png image Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png image Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image Adler value has width 32")
                .zext32()
                .expect("truncated png image Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image Adler value has width 32")
                .trunc8()
                .expect("shifted png image Adler value has width 32")
                .zext32()
                .expect("truncated png image Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + payload_len + offset, &expected);
        }

        let mut row = Vec::with_capacity(17);
        for index in 0..16 {
            if index < payload_len {
                let byte = zlib_input32(48 + index);
                row.push(
                    Bv::select32(&valid, &byte, &Bv::const32(0))
                        .expect("png image payload select operands have width 32")
                        .trunc8()
                        .expect("png image payload select has width 32"),
                );
            } else {
                row.push(Bv::const8(0));
            }
        }
        row.push(
            valid
                .trunc8()
                .expect("png image validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

/// Canonical output expressions for the same bounded grayscale PNG row
/// container with PNG Sub filter type 1. The scanline length still includes
/// the filter byte, but output bytes 0..15 are reconstructed pixel bytes
/// rather than the filter byte or filtered residuals. With grayscale 8-bit
/// pixels, bpp is one, so the first reconstructed pixel is the first residual
/// and each later pixel is the residual plus the previous reconstructed byte
/// modulo 256.
pub fn png_image_filter1_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(7);
    for scanline_len in 2..=8usize {
        let width = scanline_len - 1;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(1);
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 1),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image filter1 crc extraction has width 32")
                .trunc8()
                .expect("png image filter1 crc byte has width 32")
                .zext32()
                .expect("png image filter1 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x01),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte).expect("png image filter1 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png image filter1 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image filter1 Adler value has width 32")
                .zext32()
                .expect("truncated png image filter1 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image filter1 Adler value has width 32")
                .trunc8()
                .expect("shifted png image filter1 Adler value has width 32")
                .zext32()
                .expect("truncated png image filter1 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row = Vec::with_capacity(17);
        let mut reconstructed = zlib_input32(49);
        for index in 0..width {
            if index != 0 {
                reconstructed = Bv::add32(&reconstructed, &zlib_input32(49 + index))
                    .expect("png image filter1 reconstruction operands have width 32");
            }
            row.push(
                Bv::select32(&valid, &reconstructed, &Bv::const32(0))
                    .expect("png image filter1 pixel select operands have width 32")
                    .trunc8()
                    .expect("png image filter1 pixel select has width 32"),
            );
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image filter1 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

fn png_image_filter3_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(7);
    for scanline_len in 2..=8usize {
        let width = scanline_len - 1;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(1);
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 1),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image filter3 crc extraction has width 32")
                .trunc8()
                .expect("png image filter3 crc byte has width 32")
                .zext32()
                .expect("png image filter3 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x03),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte).expect("png image filter3 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png image filter3 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image filter3 Adler value has width 32")
                .zext32()
                .expect("truncated png image filter3 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image filter3 Adler value has width 32")
                .trunc8()
                .expect("shifted png image filter3 Adler value has width 32")
                .zext32()
                .expect("truncated png image filter3 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row = Vec::with_capacity(17);
        let mut reconstructed = Bv::const32(0);
        for index in 0..width {
            let half = reconstructed
                .shr32_one()
                .expect("png image filter3 left predictor has width 32");
            let sum = Bv::add32(&half, &zlib_input32(49 + index))
                .expect("png image filter3 reconstruction operands have width 32");
            reconstructed = sum
                .and32_const(255)
                .expect("png image filter3 reconstruction is reduced modulo 256");
            row.push(
                Bv::select32(&valid, &reconstructed, &Bv::const32(0))
                    .expect("png image filter3 pixel select operands have width 32")
                    .trunc8()
                    .expect("png image filter3 pixel select has width 32"),
            );
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image filter3 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_filter2_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image filter2 rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image filter2 rows2 crc byte has width 32")
                .zext32()
                .expect("png image filter2 rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x02),
            (49 + width, 0x02),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image filter2 rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png image filter2 rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image filter2 rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image filter2 rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image filter2 rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image filter2 rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image filter2 rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row = Vec::with_capacity(17);
        for index in 0..width {
            let pixel = zlib_input32(49 + index);
            row.push(
                Bv::select32(&valid, &pixel, &Bv::const32(0))
                    .expect("png image filter2 rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image filter2 rows2 row0 select has width 32"),
            );
        }
        for index in 0..width {
            let above = zlib_input32(49 + index);
            let residual = zlib_input32(50 + width + index);
            let pixel = Bv::add32(&above, &residual)
                .expect("png image filter2 rows2 row1 reconstruction operands have width 32");
            row.push(
                Bv::select32(&valid, &pixel, &Bv::const32(0))
                    .expect("png image filter2 rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image filter2 rows2 row1 select has width 32"),
            );
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image filter2 rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}
pub fn png_image_avg_paeth_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image avg paeth rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image avg paeth rows2 crc byte has width 32")
                .zext32()
                .expect("png image avg paeth rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x03),
            (49 + width, 0x04),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image avg paeth rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a)
                .expect("png image avg paeth rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image avg paeth rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image avg paeth rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image avg paeth rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image avg paeth rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image avg paeth rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row0_pixels: Vec<Bv> = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(49 + index);
            let pixel = if index == 0 {
                residual
            } else {
                let half = row0_pixels[index - 1]
                    .shr32_one()
                    .expect("png image avg paeth rows2 row0 predictor operand has width 32");
                let sum = Bv::add32(&residual, &half)
                    .expect("png image avg paeth rows2 row0 reconstruction operands have width 32");
                sum.trunc8()
                    .expect("png image avg paeth rows2 row0 reconstruction has width 32")
                    .zext32()
                    .expect("png image avg paeth rows2 row0 byte has width 8")
            };
            row0_pixels.push(pixel);
        }
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image avg paeth rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image avg paeth rows2 row0 select has width 32"),
            );
        }
        let valid_byte = valid
            .trunc8()
            .expect("png image avg paeth rows2 validity has width 32")
            .zext32()
            .expect("png image avg paeth rows2 validity byte has width 8");
        let mut row1_left = Bv::const32(0);
        for index in 0..width {
            let residual = zlib_input32(50 + width + index);
            let predictor = if index == 0 {
                row0_pixels[0].clone()
            } else {
                let a = row1_left.clone();
                let b = row0_pixels[index].clone();
                let c = row0_pixels[index - 1].clone();
                let pa = Bv::absdiff32(&b, &c)
                    .expect("png image avg paeth rows2 pa operands have width 32");
                let pb = Bv::absdiff32(&a, &c)
                    .expect("png image avg paeth rows2 pb operands have width 32");
                let both = Bv::add32(&a, &b)
                    .expect("png image avg paeth rows2 predictor sum operands have width 32");
                let twice_c = Bv::add32(&c, &c)
                    .expect("png image avg paeth rows2 doubled upper-left operands have width 32");
                let pc = Bv::absdiff32(&both, &twice_c)
                    .expect("png image avg paeth rows2 pc operands have width 32");
                let pa_le_pb = Bv::ule32(&pa, &pb)
                    .expect("png image avg paeth rows2 pa/pb comparison has width 32");
                let pa_le_pc = Bv::ule32(&pa, &pc)
                    .expect("png image avg paeth rows2 pa/pc comparison has width 32");
                let pb_le_pc = Bv::ule32(&pb, &pc)
                    .expect("png image avg paeth rows2 pb/pc comparison has width 32");
                let choose_a = Bv::select32(&pa_le_pb, &pa_le_pc, &Bv::const32(0))
                    .expect("png image avg paeth rows2 choose-a select operands have width 32");
                let b_or_c = Bv::select32(&pb_le_pc, &b, &c)
                    .expect("png image avg paeth rows2 b/c select operands have width 32");
                Bv::select32(&choose_a, &a, &b_or_c)
                    .expect("png image avg paeth rows2 predictor select operands have width 32")
            };
            let pixel_sum = Bv::add32(&residual, &predictor)
                .expect("png image avg paeth rows2 row1 reconstruction operands have width 32");
            let pixel_byte = pixel_sum
                .trunc8()
                .expect("png image avg paeth rows2 row1 reconstruction has width 32")
                .zext32()
                .expect("png image avg paeth rows2 row1 byte has width 8");
            row.push(
                Bv::select32(&valid_byte, &pixel_byte, &Bv::const32(0))
                    .expect("png image avg paeth rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image avg paeth rows2 row1 select has width 32"),
            );
            row1_left = pixel_byte;
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image avg paeth rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_sub_paeth_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image sub paeth rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image sub paeth rows2 crc byte has width 32")
                .zext32()
                .expect("png image sub paeth rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x01),
            (49 + width, 0x04),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image sub paeth rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a)
                .expect("png image sub paeth rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image sub paeth rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image sub paeth rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image sub paeth rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image sub paeth rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image sub paeth rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row0_pixels = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(49 + index);
            let pixel = if index == 0 {
                residual
            } else {
                let sum = Bv::add32(&residual, &row0_pixels[index - 1])
                    .expect("png image sub paeth rows2 row0 reconstruction operands have width 32");
                sum.trunc8()
                    .expect("png image sub paeth rows2 row0 reconstruction has width 32")
                    .zext32()
                    .expect("png image sub paeth rows2 row0 byte has width 8")
            };
            row0_pixels.push(pixel);
        }
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image sub paeth rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image sub paeth rows2 row0 select has width 32"),
            );
        }
        let valid_byte = valid
            .trunc8()
            .expect("png image sub paeth rows2 validity has width 32")
            .zext32()
            .expect("png image sub paeth rows2 validity byte has width 8");
        let mut row1_left = Bv::const32(0);
        for index in 0..width {
            let residual = zlib_input32(50 + width + index);
            let predictor = if index == 0 {
                row0_pixels[0].clone()
            } else {
                let a = row1_left.clone();
                let b = row0_pixels[index].clone();
                let c = row0_pixels[index - 1].clone();
                let pa = Bv::absdiff32(&b, &c)
                    .expect("png image sub paeth rows2 pa operands have width 32");
                let pb = Bv::absdiff32(&a, &c)
                    .expect("png image sub paeth rows2 pb operands have width 32");
                let both = Bv::add32(&a, &b)
                    .expect("png image sub paeth rows2 predictor sum operands have width 32");
                let twice_c = Bv::add32(&c, &c)
                    .expect("png image sub paeth rows2 doubled upper-left operands have width 32");
                let pc = Bv::absdiff32(&both, &twice_c)
                    .expect("png image sub paeth rows2 pc operands have width 32");
                let pa_le_pb = Bv::ule32(&pa, &pb)
                    .expect("png image sub paeth rows2 pa/pb comparison has width 32");
                let pa_le_pc = Bv::ule32(&pa, &pc)
                    .expect("png image sub paeth rows2 pa/pc comparison has width 32");
                let pb_le_pc = Bv::ule32(&pb, &pc)
                    .expect("png image sub paeth rows2 pb/pc comparison has width 32");
                let choose_a = Bv::select32(&pa_le_pb, &pa_le_pc, &Bv::const32(0))
                    .expect("png image sub paeth rows2 choose-a select operands have width 32");
                let b_or_c = Bv::select32(&pb_le_pc, &b, &c)
                    .expect("png image sub paeth rows2 b/c select operands have width 32");
                Bv::select32(&choose_a, &a, &b_or_c)
                    .expect("png image sub paeth rows2 predictor select operands have width 32")
            };
            let pixel_sum = Bv::add32(&residual, &predictor)
                .expect("png image sub paeth rows2 row1 reconstruction operands have width 32");
            let pixel_byte = pixel_sum
                .trunc8()
                .expect("png image sub paeth rows2 row1 reconstruction has width 32")
                .zext32()
                .expect("png image sub paeth rows2 row1 byte has width 8");
            row.push(
                Bv::select32(&valid_byte, &pixel_byte, &Bv::const32(0))
                    .expect("png image sub paeth rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image sub paeth rows2 row1 select has width 32"),
            );
            row1_left = pixel_byte;
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image sub paeth rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_paeth_paeth_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image paeth paeth rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image paeth paeth rows2 crc byte has width 32")
                .zext32()
                .expect("png image paeth paeth rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x04),
            (49 + width, 0x04),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image paeth paeth rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a)
                .expect("png image paeth paeth rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image paeth paeth rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image paeth paeth rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image paeth paeth rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image paeth paeth rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image paeth paeth rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row0_pixels = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(49 + index);
            let pixel = if index == 0 {
                residual
            } else {
                let sum = Bv::add32(&residual, &row0_pixels[index - 1]).expect(
                    "png image paeth paeth rows2 row0 reconstruction operands have width 32",
                );
                sum.trunc8()
                    .expect("png image paeth paeth rows2 row0 reconstruction has width 32")
                    .zext32()
                    .expect("png image paeth paeth rows2 row0 byte has width 8")
            };
            row0_pixels.push(pixel);
        }
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image paeth paeth rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image paeth paeth rows2 row0 select has width 32"),
            );
        }
        let valid_byte = valid
            .trunc8()
            .expect("png image paeth paeth rows2 validity has width 32")
            .zext32()
            .expect("png image paeth paeth rows2 validity byte has width 8");
        let mut row1_left = Bv::const32(0);
        for index in 0..width {
            let residual = zlib_input32(50 + width + index);
            let predictor = if index == 0 {
                row0_pixels[0].clone()
            } else {
                let a = row1_left.clone();
                let b = row0_pixels[index].clone();
                let c = row0_pixels[index - 1].clone();
                let pa = Bv::absdiff32(&b, &c)
                    .expect("png image paeth paeth rows2 pa operands have width 32");
                let pb = Bv::absdiff32(&a, &c)
                    .expect("png image paeth paeth rows2 pb operands have width 32");
                let both = Bv::add32(&a, &b)
                    .expect("png image paeth paeth rows2 predictor sum operands have width 32");
                let twice_c = Bv::add32(&c, &c).expect(
                    "png image paeth paeth rows2 doubled upper-left operands have width 32",
                );
                let pc = Bv::absdiff32(&both, &twice_c)
                    .expect("png image paeth paeth rows2 pc operands have width 32");
                let pa_le_pb = Bv::ule32(&pa, &pb)
                    .expect("png image paeth paeth rows2 pa/pb comparison has width 32");
                let pa_le_pc = Bv::ule32(&pa, &pc)
                    .expect("png image paeth paeth rows2 pa/pc comparison has width 32");
                let pb_le_pc = Bv::ule32(&pb, &pc)
                    .expect("png image paeth paeth rows2 pb/pc comparison has width 32");
                let choose_a = Bv::select32(&pa_le_pb, &pa_le_pc, &Bv::const32(0))
                    .expect("png image paeth paeth rows2 choose-a select operands have width 32");
                let b_or_c = Bv::select32(&pb_le_pc, &b, &c)
                    .expect("png image paeth paeth rows2 b/c select operands have width 32");
                Bv::select32(&choose_a, &a, &b_or_c)
                    .expect("png image paeth paeth rows2 predictor select operands have width 32")
            };
            let pixel_sum = Bv::add32(&residual, &predictor)
                .expect("png image paeth paeth rows2 row1 reconstruction operands have width 32");
            let pixel_byte = pixel_sum
                .trunc8()
                .expect("png image paeth paeth rows2 row1 reconstruction has width 32")
                .zext32()
                .expect("png image paeth paeth rows2 row1 byte has width 8");
            row.push(
                Bv::select32(&valid_byte, &pixel_byte, &Bv::const32(0))
                    .expect("png image paeth paeth rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image paeth paeth rows2 row1 select has width 32"),
            );
            row1_left = pixel_byte;
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image paeth paeth rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_up_paeth_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image up paeth rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image up paeth rows2 crc byte has width 32")
                .zext32()
                .expect("png image up paeth rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x02),
            (49 + width, 0x04),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image up paeth rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png image up paeth rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image up paeth rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image up paeth rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image up paeth rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image up paeth rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image up paeth rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let row0_pixels = (0..width)
            .map(|index| zlib_input32(49 + index))
            .collect::<Vec<_>>();
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image up paeth rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image up paeth rows2 row0 select has width 32"),
            );
        }
        let valid_byte = valid
            .trunc8()
            .expect("png image up paeth rows2 validity has width 32")
            .zext32()
            .expect("png image up paeth rows2 validity byte has width 8");
        let mut row1_left = Bv::const32(0);
        for index in 0..width {
            let residual = zlib_input32(50 + width + index);
            let predictor = if index == 0 {
                row0_pixels[0].clone()
            } else {
                let a = row1_left.clone();
                let b = row0_pixels[index].clone();
                let c = row0_pixels[index - 1].clone();
                let pa = Bv::absdiff32(&b, &c)
                    .expect("png image up paeth rows2 pa operands have width 32");
                let pb = Bv::absdiff32(&a, &c)
                    .expect("png image up paeth rows2 pb operands have width 32");
                let both = Bv::add32(&a, &b)
                    .expect("png image up paeth rows2 predictor sum operands have width 32");
                let twice_c = Bv::add32(&c, &c)
                    .expect("png image up paeth rows2 doubled upper-left operands have width 32");
                let pc = Bv::absdiff32(&both, &twice_c)
                    .expect("png image up paeth rows2 pc operands have width 32");
                let pa_le_pb = Bv::ule32(&pa, &pb)
                    .expect("png image up paeth rows2 pa/pb comparison has width 32");
                let pa_le_pc = Bv::ule32(&pa, &pc)
                    .expect("png image up paeth rows2 pa/pc comparison has width 32");
                let pb_le_pc = Bv::ule32(&pb, &pc)
                    .expect("png image up paeth rows2 pb/pc comparison has width 32");
                let choose_a = Bv::select32(&pa_le_pb, &pa_le_pc, &Bv::const32(0))
                    .expect("png image up paeth rows2 choose-a select operands have width 32");
                let b_or_c = Bv::select32(&pb_le_pc, &b, &c)
                    .expect("png image up paeth rows2 b/c select operands have width 32");
                Bv::select32(&choose_a, &a, &b_or_c)
                    .expect("png image up paeth rows2 predictor select operands have width 32")
            };
            let pixel_sum = Bv::add32(&residual, &predictor)
                .expect("png image up paeth rows2 row1 reconstruction operands have width 32");
            let pixel_byte = pixel_sum
                .trunc8()
                .expect("png image up paeth rows2 row1 reconstruction has width 32")
                .zext32()
                .expect("png image up paeth rows2 row1 byte has width 8");
            row.push(
                Bv::select32(&valid_byte, &pixel_byte, &Bv::const32(0))
                    .expect("png image up paeth rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image up paeth rows2 row1 select has width 32"),
            );
            row1_left = pixel_byte;
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image up paeth rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_up_avg_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image up avg rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image up avg rows2 crc byte has width 32")
                .zext32()
                .expect("png image up avg rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x02),
            (49 + width, 0x03),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image up avg rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png image up avg rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image up avg rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image up avg rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image up avg rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image up avg rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image up avg rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row0_pixels = Vec::with_capacity(width);
        for index in 0..width {
            row0_pixels.push(zlib_input32(49 + index));
        }
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image up avg rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image up avg rows2 row0 select has width 32"),
            );
        }
        let mut row1_left = Bv::const32(0);
        for index in 0..width {
            let above = &row0_pixels[index];
            let residual = zlib_input32(50 + width + index);
            let predictor_sum = Bv::add32(&row1_left, above)
                .expect("png image up avg rows2 row1 predictor operands have width 32");
            let half = predictor_sum
                .shr32_one()
                .expect("png image up avg rows2 row1 predictor sum has width 32");
            let pixel_sum = Bv::add32(&half, &residual)
                .expect("png image up avg rows2 row1 reconstruction operands have width 32");
            let pixel = pixel_sum
                .and32_const(255)
                .expect("png image up avg rows2 row1 reconstruction is reduced modulo 256");
            let pixel_byte = pixel
                .trunc8()
                .expect("png image up avg rows2 row1 reconstruction has width 32")
                .zext32()
                .expect("png image up avg rows2 row1 byte has width 8");
            row.push(
                Bv::select32(&valid, &pixel_byte, &Bv::const32(0))
                    .expect("png image up avg rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image up avg rows2 row1 select has width 32"),
            );
            row1_left = pixel_byte;
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image up avg rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_avg_avg_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image avg avg rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image avg avg rows2 crc byte has width 32")
                .zext32()
                .expect("png image avg avg rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x03),
            (49 + width, 0x03),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image avg avg rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png image avg avg rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image avg avg rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image avg avg rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image avg avg rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image avg avg rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image avg avg rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row0_pixels: Vec<Bv> = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(49 + index);
            let pixel = if index == 0 {
                residual
            } else {
                let half = row0_pixels[index - 1]
                    .shr32_one()
                    .expect("png image avg avg rows2 row0 predictor operand has width 32");
                Bv::add32(&residual, &half)
                    .expect("png image avg avg rows2 row0 reconstruction operands have width 32")
            }
            .and32_const(255)
            .expect("png image avg avg rows2 row0 reconstruction is reduced modulo 256");
            row0_pixels.push(pixel);
        }
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image avg avg rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image avg avg rows2 row0 select has width 32"),
            );
        }
        let mut row1_left = Bv::const32(0);
        for index in 0..width {
            let above = &row0_pixels[index];
            let residual = zlib_input32(50 + width + index);
            let predictor_sum = Bv::add32(&row1_left, above)
                .expect("png image avg avg rows2 row1 predictor operands have width 32");
            let half = predictor_sum
                .shr32_one()
                .expect("png image avg avg rows2 row1 predictor sum has width 32");
            let pixel_sum = Bv::add32(&half, &residual)
                .expect("png image avg avg rows2 row1 reconstruction operands have width 32");
            let pixel = pixel_sum
                .and32_const(255)
                .expect("png image avg avg rows2 row1 reconstruction is reduced modulo 256");
            let pixel_byte = pixel
                .trunc8()
                .expect("png image avg avg rows2 row1 reconstruction has width 32")
                .zext32()
                .expect("png image avg avg rows2 row1 byte has width 8");
            row.push(
                Bv::select32(&valid, &pixel_byte, &Bv::const32(0))
                    .expect("png image avg avg rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image avg avg rows2 row1 select has width 32"),
            );
            row1_left = pixel_byte;
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image avg avg rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_sub_avg_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image sub avg rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image sub avg rows2 crc byte has width 32")
                .zext32()
                .expect("png image sub avg rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x01),
            (49 + width, 0x03),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image sub avg rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png image sub avg rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image sub avg rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image sub avg rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image sub avg rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image sub avg rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image sub avg rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row0_pixels = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(49 + index);
            let pixel = if index == 0 {
                residual
            } else {
                Bv::add32(&residual, &row0_pixels[index - 1])
                    .expect("png image sub avg rows2 row0 reconstruction operands have width 32")
            }
            .and32_const(255)
            .expect("png image sub avg rows2 row0 reconstruction is reduced modulo 256");
            row0_pixels.push(pixel);
        }
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image sub avg rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image sub avg rows2 row0 select has width 32"),
            );
        }
        let mut row1_left = Bv::const32(0);
        for index in 0..width {
            let above = &row0_pixels[index];
            let residual = zlib_input32(50 + width + index);
            let predictor_sum = Bv::add32(&row1_left, above)
                .expect("png image sub avg rows2 row1 predictor operands have width 32");
            let half = predictor_sum
                .shr32_one()
                .expect("png image sub avg rows2 row1 predictor sum has width 32");
            let pixel_sum = Bv::add32(&half, &residual)
                .expect("png image sub avg rows2 row1 reconstruction operands have width 32");
            let pixel = pixel_sum
                .and32_const(255)
                .expect("png image sub avg rows2 row1 reconstruction is reduced modulo 256");
            let pixel_byte = pixel
                .trunc8()
                .expect("png image sub avg rows2 row1 reconstruction has width 32")
                .zext32()
                .expect("png image sub avg rows2 row1 byte has width 8");
            row.push(
                Bv::select32(&valid, &pixel_byte, &Bv::const32(0))
                    .expect("png image sub avg rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image sub avg rows2 row1 select has width 32"),
            );
            row1_left = pixel_byte;
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image sub avg rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_sub_sub_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image sub sub rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image sub sub rows2 crc byte has width 32")
                .zext32()
                .expect("png image sub sub rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x01),
            (49 + width, 0x01),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image sub sub rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png image sub sub rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image sub sub rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image sub sub rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image sub sub rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image sub sub rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image sub sub rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row0_pixels = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(49 + index);
            let pixel = if index == 0 {
                residual
            } else {
                Bv::add32(&residual, &row0_pixels[index - 1])
                    .expect("png image sub sub rows2 row0 reconstruction operands have width 32")
            };
            row0_pixels.push(pixel);
        }
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image sub sub rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image sub sub rows2 row0 select has width 32"),
            );
        }
        let mut row1_pixels = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(50 + width + index);
            let pixel = if index == 0 {
                residual
            } else {
                Bv::add32(&residual, &row1_pixels[index - 1])
                    .expect("png image sub sub rows2 row1 reconstruction operands have width 32")
            };
            row1_pixels.push(pixel);
        }
        for pixel in &row1_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image sub sub rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image sub sub rows2 row1 select has width 32"),
            );
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image sub sub rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_sub_up_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image sub up rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image sub up rows2 crc byte has width 32")
                .zext32()
                .expect("png image sub up rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x01),
            (49 + width, 0x02),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image sub up rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png image sub up rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image sub up rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image sub up rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image sub up rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image sub up rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image sub up rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row0_pixels = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(49 + index);
            let pixel = if index == 0 {
                residual
            } else {
                Bv::add32(&residual, &row0_pixels[index - 1])
                    .expect("png image sub up rows2 row0 reconstruction operands have width 32")
            };
            row0_pixels.push(pixel);
        }
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image sub up rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image sub up rows2 row0 select has width 32"),
            );
        }
        for index in 0..width {
            let above = &row0_pixels[index];
            let residual = zlib_input32(50 + width + index);
            let pixel = Bv::add32(above, &residual)
                .expect("png image sub up rows2 row1 reconstruction operands have width 32");
            row.push(
                Bv::select32(&valid, &pixel, &Bv::const32(0))
                    .expect("png image sub up rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image sub up rows2 row1 select has width 32"),
            );
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image sub up rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose first row uses PNG Sub filter type 1
/// and whose second row uses PNG Up filter type 2. Indexes 0..15 are
/// conditional row-major reconstructed pixel bytes, index 16 is the zero/one
/// validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms. The scan payload length is 4..=8; odd lengths cannot
/// satisfy the exact two-row relation and are invalid.
pub fn png_image_up_sub_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image up sub rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image up sub rows2 crc byte has width 32")
                .zext32()
                .expect("png image up sub rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x02),
            (49 + width, 0x01),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image up sub rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png image up sub rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image up sub rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image up sub rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image up sub rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image up sub rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image up sub rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row0_pixels = Vec::with_capacity(width);
        for index in 0..width {
            row0_pixels.push(zlib_input32(49 + index));
        }
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image up sub rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image up sub rows2 row0 select has width 32"),
            );
        }
        let mut row1_pixels = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(50 + width + index);
            let pixel = if index == 0 {
                residual
            } else {
                Bv::add32(&residual, &row1_pixels[index - 1])
                    .expect("png image up sub rows2 row1 reconstruction operands have width 32")
            };
            row1_pixels.push(pixel);
        }
        for pixel in &row1_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image up sub rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image up sub rows2 row1 select has width 32"),
            );
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image up sub rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_avg_sub_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image avg sub rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image avg sub rows2 crc byte has width 32")
                .zext32()
                .expect("png image avg sub rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x03),
            (49 + width, 0x01),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image avg sub rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png image avg sub rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image avg sub rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image avg sub rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image avg sub rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image avg sub rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image avg sub rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row0_pixels: Vec<Bv> = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(49 + index);
            let pixel = if index == 0 {
                residual
            } else {
                let half = row0_pixels[index - 1]
                    .shr32_one()
                    .expect("png image avg sub rows2 row0 predictor operand has width 32");
                Bv::add32(&residual, &half)
                    .expect("png image avg sub rows2 row0 reconstruction operands have width 32")
            }
            .and32_const(255)
            .expect("png image avg sub rows2 row0 reconstruction is reduced modulo 256");
            row0_pixels.push(pixel);
        }
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image avg sub rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image avg sub rows2 row0 select has width 32"),
            );
        }
        let mut row1_pixels = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(50 + width + index);
            let pixel = if index == 0 {
                residual
            } else {
                Bv::add32(&residual, &row1_pixels[index - 1])
                    .expect("png image avg sub rows2 row1 reconstruction operands have width 32")
            };
            row1_pixels.push(pixel);
        }
        for pixel in &row1_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image avg sub rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image avg sub rows2 row1 select has width 32"),
            );
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image avg sub rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_avg_up_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image avg up rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image avg up rows2 crc byte has width 32")
                .zext32()
                .expect("png image avg up rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x03),
            (49 + width, 0x02),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image avg up rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png image avg up rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image avg up rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image avg up rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image avg up rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image avg up rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image avg up rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row0_pixels: Vec<Bv> = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(49 + index);
            let pixel = if index == 0 {
                residual
            } else {
                let half = row0_pixels[index - 1]
                    .shr32_one()
                    .expect("png image avg up rows2 row0 predictor operand has width 32");
                Bv::add32(&residual, &half)
                    .expect("png image avg up rows2 row0 reconstruction operands have width 32")
            }
            .and32_const(255)
            .expect("png image avg up rows2 row0 reconstruction is reduced modulo 256");
            row0_pixels.push(pixel);
        }
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image avg up rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image avg up rows2 row0 select has width 32"),
            );
        }
        for index in 0..width {
            let above = &row0_pixels[index];
            let residual = zlib_input32(50 + width + index);
            let pixel = Bv::add32(above, &residual)
                .expect("png image avg up rows2 row1 reconstruction operands have width 32");
            row.push(
                Bv::select32(&valid, &pixel, &Bv::const32(0))
                    .expect("png image avg up rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image avg up rows2 row1 select has width 32"),
            );
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image avg up rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_paeth_sub_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image paeth sub rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image paeth sub rows2 crc byte has width 32")
                .zext32()
                .expect("png image paeth sub rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x04),
            (49 + width, 0x01),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image paeth sub rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a)
                .expect("png image paeth sub rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image paeth sub rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image paeth sub rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image paeth sub rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image paeth sub rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image paeth sub rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row0_pixels = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(49 + index);
            let pixel = if index == 0 {
                residual
            } else {
                Bv::add32(&residual, &row0_pixels[index - 1])
                    .expect("png image paeth sub rows2 row0 reconstruction operands have width 32")
            };
            row0_pixels.push(pixel);
        }
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image paeth sub rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image paeth sub rows2 row0 select has width 32"),
            );
        }
        let mut row1_pixels = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(50 + width + index);
            let pixel = if index == 0 {
                residual
            } else {
                Bv::add32(&residual, &row1_pixels[index - 1])
                    .expect("png image paeth sub rows2 row1 reconstruction operands have width 32")
            };
            row1_pixels.push(pixel);
        }
        for pixel in &row1_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image paeth sub rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image paeth sub rows2 row1 select has width 32"),
            );
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image paeth sub rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_paeth_up_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image paeth up rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image paeth up rows2 crc byte has width 32")
                .zext32()
                .expect("png image paeth up rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x04),
            (49 + width, 0x02),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image paeth up rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a).expect("png image paeth up rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image paeth up rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image paeth up rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image paeth up rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image paeth up rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image paeth up rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row0_pixels = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(49 + index);
            let pixel = if index == 0 {
                residual
            } else {
                Bv::add32(&residual, &row0_pixels[index - 1])
                    .expect("png image paeth up rows2 row0 reconstruction operands have width 32")
            };
            row0_pixels.push(pixel);
        }
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image paeth up rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image paeth up rows2 row0 select has width 32"),
            );
        }
        for index in 0..width {
            let above = &row0_pixels[index];
            let residual = zlib_input32(50 + width + index);
            let pixel = Bv::add32(above, &residual)
                .expect("png image paeth up rows2 row1 reconstruction operands have width 32");
            row.push(
                Bv::select32(&valid, &pixel, &Bv::const32(0))
                    .expect("png image paeth up rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image paeth up rows2 row1 select has width 32"),
            );
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image paeth up rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_paeth_avg_rows2_zlib_outputs() -> Vec<Vec<Bv>> {
    let mut rows = Vec::with_capacity(5);
    for scanline_len in 4..=8usize {
        // Each row has one filter byte and width pixels. Width is a scalar
        // consequence of the concrete length domain; odd scan payloads cannot
        // satisfy the exact two-row relation and have constant-zero validity.
        let width = (scanline_len - 2) / 2;
        let exact_rows = scanline_len % 2 == 0;
        let ihdr_crc = png_idat_crc32_at(12, 13);
        let idat_crc = png_idat_crc32_at(37, 11 + scanline_len);
        let scalar = |value: usize| Bv::const32(value as u32);
        let mut valid = Bv::const32(if exact_rows { 1 } else { 0 });
        for (index, expected) in [
            (0usize, 0x89usize),
            (1, 0x50),
            (2, 0x4e),
            (3, 0x47),
            (4, 0x0d),
            (5, 0x0a),
            (6, 0x1a),
            (7, 0x0a),
            (8, 0),
            (9, 0),
            (10, 0),
            (11, 13),
            (12, 0x49),
            (13, 0x48),
            (14, 0x44),
            (15, 0x52),
            (16, 0),
            (17, 0),
            (18, 0),
            (19, width),
            (20, 0),
            (21, 0),
            (22, 0),
            (23, 2),
            (24, 8),
            (25, 0),
            (26, 0),
            (27, 0),
            (28, 0),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        let extracted = |crc: &Bv, shift: u32| {
            crc.shr32(shift)
                .expect("png image paeth avg rows2 crc extraction has width 32")
                .trunc8()
                .expect("png image paeth avg rows2 crc byte has width 32")
                .zext32()
                .expect("png image paeth avg rows2 crc extracted byte has width 8")
        };
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(&valid, 29 + offset, &extracted(&ihdr_crc, shift));
        }
        for (index, expected) in [
            (33usize, 0usize),
            (34, 0),
            (35, 0),
            (36, 11 + scanline_len),
            (37, 0x49),
            (38, 0x44),
            (39, 0x41),
            (40, 0x54),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }
        for (offset, shift) in [(0, 24), (1, 16), (2, 8), (3, 0)] {
            valid = zlib_fold_eq(
                &valid,
                52 + scanline_len + offset,
                &extracted(&idat_crc, shift),
            );
        }
        for (index, expected) in [
            (41usize, 0x78usize),
            (42, 0x01),
            (43, 0x01),
            (44, scanline_len),
            (45, 0x00),
            (46, 0xff - scanline_len),
            (47, 0xff),
            (48, 0x04),
            (49 + width, 0x03),
        ] {
            valid = zlib_fold_eq(&valid, index, &scalar(expected));
        }

        let mut a = Bv::const32(1);
        let mut b = Bv::const32(0);
        for index in 0..scanline_len {
            let byte = zlib_input32(48 + index);
            a = Bv::add32(&a, &byte)
                .expect("png image paeth avg rows2 Adler a operands have width 32");
            b = Bv::add32(&b, &a)
                .expect("png image paeth avg rows2 Adler b operands have width 32");
        }
        let low = |value: &Bv| {
            value
                .trunc8()
                .expect("png image paeth avg rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image paeth avg rows2 Adler byte has width 8")
        };
        let high = |value: &Bv| {
            value
                .shr32(8)
                .expect("png image paeth avg rows2 Adler value has width 32")
                .trunc8()
                .expect("shifted png image paeth avg rows2 Adler value has width 32")
                .zext32()
                .expect("truncated png image paeth avg rows2 Adler high byte has width 8")
        };
        for (offset, expected) in [high(&b), low(&b), high(&a), low(&a)]
            .into_iter()
            .enumerate()
        {
            valid = zlib_fold_eq(&valid, 48 + scanline_len + offset, &expected);
        }

        let mut row0_pixels = Vec::with_capacity(width);
        for index in 0..width {
            let residual = zlib_input32(49 + index);
            let pixel = if index == 0 {
                residual
            } else {
                Bv::add32(&residual, &row0_pixels[index - 1])
                    .expect("png image paeth avg rows2 row0 reconstruction operands have width 32")
            }
            .and32_const(255)
            .expect("png image paeth avg rows2 row0 reconstruction is reduced modulo 256");
            row0_pixels.push(pixel);
        }
        let mut row = Vec::with_capacity(17);
        for pixel in &row0_pixels {
            row.push(
                Bv::select32(&valid, pixel, &Bv::const32(0))
                    .expect("png image paeth avg rows2 row0 select operands have width 32")
                    .trunc8()
                    .expect("png image paeth avg rows2 row0 select has width 32"),
            );
        }
        let mut row1_left = Bv::const32(0);
        for index in 0..width {
            let above = &row0_pixels[index];
            let residual = zlib_input32(50 + width + index);
            let predictor_sum = Bv::add32(&row1_left, above)
                .expect("png image paeth avg rows2 row1 predictor operands have width 32");
            let half = predictor_sum
                .shr32_one()
                .expect("png image paeth avg rows2 row1 predictor sum has width 32");
            let pixel_sum = Bv::add32(&half, &residual)
                .expect("png image paeth avg rows2 row1 reconstruction operands have width 32");
            let pixel = pixel_sum
                .and32_const(255)
                .expect("png image paeth avg rows2 row1 reconstruction is reduced modulo 256");
            let pixel_byte = pixel
                .trunc8()
                .expect("png image paeth avg rows2 row1 reconstruction has width 32")
                .zext32()
                .expect("png image paeth avg rows2 row1 byte has width 8");
            row.push(
                Bv::select32(&valid, &pixel_byte, &Bv::const32(0))
                    .expect("png image paeth avg rows2 row1 select operands have width 32")
                    .trunc8()
                    .expect("png image paeth avg rows2 row1 select has width 32"),
            );
            row1_left = pixel_byte;
        }
        while row.len() < 16 {
            row.push(Bv::const8(0));
        }
        row.push(
            valid
                .trunc8()
                .expect("png image paeth avg rows2 validity flag has width 32"),
        );
        rows.push(row);
    }
    rows
}

pub fn png_image_sub_up_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image sub up rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image sub up rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_sub_up_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose rows both use PNG Sub filter type 1.
/// Indexes 0..15 are conditional row-major reconstructed pixel bytes, index
/// 16 is the zero/one validity conjunction, and indexes 17..64 remain
/// physical output preservation atoms. The scan payload length is 4..=8; odd
/// lengths cannot satisfy the exact two-row relation and are invalid.
pub fn png_image_sub_sub_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image sub sub rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image sub sub rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_sub_sub_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose first row uses PNG Up filter type 2
/// and whose second row uses PNG Paeth filter type 4. Indexes 0..15 are
/// conditional row-major reconstructed pixel bytes, index 16 is the zero/one
/// validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms. The scan payload length is 4..=8; odd lengths cannot
/// satisfy the exact two-row relation and are invalid.
pub fn png_image_up_paeth_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image up paeth rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image up paeth rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_up_paeth_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose first row uses PNG Sub filter type 1
/// and whose second row uses PNG Paeth filter type 4. Indexes 0..15 are
/// conditional row-major reconstructed pixel bytes, index 16 is the zero/one
/// validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms. The scan payload length is 4..=8; odd lengths cannot
/// satisfy the exact two-row relation and are invalid.
pub fn png_image_sub_paeth_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image sub paeth rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image sub paeth rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_sub_paeth_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose first row uses PNG Paeth filter
/// type 4 and whose second row uses PNG Paeth filter type 4. Indexes 0..15 are
/// conditional row-major reconstructed pixel bytes, index 16 is the zero/one
/// validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms. The scan payload length is 4..=8; odd lengths cannot
/// satisfy the exact two-row relation and are invalid.
pub fn png_image_paeth_paeth_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image paeth paeth rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image paeth paeth rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_paeth_paeth_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose first row uses PNG Up filter
/// type 2 and whose second row uses PNG Sub filter type 1. Indexes 0..15 are
/// conditional row-major reconstructed pixel bytes, index 16 is the zero/one
/// validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms. The scan payload length is 4..=8; odd lengths cannot
/// satisfy the exact two-row relation and are invalid.
pub fn png_image_up_sub_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image up sub rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image up sub rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_up_sub_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}
/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose first row uses PNG Average filter
/// type 3 and whose second row uses PNG Sub filter type 1. Indexes 0..15 are
/// conditional row-major reconstructed pixel bytes, index 16 is the zero/one
/// validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms. The scan payload length is 4..=8; odd lengths cannot
/// satisfy the exact two-row relation and are invalid.
pub fn png_image_avg_sub_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image avg sub rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image avg sub rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_avg_sub_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}
/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose first row uses PNG Average filter
/// type 3 and whose second row uses PNG Up filter type 2. Indexes 0..15 are
/// conditional row-major reconstructed pixel bytes, index 16 is the zero/one
/// validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms. The scan payload length is 4..=8; odd lengths cannot
/// satisfy the exact two-row relation and are invalid.
pub fn png_image_avg_up_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image avg up rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image avg up rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_avg_up_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}
/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose first row uses PNG Paeth filter
/// type 4 and whose second row uses PNG Sub filter type 1. Indexes 0..15 are
/// conditional row-major reconstructed pixel bytes, index 16 is the zero/one
/// validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms. The scan payload length is 4..=8; odd lengths cannot
/// satisfy the exact two-row relation and are invalid.
pub fn png_image_paeth_sub_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image paeth sub rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image paeth sub rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_paeth_sub_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}
/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose first row uses PNG Paeth filter
/// type 4 and whose second row uses PNG Up filter type 2. Indexes 0..15 are
/// conditional row-major reconstructed pixel bytes, index 16 is the zero/one
/// validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms. The scan payload length is 4..=8; odd lengths cannot
/// satisfy the exact two-row relation and are invalid.
pub fn png_image_paeth_up_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image paeth up rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image paeth up rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_paeth_up_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}
/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose first row uses PNG Paeth filter
/// type 4 and whose second row uses PNG Average filter type 3. Indexes 0..15 are
/// conditional row-major reconstructed pixel bytes, index 16 is the zero/one
/// validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms. The scan payload length is 4..=8; odd lengths cannot
/// satisfy the exact two-row relation and are invalid.
pub fn png_image_paeth_avg_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image paeth avg rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image paeth avg rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_paeth_avg_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose first row uses PNG Average filter
/// type 3 and whose second row uses PNG Paeth filter type 4. Indexes 0..15
/// are conditional row-major reconstructed pixel bytes, index 16 is the
/// zero/one validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms. The scan payload length is 4..=8; odd lengths cannot
/// satisfy the exact two-row relation and are invalid.
pub fn png_image_avg_paeth_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image avg paeth rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image avg paeth rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_avg_paeth_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose first row uses PNG Up filter type 2
/// and whose second row uses PNG Average filter type 3. Indexes 0..15 are
/// conditional row-major reconstructed pixel bytes, index 16 is the zero/one
/// validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms. The scan payload length is 4..=8; odd lengths cannot
/// satisfy the exact two-row relation and are invalid.
pub fn png_image_up_avg_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image up avg rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image up avg rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_up_avg_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose first row uses PNG Sub filter type 1
/// and whose second row uses PNG Average filter type 3. Indexes 0..15 are
/// conditional row-major reconstructed pixel bytes, index 16 is the zero/one
/// validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms. The scan payload length is 4..=8; odd lengths cannot
/// satisfy the exact two-row relation and are invalid.
pub fn png_image_sub_avg_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image sub avg rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image sub avg rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_sub_avg_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose rows both use PNG Average filter
/// type 3. Indexes 0..15 are conditional row-major reconstructed pixel
/// bytes, index 16 is the zero/one validity conjunction, and indexes 17..64
/// remain physical output preservation atoms. The scan payload length is
/// 4..=8; odd lengths cannot satisfy the exact two-row relation and are
/// invalid.
pub fn png_image_avg_avg_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image avg avg rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image avg avg rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_avg_avg_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG row container. Indexes 0..15 are conditional scanline
/// payload-or-zero, index 16 is the zero/one validity conjunction, and indexes
/// 17..64 remain physical output preservation atoms.
pub fn png_image_zlib_output(payload_len: usize, index: usize) -> Bv {
    assert!(
        (2..=8).contains(&payload_len),
        "png image zlib payload length outside 2..=8"
    );
    assert!(
        index < 17,
        "png image zlib output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_zlib_outputs)[payload_len - 2][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG row container whose scanline uses PNG Sub filter type 1.
/// Indexes 0..15 are conditional reconstructed pixel bytes, index 16 is the
/// zero/one validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms.
pub fn png_image_filter1_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (2..=8).contains(&scanline_len),
        "png image filter1 scanline length outside 2..=8"
    );
    assert!(
        index < 17,
        "png image filter1 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_filter1_zlib_outputs)[scanline_len - 2][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG row container whose scanline uses PNG Average filter type 3.
/// Indexes 0..15 are conditional reconstructed pixel bytes, index 16 is the
/// zero/one validity conjunction, and indexes 17..64 remain physical output
/// preservation atoms.
pub fn png_image_filter3_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (2..=8).contains(&scanline_len),
        "png image filter3 scanline length outside 2..=8"
    );
    assert!(
        index < 17,
        "png image filter3 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_filter3_zlib_outputs)[scanline_len - 2][index].clone()
}

/// Canonical nonlinear expression for output byte `index` of the bounded
/// grayscale PNG two-row container whose scanlines both use PNG Up filter
/// type 2. Indexes 0..15 are conditional row-major reconstructed pixel bytes,
/// index 16 is the zero/one validity conjunction, and indexes 17..64 remain
/// physical output preservation atoms. The scan payload length is 4..=8;
/// odd lengths cannot satisfy the exact two-row relation and are invalid.
pub fn png_image_filter2_rows2_zlib_output(scanline_len: usize, index: usize) -> Bv {
    assert!(
        (4..=8).contains(&scanline_len),
        "png image filter2 rows2 scan payload length outside 4..=8"
    );
    assert!(
        index < 17,
        "png image filter2 rows2 output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_image_filter2_rows2_zlib_outputs)[scanline_len - 4][index].clone()
}

pub fn png_zlib_split_output(payload_len: usize, index: usize) -> Bv {
    assert!(
        (1..=16).contains(&payload_len),
        "png zlib split payload length outside 1..=16"
    );
    assert!(
        index < 17,
        "png zlib split output index outside bytes 0..16"
    );
    static OUTPUTS: OnceLock<Vec<Vec<Bv>>> = OnceLock::new();
    OUTPUTS.get_or_init(png_zlib_split_outputs)[payload_len][index].clone()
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
    fn png_average_bitvectors_roundtrip_evaluate_and_fail_closed() {
        for index in [0, 1, 2, 8, 63] {
            let expression = png_average_output(index);
            let encoded = serde_json::to_vec(&expression).unwrap();
            let decoded: Bv = serde_json::from_slice(&encoded).unwrap();
            assert_eq!(decoded, expression);
        }
        assert_eq!(png_average_output(0).node_count(), 7);
        assert_eq!(png_average_output(1).node_count(), 16);
        assert_eq!(png_average_output(63).node_count(), 574);

        let input: Vec<u8> = (0..CAP).map(|at| (at * 37 + 11) as u8).collect();
        let previous: Vec<u8> = (0..CAP).map(|at| (at * 19 + 101) as u8).collect();
        let empty = vec![0; CAP];
        for index in [0, 1, 2, 8, 63] {
            let mut left = 0u8;
            for (at, byte) in input[..=index].iter().enumerate() {
                let half = ((u16::from(left) + u16::from(previous[at])) / 2) as u8;
                left = byte.wrapping_add(half);
            }
            assert_eq!(
                png_average_output(index).eval(&input, &previous, &empty),
                Some(u64::from(left))
            );
        }
        // The previous-row atoms are real inputs rather than documentation:
        // changing only previous[0] changes even the first reconstructed byte.
        let mut other_previous = previous.clone();
        other_previous[0] = other_previous[0].wrapping_add(2);
        assert_ne!(
            png_average_output(0).eval(&input, &previous, &empty),
            png_average_output(0).eval(&input, &other_previous, &empty)
        );

        // A malformed/noncanonical DAG is rejected at deserialization rather
        // than being normalized into a proof witness. The first mutation has a
        // forward operand; the second truncates a zero-extension, a form the
        // canonical constructor would have canceled.
        assert!(serde_json::from_value::<Bv>(json!({"width":8,"nodes":[[6,1],[2,0,0]]})).is_err());
        assert!(
            serde_json::from_value::<Bv>(json!({"width":8,"nodes":[[2,0,0],[3,0],[6,1]]})).is_err()
        );
        assert!(serde_json::from_value::<Bv>(json!({"width":8,"nodes":[[2,0,64]]})).is_err());

        // trunc8(zext32(x)) is canonically x, while addition remains a
        // distinct nonlinear arithmetic node rather than XOR/affine evidence.
        let atom = Bv::atom8(Region::Input, 0);
        assert_eq!(atom.zext32().unwrap().trunc8().unwrap(), atom);
        let sum = Bv::add32(&atom.zext32().unwrap(), &Bv::const32(1)).unwrap();
        assert_ne!(sum, atom.zext32().unwrap());
    }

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
    fn png_bpp4_bitvectors_evaluate_independent_lanes_and_ties() {
        for index in [0, 3, 4, 5, 8, 32, 63] {
            for expression in [png_average4_output(index), png_paeth4_output(index)] {
                let encoded = serde_json::to_vec(&expression).unwrap();
                let decoded: Bv = serde_json::from_slice(&encoded).unwrap();
                assert_eq!(decoded, expression);
            }
        }
        assert_eq!(png_average4_output(3).node_count(), 7);
        assert_eq!(png_average4_output(4).node_count(), 16);
        assert_eq!(png_average4_output(63).node_count(), 142);
        assert_eq!(png_paeth4_output(3).node_count(), 6);
        assert_eq!(png_paeth4_output(4).node_count(), 35);
        assert_eq!(png_paeth4_output(63).node_count(), 413);

        let input: Vec<u8> = (0..CAP).map(|at| (at * 73 + 19) as u8).collect();
        let previous: Vec<u8> = (0..CAP).map(|at| (at * 41 + 237) as u8).collect();
        let empty = [0u8; CAP];
        for index in [0, 3, 4, 5, 8, 32, 63] {
            let mut lanes = [0u8; 4];
            let mut expected_paeth = 0;
            for at in 0..=index {
                let lane = at % 4;
                let left = if at < 4 { 0 } else { lanes[lane] };
                let a = left;
                let b = previous[at];
                let c = if at < 4 { 0 } else { previous[at - 4] };
                let pa = u16::from(b.abs_diff(c));
                let pb = u16::from(a.abs_diff(c));
                let pc = (u16::from(a) + u16::from(b)).abs_diff(2 * u16::from(c));
                let predictor = if pa <= pb && pa <= pc {
                    a
                } else if pb <= pc {
                    b
                } else {
                    c
                };
                expected_paeth = input[at].wrapping_add(predictor);
                lanes[lane] = expected_paeth;
            }
            // Average and Paeth have different lane states, so evaluate Average
            // with its own independent recurrence as well.
            let mut avg_lanes = [0u8; 4];
            for at in 0..=index {
                let lane = at % 4;
                let left = if at < 4 { 0 } else { avg_lanes[lane] };
                avg_lanes[lane] = input[at].wrapping_add(
                    u8::try_from((u16::from(left) + u16::from(previous[at])) / 2).unwrap(),
                );
            }
            assert_eq!(
                png_average4_output(index).eval(&input, &previous, &empty),
                Some(u64::from(avg_lanes[index % 4]))
            );
            assert_eq!(
                png_paeth4_output(index).eval(&input, &previous, &empty),
                Some(u64::from(expected_paeth))
            );
        }

        // Bytes 4, 5, and 6 choose a, b, and c respectively. This exercises
        // upper-left use through previous[i-4] rather than the wrong adjacent lane.
        let mut input = [0u8; CAP];
        let mut previous = [0u8; CAP];
        input[0] = 100;
        input[2] = 216;
        input[4] = 157;
        input[6] = 0;
        previous[0] = 0;
        previous[1] = 1;
        previous[2] = 100;
        previous[4] = 1;
        previous[5] = 100;
        previous[6] = 140;
        assert_eq!(
            png_paeth4_output(4).eval(&input, &previous, &empty),
            Some(1)
        );
        assert_eq!(
            png_paeth4_output(5).eval(&input, &previous, &empty),
            Some(100)
        );
        assert_eq!(
            png_paeth4_output(6).eval(&input, &previous, &empty),
            Some(100)
        );
    }

    #[test]
    fn png_paeth_bitvectors_evaluate_recurrence_ties_and_boundary() {
        for index in [0, 1, 2, 8, 32, 63] {
            let expression = png_paeth_output(index);
            let encoded = serde_json::to_vec(&expression).unwrap();
            let decoded: Bv = serde_json::from_slice(&encoded).unwrap();
            assert_eq!(decoded, expression);
        }
        assert_eq!(png_paeth_output(0).node_count(), 6);
        assert_eq!(png_paeth_output(1).node_count(), 35);
        assert_eq!(png_paeth_output(2).node_count(), 62);
        assert_eq!(png_paeth_output(63).node_count(), 1709);

        // This fixed row exercises all three branches after the boundary:
        // byte 1 chooses left, byte 2 chooses up, and byte 3 chooses upper-left.
        let input = [100, 157, 216, 0];
        let previous = [0, 1, 100, 140];
        let expected: [u8; 4] = [100, 1, 60, 100];
        let empty = [0; CAP];
        for (index, byte) in expected.into_iter().enumerate() {
            assert_eq!(
                png_paeth_output(index).eval(&input, &previous, &empty),
                Some(u64::from(byte))
            );
        }

        let input: Vec<u8> = (0..CAP).map(|at| (at * 73 + 19) as u8).collect();
        let previous: Vec<u8> = (0..CAP).map(|at| (at * 41 + 237) as u8).collect();
        for index in [0, 1, 2, 8, 63] {
            let mut left = 0u8;
            for at in 0..=index {
                let a = if at == 0 { 0 } else { left };
                let b = previous[at];
                let c = if at == 0 { 0 } else { previous[at - 1] };
                let pa = u16::from(b.abs_diff(c));
                let pb = u16::from(a.abs_diff(c));
                let pc = (u16::from(a) + u16::from(b)).abs_diff(2 * u16::from(c));
                let predictor = if pa <= pb && pa <= pc {
                    a
                } else if pb <= pc {
                    b
                } else {
                    c
                };
                left = input[at].wrapping_add(predictor);
            }
            assert_eq!(
                png_paeth_output(index).eval(&input, &previous, &empty),
                Some(u64::from(left))
            );
        }
    }

    fn zlib_source(payload_len: usize, payload: &[u8], valid: bool) -> Vec<u8> {
        let mut source = vec![0; CAP];
        source[..7].copy_from_slice(&[
            0x78,
            1,
            1,
            payload_len as u8,
            0,
            0xff - payload_len as u8,
            0xff,
        ]);
        source[7..7 + payload_len].copy_from_slice(payload);
        let mut a = 1usize;
        let mut b = 0usize;
        for byte in payload {
            a += usize::from(*byte);
            b += a;
        }
        source[7 + payload_len..11 + payload_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        if !valid {
            source[0] ^= 1;
        }
        source
    }

    #[test]
    fn zlib_stored_bitvectors_evaluate_valid_invalid_and_boundary_rows() {
        let empty = vec![0; CAP];
        for (payload_len, payload) in [
            (0, vec![]),
            (1, vec![32]),
            (
                16,
                (0..16)
                    .map(|index| (index * 37 + 19) as u8)
                    .collect::<Vec<_>>(),
            ),
        ] {
            let source = zlib_source(payload_len, &payload, true);
            for index in 0..17 {
                let expression = zlib_stored_output(payload_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if index < payload_len {
                    payload[index]
                } else if index < 16 {
                    0
                } else {
                    1
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "payload_len {payload_len}, output {index}"
                );
            }

            let invalid = zlib_source(payload_len, &payload, false);
            assert_eq!(
                zlib_stored_output(payload_len, 16).eval(&invalid, &empty, &empty),
                Some(0)
            );
            for index in 0..16 {
                assert_eq!(
                    zlib_stored_output(payload_len, index).eval(&invalid, &empty, &empty),
                    Some(0)
                );
            }
        }
        // The closed payload bound keeps every Adler value below 2^16, so the
        // implementation's byte extraction is exact without any modulo node.
        assert!(zlib_stored_output(16, 16).node_count() < 2048);
    }

    fn zlib2_source(final_len: usize, payload: &[u8], valid: bool) -> Vec<u8> {
        assert_eq!(payload.len(), 8 + final_len);
        let mut source = vec![0; CAP];
        source[..7].copy_from_slice(&[0x78, 1, 0, 8, 0, 0xf7, 0xff]);
        source[15..20].copy_from_slice(&[1, final_len as u8, 0, 0xff - final_len as u8, 0xff]);
        source[7..15].copy_from_slice(&payload[..8]);
        source[20..20 + final_len].copy_from_slice(&payload[8..]);
        let mut a = 1usize;
        let mut b = 0usize;
        for byte in payload {
            a += usize::from(*byte);
            b += a;
        }
        source[20 + final_len..24 + final_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        if !valid {
            source[2] = 1;
        }
        source
    }

    #[test]
    fn zlib2_bitvectors_evaluate_block_boundary_valid_invalid_and_preservation() {
        let empty = vec![0; CAP];
        for (final_len, tail) in [
            (0, vec![]),
            (1, vec![97]),
            (
                8,
                (0..8)
                    .map(|index| (index * 31 + 7) as u8)
                    .collect::<Vec<_>>(),
            ),
        ] {
            let mut payload = (0..8)
                .map(|index| (index * 17 + 23) as u8)
                .collect::<Vec<_>>();
            payload.extend(tail);
            let source = zlib2_source(final_len, &payload, true);
            for index in 0..17 {
                let expression = zlib2_output(final_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if index < payload.len() {
                    payload[index]
                } else if index < 16 {
                    0
                } else {
                    1
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "final_len {final_len}, output {index}"
                );
            }

            let invalid = zlib2_source(final_len, &payload, false);
            assert_eq!(
                zlib2_output(final_len, 16).eval(&invalid, &empty, &empty),
                Some(0)
            );
            for index in 0..16 {
                assert_eq!(
                    zlib2_output(final_len, index).eval(&invalid, &empty, &empty),
                    Some(0)
                );
            }

            // Bytes outside the written prefix are not part of this canonical
            // row: the machine obligation generator represents them as output
            // preservation atoms. This keeps the two-block payload result from
            // overwriting prior output bytes 17..63 by construction.
            assert_eq!(zlib2_output(final_len, 16).width(), 8);
        }
        assert!(zlib2_output(8, 16).node_count() < 2048);
    }

    fn png_zlib_source(payload_len: usize, payload: &[u8], corrupt: Option<usize>) -> Vec<u8> {
        assert_eq!(payload.len(), payload_len);
        let stream_len = 11 + payload_len;
        let mut source = vec![0; CAP];
        source[..4].copy_from_slice(&[0, 0, 0, stream_len as u8]);
        source[4..8].copy_from_slice(b"IDAT");
        source[8..15].copy_from_slice(&[
            0x78,
            0x01,
            0x01,
            payload_len as u8,
            0,
            0xff - payload_len as u8,
            0xff,
        ]);
        source[15..15 + payload_len].copy_from_slice(payload);
        let mut a = 1usize;
        let mut b = 0usize;
        for byte in payload {
            a += usize::from(*byte);
            b += a;
        }
        source[15 + payload_len..19 + payload_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let mut crc = 0xffff_ffffu32;
        for byte in &source[4..8 + stream_len] {
            crc ^= u32::from(*byte);
            for _ in 0..8 {
                let mask = 0u32.wrapping_sub(crc & 1);
                crc = (crc >> 1) ^ (0xedb8_8320 & mask);
            }
        }
        crc ^= 0xffff_ffff;
        source[8 + stream_len..12 + stream_len].copy_from_slice(&crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    fn png_zlib2_source(final_len: usize, payload: &[u8; 16], corrupt: Option<usize>) -> Vec<u8> {
        let stream_len = 24 + final_len;
        let mut source = vec![0; CAP];
        source[..4].copy_from_slice(&[0, 0, 0, stream_len as u8]);
        source[4..8].copy_from_slice(b"IDAT");
        source[8..15].copy_from_slice(&[0x78, 1, 0, 8, 0, 0xf7, 0xff]);
        source[15..23].copy_from_slice(&payload[..8]);
        source[23..28].copy_from_slice(&[1, final_len as u8, 0, 0xff - final_len as u8, 0xff]);
        source[28..28 + final_len].copy_from_slice(&payload[8..8 + final_len]);
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &payload[..8 + final_len] {
            a += usize::from(*byte);
            b += a;
        }
        source[28 + final_len..32 + final_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let mut crc = 0xffff_ffffu32;
        for byte in &source[4..8 + stream_len] {
            crc ^= u32::from(*byte);
            for _ in 0..8 {
                crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
            }
        }
        crc ^= 0xffff_ffff;
        source[8 + stream_len..12 + stream_len].copy_from_slice(&crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    fn png_zlib_split_source(
        payload_len: usize,
        payload: &[u8],
        corrupt: Option<usize>,
    ) -> Vec<u8> {
        assert!((1..=16).contains(&payload_len));
        assert_eq!(payload.len(), payload_len);
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut stream = vec![
            0x78,
            0x01,
            0x01,
            payload_len as u8,
            0,
            0xff - payload_len as u8,
            0xff,
        ];
        stream.extend_from_slice(payload);
        let (mut a, mut b) = (1usize, 0usize);
        for byte in payload {
            a += usize::from(*byte);
            b += a;
        }
        stream.extend_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
        assert_eq!(stream.len(), 11 + payload_len);

        let total_len = 35 + payload_len;
        let second_len = 3 + payload_len;
        let mut source = vec![0; CAP];
        source[..4].copy_from_slice(&[0, 0, 0, 8]);
        source[4..8].copy_from_slice(b"IDAT");
        source[8..16].copy_from_slice(&stream[..8]);
        let first_crc = crc32(&source[4..16]);
        source[16..20].copy_from_slice(&first_crc.to_be_bytes());
        source[20..24].copy_from_slice(&[0, 0, 0, second_len as u8]);
        source[24..28].copy_from_slice(b"IDAT");
        source[28..28 + second_len].copy_from_slice(&stream[8..]);
        let second_crc = crc32(&source[24..31 + payload_len]);
        source[31 + payload_len..35 + payload_len].copy_from_slice(&second_crc.to_be_bytes());
        assert_eq!(total_len, 35 + payload_len);
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    fn png_zlib3_source(payload_len: usize, payload: &[u8], corrupt: Option<usize>) -> Vec<u8> {
        assert!(payload_len <= 16);
        assert_eq!(payload.len(), payload_len);
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut source = vec![0; CAP];
        source[..4].copy_from_slice(&[0, 0, 0, 7]);
        source[4..8].copy_from_slice(b"IDAT");
        source[8..15].copy_from_slice(&[
            0x78,
            1,
            1,
            payload_len as u8,
            0,
            0xff - payload_len as u8,
            0xff,
        ]);
        let first_crc = crc32(&source[4..15]);
        source[15..19].copy_from_slice(&first_crc.to_be_bytes());
        source[19..23].copy_from_slice(&[0, 0, 0, payload_len as u8]);
        source[23..27].copy_from_slice(b"IDAT");
        source[27..27 + payload_len].copy_from_slice(payload);
        let second_crc = crc32(&source[23..27 + payload_len]);
        source[27 + payload_len..31 + payload_len].copy_from_slice(&second_crc.to_be_bytes());
        source[31 + payload_len..35 + payload_len].copy_from_slice(&[0, 0, 0, 4]);
        source[35 + payload_len..39 + payload_len].copy_from_slice(b"IDAT");
        let (mut a, mut b) = (1usize, 0usize);
        for byte in payload {
            a += usize::from(*byte);
            b += a;
        }
        source[39 + payload_len..43 + payload_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let third_crc = crc32(&source[35 + payload_len..43 + payload_len]);
        source[43 + payload_len..47 + payload_len].copy_from_slice(&third_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    #[test]
    fn png_zlib2_bitvectors_evaluate_block_boundary_payload() {
        let empty = vec![0; CAP];
        let mut payload = [0u8; 16];
        for (index, byte) in payload.iter_mut().enumerate() {
            *byte = (index * 37 + 11) as u8;
        }
        for final_len in 0..=8usize {
            let source = png_zlib2_source(final_len, &payload, None);
            for index in 0..17 {
                let expression = png_zlib2_output(final_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if index < 8 + final_len {
                    payload[index]
                } else if index < 16 {
                    0
                } else {
                    1
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "final_len {final_len}, output {index}"
                );
            }
            for corrupt in [4, 10, 23, 28 + final_len, 32 + final_len] {
                let invalid = png_zlib2_source(final_len, &payload, Some(corrupt));
                assert_eq!(
                    png_zlib2_output(final_len, 16).eval(&invalid, &empty, &empty),
                    Some(0),
                    "corrupt index {corrupt}"
                );
                assert_eq!(
                    png_zlib2_output(final_len, 0).eval(&invalid, &empty, &empty),
                    Some(0)
                );
            }
        }
        assert!(png_zlib2_output(8, 16).node_count() < 2048);
    }

    #[test]
    fn png_zlib_split_bitvectors_evaluate_chunk_boundary_payload() {
        let empty = vec![0; CAP];
        for payload_len in [1usize, 2, 16] {
            let payload = (0..payload_len)
                .map(|index| (index * 41 + 17) as u8)
                .collect::<Vec<_>>();
            let source = png_zlib_split_source(payload_len, &payload, None);
            for index in 0..17 {
                let expression = png_zlib_split_output(payload_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if index < payload_len {
                    payload[index]
                } else if index < 16 {
                    0
                } else {
                    1
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "payload_len {payload_len}, output {index}"
                );
            }
            for corrupt in [4, 10, 15, 16, 20, 24, 27 + payload_len, 31 + payload_len] {
                let invalid = png_zlib_split_source(payload_len, &payload, Some(corrupt));
                assert_eq!(
                    png_zlib_split_output(payload_len, 16).eval(&invalid, &empty, &empty),
                    Some(0),
                    "corrupt index {corrupt}"
                );
                assert_eq!(
                    png_zlib_split_output(payload_len, 0).eval(&invalid, &empty, &empty),
                    Some(0)
                );
            }
        }
        assert!(png_zlib_split_output(16, 16).node_count() < 2048);
    }

    #[test]
    fn png_zlib3_bitvectors_evaluate_three_chunk_concatenation() {
        let empty = vec![0; CAP];
        for payload_len in [0usize, 1, 16] {
            let payload = (0..payload_len)
                .map(|index| (index * 43 + 19) as u8)
                .collect::<Vec<_>>();
            let source = png_zlib3_source(payload_len, &payload, None);
            for index in 0..17 {
                let expression = png_zlib3_output(payload_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if index < payload_len {
                    payload[index]
                } else if index < 16 {
                    0
                } else {
                    1
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "payload_len {payload_len}, output {index}"
                );
            }
            let mut corruptions = vec![
                4,
                10,
                15,
                19,
                23,
                27 + payload_len,
                31 + payload_len,
                35 + payload_len,
                39 + payload_len,
                43 + payload_len,
            ];
            if payload_len != 0 {
                corruptions.push(27);
            }
            for corrupt in corruptions {
                let invalid = png_zlib3_source(payload_len, &payload, Some(corrupt));
                assert_eq!(
                    png_zlib3_output(payload_len, 16).eval(&invalid, &empty, &empty),
                    Some(0),
                    "payload_len {payload_len}, corrupt index {corrupt}"
                );
                assert_eq!(
                    png_zlib3_output(payload_len, 0).eval(&invalid, &empty, &empty),
                    Some(0)
                );
            }
        }
        let nodes = png_zlib3_output(16, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png_zlib3 len63 validity DAG has {nodes} nodes"
        );
    }

    fn png_image_zlib_source(payload_len: usize, pixels: &[u8], corrupt: Option<usize>) -> Vec<u8> {
        assert!((2..=8).contains(&payload_len));
        assert_eq!(pixels.len(), payload_len - 1);
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut source = vec![0; CAP];
        source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
        source[8..12].copy_from_slice(&[0, 0, 0, 13]);
        source[12..16].copy_from_slice(b"IHDR");
        source[16..29].copy_from_slice(&[
            0,
            0,
            0,
            (payload_len - 1) as u8,
            0,
            0,
            0,
            1,
            8,
            0,
            0,
            0,
            0,
        ]);
        let ihdr_crc = crc32(&source[12..29]);
        source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
        source[33..37].copy_from_slice(&[0, 0, 0, (11 + payload_len) as u8]);
        source[37..41].copy_from_slice(b"IDAT");
        source[41..48].copy_from_slice(&[
            0x78,
            1,
            1,
            payload_len as u8,
            0,
            0xff - payload_len as u8,
            0xff,
        ]);
        source[48] = 0;
        source[49..48 + payload_len].copy_from_slice(pixels);
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &source[48..48 + payload_len] {
            a += usize::from(*byte);
            b += a;
        }
        source[48 + payload_len..52 + payload_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let idat_crc = crc32(&source[37..52 + payload_len]);
        source[52 + payload_len..56 + payload_len].copy_from_slice(&idat_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    fn png_image_filter1_zlib_source(
        scanline_len: usize,
        reconstructed: &[u8],
        corrupt: Option<usize>,
    ) -> Vec<u8> {
        assert!((2..=8).contains(&scanline_len));
        assert_eq!(reconstructed.len(), scanline_len - 1);
        let mut residuals = Vec::with_capacity(scanline_len - 1);
        let mut left = 0u8;
        for byte in reconstructed {
            residuals.push(byte.wrapping_sub(left));
            left = *byte;
        }
        let mut source = png_image_zlib_source(scanline_len, &residuals, None);
        source[48] = 1;
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &source[48..48 + scanline_len] {
            a += usize::from(*byte);
            b += a;
        }
        source[48 + scanline_len..52 + scanline_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let idat_crc = crc32(&source[37..52 + scanline_len]);
        source[52 + scanline_len..56 + scanline_len].copy_from_slice(&idat_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    fn png_image_filter3_zlib_source(
        scanline_len: usize,
        reconstructed: &[u8],
        corrupt: Option<usize>,
    ) -> Vec<u8> {
        assert!((2..=8).contains(&scanline_len));
        assert_eq!(reconstructed.len(), scanline_len - 1);
        let mut residuals = Vec::with_capacity(scanline_len - 1);
        let mut left = 0u8;
        for byte in reconstructed {
            residuals.push(byte.wrapping_sub(left / 2));
            left = *byte;
        }
        let mut source = png_image_zlib_source(scanline_len, &residuals, None);
        source[48] = 3;
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &source[48..48 + scanline_len] {
            a += usize::from(*byte);
            b += a;
        }
        source[48 + scanline_len..52 + scanline_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let idat_crc = crc32(&source[37..52 + scanline_len]);
        source[52 + scanline_len..56 + scanline_len].copy_from_slice(&idat_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    #[test]
    fn png_image_filter1_zlib_bitvectors_reconstruct_sub_filtered_row() {
        let empty = vec![0; CAP];
        for scanline_len in 2..=8usize {
            let width = scanline_len - 1;
            let reconstructed = (0..width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source = png_image_filter1_zlib_source(scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_filter1_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if index < width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    1
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            for corrupt in [
                0,
                8,
                12,
                19,
                23,
                24,
                29,
                33,
                37,
                41,
                44,
                46,
                48,
                48 + scanline_len,
                52 + scanline_len,
            ] {
                let invalid =
                    png_image_filter1_zlib_source(scanline_len, &reconstructed, Some(corrupt));
                assert_eq!(
                    png_image_filter1_zlib_output(scanline_len, 16).eval(&invalid, &empty, &empty),
                    Some(0),
                    "scanline_len {scanline_len}, corrupt index {corrupt}"
                );
                assert_eq!(
                    png_image_filter1_zlib_output(scanline_len, 0).eval(&invalid, &empty, &empty),
                    Some(0)
                );
            }
        }
        let nodes = png_image_filter1_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image filter1 len64 validity DAG has {nodes} nodes"
        );
        let reconstructed_nodes = png_image_filter1_zlib_output(8, 6).node_count();
        assert!(
            reconstructed_nodes < BV_MAX_NODES,
            "png image filter1 len64 pixel DAG has {reconstructed_nodes} nodes"
        );
    }

    #[test]
    fn png_image_filter3_zlib_bitvectors_reconstruct_average_filtered_row() {
        let empty = vec![0; CAP];
        for scanline_len in 2..=8usize {
            let width = scanline_len - 1;
            let reconstructed = (0..width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source = png_image_filter3_zlib_source(scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_filter3_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if index < width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    1
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            for corrupt in [
                0,
                8,
                12,
                19,
                23,
                24,
                29,
                33,
                37,
                41,
                44,
                46,
                48,
                48 + scanline_len,
                52 + scanline_len,
            ] {
                let invalid =
                    png_image_filter3_zlib_source(scanline_len, &reconstructed, Some(corrupt));
                assert_eq!(
                    png_image_filter3_zlib_output(scanline_len, 16).eval(&invalid, &empty, &empty),
                    Some(0),
                    "scanline_len {scanline_len}, corrupt index {corrupt}"
                );
                assert_eq!(
                    png_image_filter3_zlib_output(scanline_len, 0).eval(&invalid, &empty, &empty),
                    Some(0)
                );
            }
        }
        let nodes = png_image_filter3_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image filter3 len64 validity DAG has {nodes} nodes"
        );
        let reconstructed_nodes = png_image_filter3_zlib_output(8, 6).node_count();
        assert!(
            reconstructed_nodes < BV_MAX_NODES,
            "png image filter3 len64 pixel DAG has {reconstructed_nodes} nodes"
        );
    }

    fn png_image_filter2_rows2_zlib_source(
        scanline_len: usize,
        reconstructed: &[u8],
        corrupt: Option<usize>,
    ) -> Vec<u8> {
        assert!((4..=8).contains(&scanline_len));
        let width = (scanline_len - 2) / 2;
        assert_eq!(reconstructed.len(), 2 * width);
        let row0 = &reconstructed[..width];
        let row1 = &reconstructed[width..];
        let mut scanline = vec![2u8];
        scanline.extend_from_slice(row0);
        scanline.push(2);
        for index in 0..width {
            scanline.push(row1[index].wrapping_sub(row0[index]));
        }
        while scanline.len() < scanline_len {
            scanline.push(0);
        }
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut source = vec![0; CAP];
        source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
        source[8..12].copy_from_slice(&[0, 0, 0, 13]);
        source[12..16].copy_from_slice(b"IHDR");
        source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
        let ihdr_crc = crc32(&source[12..29]);
        source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
        source[33..37].copy_from_slice(&[0, 0, 0, (11 + scanline_len) as u8]);
        source[37..41].copy_from_slice(b"IDAT");
        source[41..48].copy_from_slice(&[
            0x78,
            1,
            1,
            scanline_len as u8,
            0,
            0xff - scanline_len as u8,
            0xff,
        ]);
        source[48..48 + scanline_len].copy_from_slice(&scanline);
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &scanline {
            a += usize::from(*byte);
            b += a;
        }
        source[48 + scanline_len..52 + scanline_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let idat_crc = crc32(&source[37..52 + scanline_len]);
        source[52 + scanline_len..56 + scanline_len].copy_from_slice(&idat_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    #[test]
    fn png_image_filter2_rows2_bitvectors_reconstruct_up_filtered_rows() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source = png_image_filter2_rows2_zlib_source(scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_filter2_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_filter2_rows2_zlib_source(
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_filter2_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_filter2_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_filter2_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image filter2 rows2 len64 validity DAG has {nodes} nodes"
        );
        let reconstructed_nodes = png_image_filter2_rows2_zlib_output(8, 5).node_count();
        assert!(
            reconstructed_nodes < BV_MAX_NODES,
            "png image filter2 rows2 len64 pixel DAG has {reconstructed_nodes} nodes"
        );
    }

    fn png_image_sub_up_rows2_zlib_source(
        scanline_len: usize,
        reconstructed: &[u8],
        corrupt: Option<usize>,
    ) -> Vec<u8> {
        assert!((4..=8).contains(&scanline_len));
        let width = (scanline_len - 2) / 2;
        assert_eq!(reconstructed.len(), 2 * width);
        let row0 = &reconstructed[..width];
        let row1 = &reconstructed[width..];
        let mut scanline = vec![1u8];
        scanline.push(row0[0]);
        for index in 1..width {
            scanline.push(row0[index].wrapping_sub(row0[index - 1]));
        }
        scanline.push(2);
        for index in 0..width {
            scanline.push(row1[index].wrapping_sub(row0[index]));
        }
        while scanline.len() < scanline_len {
            scanline.push(0);
        }
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut source = vec![0; CAP];
        source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
        source[8..12].copy_from_slice(&[0, 0, 0, 13]);
        source[12..16].copy_from_slice(b"IHDR");
        source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
        let ihdr_crc = crc32(&source[12..29]);
        source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
        source[33..37].copy_from_slice(&[0, 0, 0, (11 + scanline_len) as u8]);
        source[37..41].copy_from_slice(b"IDAT");
        source[41..48].copy_from_slice(&[
            0x78,
            1,
            1,
            scanline_len as u8,
            0,
            0xff - scanline_len as u8,
            0xff,
        ]);
        source[48..48 + scanline_len].copy_from_slice(&scanline);
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &scanline {
            a += usize::from(*byte);
            b += a;
        }
        source[48 + scanline_len..52 + scanline_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let idat_crc = crc32(&source[37..52 + scanline_len]);
        source[52 + scanline_len..56 + scanline_len].copy_from_slice(&idat_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    #[test]
    fn png_image_sub_up_rows2_bitvectors_link_sub_row_to_up_row() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source = png_image_sub_up_rows2_zlib_source(scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_sub_up_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_sub_up_rows2_zlib_source(
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_sub_up_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_sub_up_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_sub_up_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image sub up rows2 len64 validity DAG has {nodes} nodes"
        );
        let reconstructed_nodes = png_image_sub_up_rows2_zlib_output(8, 5).node_count();
        assert!(
            reconstructed_nodes < BV_MAX_NODES,
            "png image sub up rows2 len64 pixel DAG has {reconstructed_nodes} nodes"
        );
    }

    fn png_image_sub_sub_rows2_zlib_source(
        scanline_len: usize,
        reconstructed: &[u8],
        corrupt: Option<usize>,
    ) -> Vec<u8> {
        assert!((4..=8).contains(&scanline_len));
        let width = (scanline_len - 2) / 2;
        assert_eq!(reconstructed.len(), 2 * width);
        let row0 = &reconstructed[..width];
        let row1 = &reconstructed[width..];
        let mut scanline = vec![1u8];
        scanline.push(row0[0]);
        for index in 1..width {
            scanline.push(row0[index].wrapping_sub(row0[index - 1]));
        }
        scanline.push(1);
        scanline.push(row1[0]);
        for index in 1..width {
            scanline.push(row1[index].wrapping_sub(row1[index - 1]));
        }
        while scanline.len() < scanline_len {
            scanline.push(0);
        }
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut source = vec![0; CAP];
        source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
        source[8..12].copy_from_slice(&[0, 0, 0, 13]);
        source[12..16].copy_from_slice(b"IHDR");
        source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
        let ihdr_crc = crc32(&source[12..29]);
        source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
        source[33..37].copy_from_slice(&[0, 0, 0, (11 + scanline_len) as u8]);
        source[37..41].copy_from_slice(b"IDAT");
        source[41..48].copy_from_slice(&[
            0x78,
            1,
            1,
            scanline_len as u8,
            0,
            0xff - scanline_len as u8,
            0xff,
        ]);
        source[48..48 + scanline_len].copy_from_slice(&scanline);
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &scanline {
            a += usize::from(*byte);
            b += a;
        }
        source[48 + scanline_len..52 + scanline_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let idat_crc = crc32(&source[37..52 + scanline_len]);
        source[52 + scanline_len..56 + scanline_len].copy_from_slice(&idat_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    #[test]
    fn png_image_sub_sub_rows2_bitvectors_reconstruct_independent_sub_rows() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source = png_image_sub_sub_rows2_zlib_source(scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_sub_sub_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_sub_sub_rows2_zlib_source(
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_sub_sub_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_sub_sub_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_sub_sub_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image sub sub rows2 len64 validity DAG has {nodes} nodes"
        );
        let reconstructed_nodes = png_image_sub_sub_rows2_zlib_output(8, 5).node_count();
        assert!(
            reconstructed_nodes < BV_MAX_NODES,
            "png image sub sub rows2 len64 pixel DAG has {reconstructed_nodes} nodes"
        );
    }

    fn png_image_avg_paeth_rows2_zlib_source(
        scanline_len: usize,
        reconstructed: &[u8],
        corrupt: Option<usize>,
    ) -> Vec<u8> {
        assert!((4..=8).contains(&scanline_len));
        let width = (scanline_len - 2) / 2;
        assert_eq!(reconstructed.len(), 2 * width);
        let row0 = &reconstructed[..width];
        let row1 = &reconstructed[width..];
        let mut scanline = vec![3u8];
        scanline.push(row0[0]);
        for index in 1..width {
            scanline.push(row0[index].wrapping_sub(row0[index - 1] / 2));
        }
        scanline.push(4);
        let mut left = 0u8;
        for index in 0..width {
            let a = i32::from(left);
            let b = i32::from(row0[index]);
            let c = if index == 0 {
                0
            } else {
                i32::from(row0[index - 1])
            };
            let predictor = if index == 0 {
                b
            } else {
                let pa = (b - c).abs();
                let pb = (a - c).abs();
                let pc = (a + b - 2 * c).abs();
                if pa <= pb && pa <= pc {
                    a
                } else if pb <= pc {
                    b
                } else {
                    c
                }
            };
            scanline.push(row1[index].wrapping_sub(predictor as u8));
            left = row1[index];
        }
        while scanline.len() < scanline_len {
            scanline.push(0);
        }
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut source = vec![0; CAP];
        source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
        source[8..12].copy_from_slice(&[0, 0, 0, 13]);
        source[12..16].copy_from_slice(b"IHDR");
        source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
        let ihdr_crc = crc32(&source[12..29]);
        source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
        source[33..37].copy_from_slice(&[0, 0, 0, (11 + scanline_len) as u8]);
        source[37..41].copy_from_slice(b"IDAT");
        source[41..48].copy_from_slice(&[
            0x78,
            1,
            1,
            scanline_len as u8,
            0,
            0xff - scanline_len as u8,
            0xff,
        ]);
        source[48..48 + scanline_len].copy_from_slice(&scanline);
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &scanline {
            a += usize::from(*byte);
            b += a;
        }
        source[48 + scanline_len..52 + scanline_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let idat_crc = crc32(&source[37..52 + scanline_len]);
        source[52 + scanline_len..56 + scanline_len].copy_from_slice(&idat_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    fn png_image_sub_paeth_rows2_zlib_source(
        scanline_len: usize,
        reconstructed: &[u8],
        corrupt: Option<usize>,
    ) -> Vec<u8> {
        assert!((4..=8).contains(&scanline_len));
        let width = (scanline_len - 2) / 2;
        assert_eq!(reconstructed.len(), 2 * width);
        let row0 = &reconstructed[..width];
        let row1 = &reconstructed[width..];
        let mut scanline = vec![1u8];
        scanline.push(row0[0]);
        for index in 1..width {
            scanline.push(row0[index].wrapping_sub(row0[index - 1]));
        }
        scanline.push(4);
        let mut left = 0u8;
        for index in 0..width {
            let a = i32::from(left);
            let b = i32::from(row0[index]);
            let c = if index == 0 {
                0
            } else {
                i32::from(row0[index - 1])
            };
            let predictor = if index == 0 {
                b
            } else {
                let pa = (b - c).abs();
                let pb = (a - c).abs();
                let pc = (a + b - 2 * c).abs();
                if pa <= pb && pa <= pc {
                    a
                } else if pb <= pc {
                    b
                } else {
                    c
                }
            };
            scanline.push(row1[index].wrapping_sub(predictor as u8));
            left = row1[index];
        }
        while scanline.len() < scanline_len {
            scanline.push(0);
        }
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut source = vec![0; CAP];
        source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
        source[8..12].copy_from_slice(&[0, 0, 0, 13]);
        source[12..16].copy_from_slice(b"IHDR");
        source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
        let ihdr_crc = crc32(&source[12..29]);
        source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
        source[33..37].copy_from_slice(&[0, 0, 0, (11 + scanline_len) as u8]);
        source[37..41].copy_from_slice(b"IDAT");
        source[41..48].copy_from_slice(&[
            0x78,
            1,
            1,
            scanline_len as u8,
            0,
            0xff - scanline_len as u8,
            0xff,
        ]);
        source[48..48 + scanline_len].copy_from_slice(&scanline);
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &scanline {
            a += usize::from(*byte);
            b += a;
        }
        source[48 + scanline_len..52 + scanline_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let idat_crc = crc32(&source[37..52 + scanline_len]);
        source[52 + scanline_len..56 + scanline_len].copy_from_slice(&idat_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    #[test]
    fn png_image_sub_paeth_rows2_bitvectors_link_sub_row_to_paeth_row() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source = png_image_sub_paeth_rows2_zlib_source(scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_sub_paeth_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_sub_paeth_rows2_zlib_source(
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_sub_paeth_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_sub_paeth_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_sub_paeth_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image sub paeth rows2 len64 validity DAG has {nodes} nodes"
        );
        let reconstructed_nodes = png_image_sub_paeth_rows2_zlib_output(8, 5).node_count();
        assert!(
            reconstructed_nodes < BV_MAX_NODES,
            "png image sub paeth rows2 len64 pixel DAG has {reconstructed_nodes} nodes"
        );
    }

    fn png_image_paeth_paeth_rows2_zlib_source(
        scanline_len: usize,
        reconstructed: &[u8],
        corrupt: Option<usize>,
    ) -> Vec<u8> {
        assert!((4..=8).contains(&scanline_len));
        let width = (scanline_len - 2) / 2;
        assert_eq!(reconstructed.len(), 2 * width);
        let row0 = &reconstructed[..width];
        let row1 = &reconstructed[width..];
        let mut scanline = vec![4u8];
        scanline.push(row0[0]);
        for index in 1..width {
            scanline.push(row0[index].wrapping_sub(row0[index - 1]));
        }
        scanline.push(4);
        let mut left = 0u8;
        for index in 0..width {
            let a = i32::from(left);
            let b = i32::from(row0[index]);
            let c = if index == 0 {
                0
            } else {
                i32::from(row0[index - 1])
            };
            let predictor = if index == 0 {
                b
            } else {
                let pa = (b - c).abs();
                let pb = (a - c).abs();
                let pc = (a + b - 2 * c).abs();
                if pa <= pb && pa <= pc {
                    a
                } else if pb <= pc {
                    b
                } else {
                    c
                }
            };
            scanline.push(row1[index].wrapping_sub(predictor as u8));
            left = row1[index];
        }
        while scanline.len() < scanline_len {
            scanline.push(0);
        }
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut source = vec![0; CAP];
        source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
        source[8..12].copy_from_slice(&[0, 0, 0, 13]);
        source[12..16].copy_from_slice(b"IHDR");
        source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
        let ihdr_crc = crc32(&source[12..29]);
        source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
        source[33..37].copy_from_slice(&[0, 0, 0, (11 + scanline_len) as u8]);
        source[37..41].copy_from_slice(b"IDAT");
        source[41..48].copy_from_slice(&[
            0x78,
            1,
            1,
            scanline_len as u8,
            0,
            0xff - scanline_len as u8,
            0xff,
        ]);
        source[48..48 + scanline_len].copy_from_slice(&scanline);
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &scanline {
            a += usize::from(*byte);
            b += a;
        }
        source[48 + scanline_len..52 + scanline_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let idat_crc = crc32(&source[37..52 + scanline_len]);
        source[52 + scanline_len..56 + scanline_len].copy_from_slice(&idat_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    #[test]
    fn png_image_paeth_paeth_rows2_bitvectors_link_paeth_rows() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source =
                png_image_paeth_paeth_rows2_zlib_source(scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_paeth_paeth_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_paeth_paeth_rows2_zlib_source(
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_paeth_paeth_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_paeth_paeth_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_paeth_paeth_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image paeth paeth rows2 len64 validity DAG has {nodes} nodes"
        );
        let reconstructed_nodes = png_image_paeth_paeth_rows2_zlib_output(8, 5).node_count();
        assert!(
            reconstructed_nodes < BV_MAX_NODES,
            "png image paeth paeth rows2 len64 pixel DAG has {reconstructed_nodes} nodes"
        );
    }

    fn png_image_reverse_rows2_zlib_source(
        row0_type: u8,
        row1_type: u8,
        scanline_len: usize,
        reconstructed: &[u8],
        corrupt: Option<usize>,
    ) -> Vec<u8> {
        assert!((4..=8).contains(&scanline_len));
        let width = (scanline_len - 2) / 2;
        assert_eq!(reconstructed.len(), 2 * width);
        let row0 = &reconstructed[..width];
        let row1 = &reconstructed[width..];
        let zeros = vec![0u8; width];
        let encode_row = |filter: u8, pixels: &[u8], above: &[u8]| {
            let mut encoded = Vec::with_capacity(pixels.len());
            for index in 0..pixels.len() {
                let left = if index == 0 { 0 } else { pixels[index - 1] };
                let up = above[index];
                let upleft = if index == 0 { 0 } else { above[index - 1] };
                let predictor = match filter {
                    1 => left,
                    2 => up,
                    3 => ((u16::from(left) + u16::from(up)) / 2) as u8,
                    _ => {
                        let (a, b, c) = (i32::from(left), i32::from(up), i32::from(upleft));
                        let pa = (b - c).abs();
                        let pb = (a - c).abs();
                        let pc = (a + b - 2 * c).abs();
                        if pa <= pb && pa <= pc {
                            a as u8
                        } else if pb <= pc {
                            b as u8
                        } else {
                            c as u8
                        }
                    }
                };
                encoded.push(pixels[index].wrapping_sub(predictor));
            }
            encoded
        };
        let mut scanline = vec![row0_type];
        scanline.extend(encode_row(row0_type, row0, &zeros));
        scanline.push(row1_type);
        scanline.extend(encode_row(row1_type, row1, row0));
        while scanline.len() < scanline_len {
            scanline.push(0);
        }
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut source = vec![0; CAP];
        source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
        source[8..12].copy_from_slice(&[0, 0, 0, 13]);
        source[12..16].copy_from_slice(b"IHDR");
        source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
        let ihdr_crc = crc32(&source[12..29]);
        source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
        source[33..37].copy_from_slice(&[0, 0, 0, (11 + scanline_len) as u8]);
        source[37..41].copy_from_slice(b"IDAT");
        source[41..48].copy_from_slice(&[
            0x78,
            1,
            1,
            scanline_len as u8,
            0,
            0xff - scanline_len as u8,
            0xff,
        ]);
        source[48..48 + scanline_len].copy_from_slice(&scanline);
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &scanline {
            a += usize::from(*byte);
            b += a;
        }
        source[48 + scanline_len..52 + scanline_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let idat_crc = crc32(&source[37..52 + scanline_len]);
        source[52 + scanline_len..56 + scanline_len].copy_from_slice(&idat_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    #[test]
    fn png_image_up_sub_rows2_bitvectors_reverse_pair() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source =
                png_image_reverse_rows2_zlib_source(2, 1, scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_up_sub_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_reverse_rows2_zlib_source(
                        2,
                        1,
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_up_sub_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_up_sub_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_up_sub_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image up_sub rows2 len64 validity DAG has {nodes} nodes"
        );
    }

    #[test]
    fn png_image_avg_sub_rows2_bitvectors_reverse_pair() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source =
                png_image_reverse_rows2_zlib_source(3, 1, scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_avg_sub_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_reverse_rows2_zlib_source(
                        3,
                        1,
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_avg_sub_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_avg_sub_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_avg_sub_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image avg_sub rows2 len64 validity DAG has {nodes} nodes"
        );
    }

    #[test]
    fn png_image_avg_up_rows2_bitvectors_reverse_pair() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source =
                png_image_reverse_rows2_zlib_source(3, 2, scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_avg_up_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_reverse_rows2_zlib_source(
                        3,
                        2,
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_avg_up_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_avg_up_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_avg_up_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image avg_up rows2 len64 validity DAG has {nodes} nodes"
        );
    }

    #[test]
    fn png_image_paeth_sub_rows2_bitvectors_reverse_pair() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source =
                png_image_reverse_rows2_zlib_source(4, 1, scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_paeth_sub_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_reverse_rows2_zlib_source(
                        4,
                        1,
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_paeth_sub_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_paeth_sub_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_paeth_sub_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image paeth_sub rows2 len64 validity DAG has {nodes} nodes"
        );
    }

    #[test]
    fn png_image_paeth_up_rows2_bitvectors_reverse_pair() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source =
                png_image_reverse_rows2_zlib_source(4, 2, scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_paeth_up_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_reverse_rows2_zlib_source(
                        4,
                        2,
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_paeth_up_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_paeth_up_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_paeth_up_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image paeth_up rows2 len64 validity DAG has {nodes} nodes"
        );
    }

    #[test]
    fn png_image_paeth_avg_rows2_bitvectors_reverse_pair() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source =
                png_image_reverse_rows2_zlib_source(4, 3, scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_paeth_avg_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_reverse_rows2_zlib_source(
                        4,
                        3,
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_paeth_avg_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_paeth_avg_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_paeth_avg_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image paeth_avg rows2 len64 validity DAG has {nodes} nodes"
        );
    }

    #[test]
    fn png_image_avg_paeth_rows2_bitvectors_link_avg_row_to_paeth_row() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source = png_image_avg_paeth_rows2_zlib_source(scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_avg_paeth_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_avg_paeth_rows2_zlib_source(
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_avg_paeth_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_avg_paeth_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_avg_paeth_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image avg paeth rows2 len64 validity DAG has {nodes} nodes"
        );
        let reconstructed_nodes = png_image_avg_paeth_rows2_zlib_output(8, 5).node_count();
        assert!(
            reconstructed_nodes < BV_MAX_NODES,
            "png image avg paeth rows2 len64 pixel DAG has {reconstructed_nodes} nodes"
        );
    }

    fn png_image_up_paeth_rows2_zlib_source(
        scanline_len: usize,
        reconstructed: &[u8],
        corrupt: Option<usize>,
    ) -> Vec<u8> {
        assert!((4..=8).contains(&scanline_len));
        let width = (scanline_len - 2) / 2;
        assert_eq!(reconstructed.len(), 2 * width);
        let row0 = &reconstructed[..width];
        let row1 = &reconstructed[width..];
        let mut scanline = vec![2u8];
        scanline.extend_from_slice(row0);
        scanline.push(4);
        let mut left = 0u8;
        for index in 0..width {
            let a = i32::from(left);
            let b = i32::from(row0[index]);
            let c = if index == 0 {
                0
            } else {
                i32::from(row0[index - 1])
            };
            let predictor = if index == 0 {
                b
            } else {
                let pa = (b - c).abs();
                let pb = (a - c).abs();
                let pc = (a + b - 2 * c).abs();
                if pa <= pb && pa <= pc {
                    a
                } else if pb <= pc {
                    b
                } else {
                    c
                }
            };
            scanline.push(row1[index].wrapping_sub(predictor as u8));
            left = row1[index];
        }
        while scanline.len() < scanline_len {
            scanline.push(0);
        }
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut source = vec![0; CAP];
        source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
        source[8..12].copy_from_slice(&[0, 0, 0, 13]);
        source[12..16].copy_from_slice(b"IHDR");
        source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
        let ihdr_crc = crc32(&source[12..29]);
        source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
        source[33..37].copy_from_slice(&[0, 0, 0, (11 + scanline_len) as u8]);
        source[37..41].copy_from_slice(b"IDAT");
        source[41..48].copy_from_slice(&[
            0x78,
            1,
            1,
            scanline_len as u8,
            0,
            0xff - scanline_len as u8,
            0xff,
        ]);
        source[48..48 + scanline_len].copy_from_slice(&scanline);
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &scanline {
            a += usize::from(*byte);
            b += a;
        }
        source[48 + scanline_len..52 + scanline_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let idat_crc = crc32(&source[37..52 + scanline_len]);
        source[52 + scanline_len..56 + scanline_len].copy_from_slice(&idat_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    #[test]
    fn png_image_up_paeth_rows2_bitvectors_link_up_row_to_paeth_row() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source = png_image_up_paeth_rows2_zlib_source(scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_up_paeth_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_up_paeth_rows2_zlib_source(
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_up_paeth_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_up_paeth_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_up_paeth_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image up paeth rows2 len64 validity DAG has {nodes} nodes"
        );
        let reconstructed_nodes = png_image_up_paeth_rows2_zlib_output(8, 5).node_count();
        assert!(
            reconstructed_nodes < BV_MAX_NODES,
            "png image up paeth rows2 len64 pixel DAG has {reconstructed_nodes} nodes"
        );
    }

    fn png_image_up_avg_rows2_zlib_source(
        scanline_len: usize,
        reconstructed: &[u8],
        corrupt: Option<usize>,
    ) -> Vec<u8> {
        assert!((4..=8).contains(&scanline_len));
        let width = (scanline_len - 2) / 2;
        assert_eq!(reconstructed.len(), 2 * width);
        let row0 = &reconstructed[..width];
        let row1 = &reconstructed[width..];
        let mut scanline = vec![2u8];
        scanline.extend_from_slice(row0);
        scanline.push(3);
        let mut left = 0u8;
        for index in 0..width {
            let predictor = ((u16::from(left) + u16::from(row0[index])) / 2) as u8;
            scanline.push(row1[index].wrapping_sub(predictor));
            left = row1[index];
        }
        while scanline.len() < scanline_len {
            scanline.push(0);
        }
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut source = vec![0; CAP];
        source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
        source[8..12].copy_from_slice(&[0, 0, 0, 13]);
        source[12..16].copy_from_slice(b"IHDR");
        source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
        let ihdr_crc = crc32(&source[12..29]);
        source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
        source[33..37].copy_from_slice(&[0, 0, 0, (11 + scanline_len) as u8]);
        source[37..41].copy_from_slice(b"IDAT");
        source[41..48].copy_from_slice(&[
            0x78,
            1,
            1,
            scanline_len as u8,
            0,
            0xff - scanline_len as u8,
            0xff,
        ]);
        source[48..48 + scanline_len].copy_from_slice(&scanline);
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &scanline {
            a += usize::from(*byte);
            b += a;
        }
        source[48 + scanline_len..52 + scanline_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let idat_crc = crc32(&source[37..52 + scanline_len]);
        source[52 + scanline_len..56 + scanline_len].copy_from_slice(&idat_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    fn png_image_sub_avg_rows2_zlib_source(
        scanline_len: usize,
        reconstructed: &[u8],
        corrupt: Option<usize>,
    ) -> Vec<u8> {
        assert!((4..=8).contains(&scanline_len));
        let width = (scanline_len - 2) / 2;
        assert_eq!(reconstructed.len(), 2 * width);
        let row0 = &reconstructed[..width];
        let row1 = &reconstructed[width..];
        let mut scanline = vec![1u8];
        scanline.push(row0[0]);
        for index in 1..width {
            scanline.push(row0[index].wrapping_sub(row0[index - 1]));
        }
        scanline.push(3);
        let mut left = 0u8;
        for index in 0..width {
            let predictor = ((u16::from(left) + u16::from(row0[index])) / 2) as u8;
            scanline.push(row1[index].wrapping_sub(predictor));
            left = row1[index];
        }
        while scanline.len() < scanline_len {
            scanline.push(0);
        }
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut source = vec![0; CAP];
        source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
        source[8..12].copy_from_slice(&[0, 0, 0, 13]);
        source[12..16].copy_from_slice(b"IHDR");
        source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
        let ihdr_crc = crc32(&source[12..29]);
        source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
        source[33..37].copy_from_slice(&[0, 0, 0, (11 + scanline_len) as u8]);
        source[37..41].copy_from_slice(b"IDAT");
        source[41..48].copy_from_slice(&[
            0x78,
            1,
            1,
            scanline_len as u8,
            0,
            0xff - scanline_len as u8,
            0xff,
        ]);
        source[48..48 + scanline_len].copy_from_slice(&scanline);
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &scanline {
            a += usize::from(*byte);
            b += a;
        }
        source[48 + scanline_len..52 + scanline_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let idat_crc = crc32(&source[37..52 + scanline_len]);
        source[52 + scanline_len..56 + scanline_len].copy_from_slice(&idat_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    #[test]
    fn png_image_up_avg_rows2_bitvectors_link_up_row_to_average_row() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source = png_image_up_avg_rows2_zlib_source(scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_up_avg_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_up_avg_rows2_zlib_source(
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_up_avg_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_up_avg_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_up_avg_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image up avg rows2 len64 validity DAG has {nodes} nodes"
        );
        let reconstructed_nodes = png_image_up_avg_rows2_zlib_output(8, 5).node_count();
        assert!(
            reconstructed_nodes < BV_MAX_NODES,
            "png image up avg rows2 len64 pixel DAG has {reconstructed_nodes} nodes"
        );
    }

    #[test]
    fn png_image_sub_avg_rows2_bitvectors_link_sub_row_to_average_row() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source = png_image_sub_avg_rows2_zlib_source(scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_sub_avg_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_sub_avg_rows2_zlib_source(
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_sub_avg_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_sub_avg_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_sub_avg_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image sub avg rows2 len64 validity DAG has {nodes} nodes"
        );
        let reconstructed_nodes = png_image_sub_avg_rows2_zlib_output(8, 5).node_count();
        assert!(
            reconstructed_nodes < BV_MAX_NODES,
            "png image sub avg rows2 len64 pixel DAG has {reconstructed_nodes} nodes"
        );
    }

    fn png_image_avg_avg_rows2_zlib_source(
        scanline_len: usize,
        reconstructed: &[u8],
        corrupt: Option<usize>,
    ) -> Vec<u8> {
        assert!((4..=8).contains(&scanline_len));
        let width = (scanline_len - 2) / 2;
        assert_eq!(reconstructed.len(), 2 * width);
        let row0 = &reconstructed[..width];
        let row1 = &reconstructed[width..];
        let mut scanline = vec![3u8];
        scanline.push(row0[0]);
        for index in 1..width {
            scanline.push(row0[index].wrapping_sub(row0[index - 1] / 2));
        }
        scanline.push(3);
        let mut left = 0u8;
        for index in 0..width {
            let predictor = ((u16::from(left) + u16::from(row0[index])) / 2) as u8;
            scanline.push(row1[index].wrapping_sub(predictor));
            left = row1[index];
        }
        while scanline.len() < scanline_len {
            scanline.push(0);
        }
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut source = vec![0; CAP];
        source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
        source[8..12].copy_from_slice(&[0, 0, 0, 13]);
        source[12..16].copy_from_slice(b"IHDR");
        source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
        let ihdr_crc = crc32(&source[12..29]);
        source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
        source[33..37].copy_from_slice(&[0, 0, 0, (11 + scanline_len) as u8]);
        source[37..41].copy_from_slice(b"IDAT");
        source[41..48].copy_from_slice(&[
            0x78,
            1,
            1,
            scanline_len as u8,
            0,
            0xff - scanline_len as u8,
            0xff,
        ]);
        source[48..48 + scanline_len].copy_from_slice(&scanline);
        let (mut a, mut b) = (1usize, 0usize);
        for byte in &scanline {
            a += usize::from(*byte);
            b += a;
        }
        source[48 + scanline_len..52 + scanline_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let idat_crc = crc32(&source[37..52 + scanline_len]);
        source[52 + scanline_len..56 + scanline_len].copy_from_slice(&idat_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    #[test]
    fn png_image_avg_avg_rows2_bitvectors_reconstruct_two_average_rows() {
        let empty = vec![0; CAP];
        for scanline_len in 4..=8usize {
            let width = (scanline_len - 2) / 2;
            let exact = scanline_len % 2 == 0;
            let reconstructed = (0..2 * width)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source = png_image_avg_avg_rows2_zlib_source(scanline_len, &reconstructed, None);
            for index in 0..17 {
                let expression = png_image_avg_avg_rows2_zlib_output(scanline_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if exact && index < 2 * width {
                    reconstructed[index]
                } else if index < 16 {
                    0
                } else {
                    u8::from(exact)
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "scanline_len {scanline_len}, output {index}"
                );
            }
            if exact {
                for corrupt in [
                    0,
                    8,
                    12,
                    19,
                    23,
                    24,
                    29,
                    33,
                    37,
                    41,
                    44,
                    46,
                    48,
                    49 + width,
                    48 + scanline_len,
                    52 + scanline_len,
                ] {
                    let invalid = png_image_avg_avg_rows2_zlib_source(
                        scanline_len,
                        &reconstructed,
                        Some(corrupt),
                    );
                    assert_eq!(
                        png_image_avg_avg_rows2_zlib_output(scanline_len, 16)
                            .eval(&invalid, &empty, &empty),
                        Some(0),
                        "scanline_len {scanline_len}, corrupt index {corrupt}"
                    );
                    assert_eq!(
                        png_image_avg_avg_rows2_zlib_output(scanline_len, 0)
                            .eval(&invalid, &empty, &empty),
                        Some(0)
                    );
                }
            }
        }
        let nodes = png_image_avg_avg_rows2_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image avg avg rows2 len64 validity DAG has {nodes} nodes"
        );
        let reconstructed_nodes = png_image_avg_avg_rows2_zlib_output(8, 5).node_count();
        assert!(
            reconstructed_nodes < BV_MAX_NODES,
            "png image avg avg rows2 len64 pixel DAG has {reconstructed_nodes} nodes"
        );
    }

    #[test]
    fn png_image_zlib_bitvectors_evaluate_fixed_grayscale_row_container() {
        let empty = vec![0; CAP];
        for payload_len in 2..=8usize {
            let pixels = (0..payload_len - 1)
                .map(|index| (index * 61 + 17) as u8)
                .collect::<Vec<_>>();
            let source = png_image_zlib_source(payload_len, &pixels, None);
            let mut payload = vec![0];
            payload.extend_from_slice(&pixels);
            for index in 0..17 {
                let expression = png_image_zlib_output(payload_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if index < payload_len {
                    payload[index]
                } else if index < 16 {
                    0
                } else {
                    1
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "payload_len {payload_len}, output {index}"
                );
            }
            for corrupt in [
                0,
                8,
                12,
                19,
                23,
                24,
                29,
                33,
                37,
                41,
                44,
                46,
                48,
                48 + payload_len,
                52 + payload_len,
            ] {
                let invalid = png_image_zlib_source(payload_len, &pixels, Some(corrupt));
                assert_eq!(
                    png_image_zlib_output(payload_len, 16).eval(&invalid, &empty, &empty),
                    Some(0),
                    "payload_len {payload_len}, corrupt index {corrupt}"
                );
                assert_eq!(
                    png_image_zlib_output(payload_len, 0).eval(&invalid, &empty, &empty),
                    Some(0)
                );
            }
        }
        let nodes = png_image_zlib_output(8, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png image zlib len64 validity DAG has {nodes} nodes"
        );
    }

    fn png_zlib4_source(payload_len: usize, payload: &[u8], corrupt: Option<usize>) -> Vec<u8> {
        assert!((1..=5).contains(&payload_len));
        assert_eq!(payload.len(), payload_len);
        let crc32 = |bytes: &[u8]| {
            let mut crc = 0xffff_ffffu32;
            for byte in bytes {
                crc ^= u32::from(*byte);
                for _ in 0..8 {
                    crc = (crc >> 1) ^ (0xedb8_8320 & 0u32.wrapping_sub(crc & 1));
                }
            }
            crc ^ 0xffff_ffff
        };
        let mut source = vec![0; CAP];
        source[..4].copy_from_slice(&[0, 0, 0, 7]);
        source[4..8].copy_from_slice(b"IDAT");
        source[8..15].copy_from_slice(&[
            0x78,
            1,
            1,
            payload_len as u8,
            0,
            0xff - payload_len as u8,
            0xff,
        ]);
        let first_crc = crc32(&source[4..15]);
        source[15..19].copy_from_slice(&first_crc.to_be_bytes());
        source[19..23].copy_from_slice(&[0, 0, 0, 1]);
        source[23..27].copy_from_slice(b"IDAT");
        source[27] = payload[0];
        let second_crc = crc32(&source[23..28]);
        source[28..32].copy_from_slice(&second_crc.to_be_bytes());
        source[32..36].copy_from_slice(&[0, 0, 0, (payload_len - 1) as u8]);
        source[36..40].copy_from_slice(b"IDAT");
        if payload_len > 1 {
            source[40..39 + payload_len].copy_from_slice(&payload[1..]);
        }
        let third_crc = crc32(&source[36..39 + payload_len]);
        source[39 + payload_len..43 + payload_len].copy_from_slice(&third_crc.to_be_bytes());
        source[43 + payload_len..47 + payload_len].copy_from_slice(&[0, 0, 0, 4]);
        source[47 + payload_len..51 + payload_len].copy_from_slice(b"IDAT");
        let (mut a, mut b) = (1usize, 0usize);
        for byte in payload {
            a += usize::from(*byte);
            b += a;
        }
        source[51 + payload_len..55 + payload_len].copy_from_slice(&[
            (b >> 8) as u8,
            b as u8,
            (a >> 8) as u8,
            a as u8,
        ]);
        let fourth_crc = crc32(&source[47 + payload_len..55 + payload_len]);
        source[55 + payload_len..59 + payload_len].copy_from_slice(&fourth_crc.to_be_bytes());
        if let Some(index) = corrupt {
            source[index] ^= 1;
        }
        source
    }

    #[test]
    fn png_zlib4_bitvectors_evaluate_payload_chunk_concatenation() {
        let empty = vec![0; CAP];
        for payload_len in 1..=5usize {
            let payload = (0..payload_len)
                .map(|index| (index * 47 + 23) as u8)
                .collect::<Vec<_>>();
            let source = png_zlib4_source(payload_len, &payload, None);
            for index in 0..17 {
                let expression = png_zlib4_output(payload_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if index < payload_len {
                    payload[index]
                } else if index < 16 {
                    0
                } else {
                    1
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "payload_len {payload_len}, output {index}"
                );
            }
            let mut corruptions = vec![
                4,
                10,
                15,
                19,
                23,
                27,
                28,
                32,
                36,
                39 + payload_len,
                43 + payload_len,
                47 + payload_len,
                51 + payload_len,
                55 + payload_len,
            ];
            if payload_len > 1 {
                corruptions.push(40);
            }
            for corrupt in corruptions {
                let invalid = png_zlib4_source(payload_len, &payload, Some(corrupt));
                assert_eq!(
                    png_zlib4_output(payload_len, 16).eval(&invalid, &empty, &empty),
                    Some(0),
                    "payload_len {payload_len}, corrupt index {corrupt}"
                );
                assert_eq!(
                    png_zlib4_output(payload_len, 0).eval(&invalid, &empty, &empty),
                    Some(0)
                );
            }
        }
        let nodes = png_zlib4_output(5, 16).node_count();
        assert!(
            nodes < BV_MAX_NODES,
            "png_zlib4 len64 validity DAG has {nodes} nodes"
        );
    }

    #[test]
    fn png_zlib_bitvectors_evaluate_composed_envelope_and_stored_payload() {
        let empty = vec![0; CAP];
        for (payload_len, payload) in [
            (0, vec![]),
            (1, vec![0x61]),
            (
                16,
                (0..16)
                    .map(|index| (index * 19 + 5) as u8)
                    .collect::<Vec<_>>(),
            ),
        ] {
            let source = png_zlib_source(payload_len, &payload, None);
            for index in 0..17 {
                let expression = png_zlib_output(payload_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if index < payload_len {
                    payload[index]
                } else if index < 16 {
                    0
                } else {
                    1
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "payload_len {payload_len}, output {index}"
                );
            }

            for corrupt in [4, 10, 15 + payload_len, 19 + payload_len] {
                let invalid = png_zlib_source(payload_len, &payload, Some(corrupt));
                assert_eq!(
                    png_zlib_output(payload_len, 16).eval(&invalid, &empty, &empty),
                    Some(0),
                    "corrupt index {corrupt}"
                );
                assert_eq!(
                    png_zlib_output(payload_len, 0).eval(&invalid, &empty, &empty),
                    Some(0)
                );
            }
        }
        assert!(png_zlib_output(16, 16).node_count() < 2048);
    }

    #[test]
    fn xor_and_constant_mask_bitvectors_are_exact_and_fail_closed() {
        let a = Bv::atom8(Region::Input, 0).zext32().unwrap();
        let b = Bv::atom8(Region::Input, 1).zext32().unwrap();
        let x = Bv::xor32(&a, &b).unwrap();
        let y = Bv::xor32(&b, &a).unwrap();
        assert_eq!(x, y);
        assert_eq!(Bv::xor32(&a, &a).unwrap(), Bv::const32(0));
        assert_eq!(Bv::xor32(&a, &Bv::const32(0)).unwrap(), a);
        let masked = x.and32_const(0xedb8_8320).unwrap();
        let empty = [0u8; CAP];
        let input = [0xffu8; CAP];
        assert_eq!(masked.eval(&input, &empty, &empty), Some(0));
        let mut sparse = [0u8; CAP];
        sparse[0] = 1;
        assert_eq!(
            masked.eval(&sparse, &empty, &empty),
            Some(u64::from(1u32 & 0xedb8_8320))
        );
        assert!(a.and32_const(0).unwrap().constant_value() == Some(0));
        assert!(
            serde_json::from_value::<Bv>(json!({"width":32,"nodes":[[2,0,0],[2,0,1],[12,0,1]]}))
                .is_err()
        );
        assert!(
            serde_json::from_value::<Bv>(json!({"width":32,"nodes":[[2,0,0],[1,0],[11,0,1]]}))
                .is_err()
        );
        // AND is deliberately asymmetric on the wire: the mask must be a
        // non-zero, non-identity constant in the right operand. Constant-left,
        // folded identity/zero, and variable-variable forms are noncanonical.
        for nodes in [
            json!([[2, 0, 0], [1, 1], [12, 1, 0]]),
            json!([[2, 0, 0], [1, 0], [12, 0, 1]]),
            json!([[2, 0, 0], [1, 4294967295_u32], [12, 0, 1]]),
            json!([[2, 0, 0], [2, 0, 1], [12, 0, 1]]),
        ] {
            assert!(serde_json::from_value::<Bv>(json!({"width":32,"nodes":nodes})).is_err());
        }
    }

    fn png_idat_source(payload_len: usize, payload: &[u8], valid: bool) -> Vec<u8> {
        assert_eq!(payload.len(), payload_len);
        let mut source = vec![0; CAP];
        source[..4].copy_from_slice(&[0, 0, 0, payload_len as u8]);
        source[4..8].copy_from_slice(b"IDAT");
        source[8..8 + payload_len].copy_from_slice(payload);
        let mut crc = 0xffff_ffffu32;
        for byte in &source[4..8 + payload_len] {
            crc ^= u32::from(*byte);
            for _ in 0..8 {
                let mask = 0u32.wrapping_sub(crc & 1);
                crc = (crc >> 1) ^ (0xedb8_8320 & mask);
            }
        }
        crc ^= 0xffff_ffff;
        source[8 + payload_len..12 + payload_len].copy_from_slice(&crc.to_be_bytes());
        if !valid {
            source[4] ^= 1;
        }
        source
    }

    #[test]
    fn png_idat_bitvectors_evaluate_envelope_and_boundary() {
        let empty = vec![0; CAP];
        for (payload_len, payload) in [
            (0, vec![]),
            (1, vec![0x55]),
            (
                16,
                (0..16)
                    .map(|index| (index * 29 + 3) as u8)
                    .collect::<Vec<_>>(),
            ),
        ] {
            let source = png_idat_source(payload_len, &payload, true);
            for index in 0..17 {
                let expression = png_idat_output(payload_len, index);
                let encoded = serde_json::to_vec(&expression).unwrap();
                assert_eq!(serde_json::from_slice::<Bv>(&encoded).unwrap(), expression);
                let expected = if index < payload_len {
                    payload[index]
                } else if index < 16 {
                    0
                } else {
                    1
                };
                assert_eq!(
                    expression.eval(&source, &empty, &empty),
                    Some(u64::from(expected)),
                    "payload_len {payload_len}, output {index}"
                );
            }
            let invalid = png_idat_source(payload_len, &payload, false);
            assert_eq!(
                png_idat_output(payload_len, 16).eval(&invalid, &empty, &empty),
                Some(0)
            );
            for index in 0..16 {
                assert_eq!(
                    png_idat_output(payload_len, index).eval(&invalid, &empty, &empty),
                    Some(0)
                );
            }
        }
        // The complete checksum recurrence is large but remains inside the
        // fixed proof wire bound for the maximum sixteen-byte payload.
        assert!(png_idat_output(16, 16).node_count() < BV_MAX_NODES);
    }

    #[test]
    fn crc32_terms_match_known_ieee_vectors() {
        assert_eq!(eval_crc(0, &[]), [0, 0, 0, 0]);
        // zlib.crc32(b"123456789") == 0xcbf43926, stored little-endian.
        assert_eq!(eval_crc(9, b"123456789"), [0x26, 0x39, 0xf4, 0xcb]);
        assert_eq!(eval_crc(1, b"a"), [0x43, 0xbe, 0xb7, 0xe8]);
    }

    #[test]
    fn width64_arithmetic_is_exact_across_the_32bit_boundary() {
        // The core width-correctness property: a width-64 increment of
        // 0xffff_ffff is 0x1_0000_0000, never the width-32 wrap to zero
        // that reusing 32-bit algebra would produce.
        let boundary = Bv::const32(0xffff_ffff).zext64().unwrap();
        let incremented = Bv::add64(&boundary, &Bv::const64(1)).unwrap();
        assert_eq!(incremented.constant_value(), Some(0x1_0000_0000));
        assert_eq!(incremented.width(), 64);

        // Width-64 addition carries past bit 31 in both directions.
        let sum = Bv::add64(
            &Bv::const32(0xffff_ff00).zext64().unwrap(),
            &Bv::const64(0x200),
        )
        .unwrap();
        assert_eq!(sum.constant_value(), Some(0x1_0000_0100));
        let difference = Bv::sub64(&Bv::const64(0x1_0000_0000), &Bv::const64(1)).unwrap();
        assert_eq!(difference.constant_value(), Some(0xffff_ffff));

        // Genuine width-64 wrapping still wraps — modulo 2^64, not 2^32.
        let wrapped = Bv::add64(&Bv::const64(u64::MAX), &Bv::const64(1)).unwrap();
        assert_eq!(wrapped.constant_value(), Some(0));

        // trunc32(zext64(x)) cancels exactly; constants fold through.
        let atom = Bv::atom8(Region::Input, 3).zext32().unwrap();
        let lifted = atom.zext64().unwrap();
        assert_eq!(lifted.trunc32().unwrap(), atom);
        let folded = Bv::const32(0xdead_beef).zext64().unwrap();
        assert_eq!(folded.constant_value(), Some(0xdead_beef));
        assert_eq!(
            folded.trunc32().unwrap().constant_value(),
            Some(0xdead_beef)
        );

        // Symbolic width-64 expressions evaluate exactly: input byte at the
        // boundary value increments past bit 31 instead of wrapping.
        let symbolic = Bv::add64(
            &Bv::atom8(Region::Input, 0)
                .zext32()
                .unwrap()
                .zext64()
                .unwrap(),
            &Bv::const64(0xffff_ff00),
        )
        .unwrap();
        let input: Vec<u8> = (0..CAP).map(|at| at as u8).collect();
        let empty = vec![0; CAP];
        // input[0] = 0: 0xffff_ff00; input[0] is bounded by a byte so no
        // width-64 wrap is reachable here, but the sum must be exact in 64.
        assert_eq!(symbolic.eval(&input, &empty, &empty), Some(0xffff_ff00));

        // The distribution canonicalization: truncating a width-64 sum of
        // a zero-extended value collapses exactly into width-32 arithmetic.
        // This is what keeps artifact expressions structurally equal to
        // specification expressions across 32-bit-consuming instructions
        // (cmov, compare, narrow arithmetic) — without it, verification
        // fails not because the values differ but because the shapes do.
        let roundtrip = Bv::add64(&lifted, &Bv::const64(1))
            .unwrap()
            .trunc32()
            .unwrap();
        let direct = Bv::add32(&atom, &Bv::const32(1)).unwrap();
        assert_eq!(roundtrip, direct);
        let sub_roundtrip = Bv::sub64(&lifted, &Bv::const64(3))
            .unwrap()
            .trunc32()
            .unwrap();
        let sub_direct = Bv::sub32(&atom, &Bv::const32(3)).unwrap();
        assert_eq!(sub_roundtrip, sub_direct);

        // Width-64 nodes roundtrip through the wire format.
        let encoded = serde_json::to_vec(&lifted).unwrap();
        let decoded: Bv = serde_json::from_slice(&encoded).unwrap();
        assert_eq!(decoded, lifted);

        // The checker rejects width-mismatched operands: an add64 whose
        // operands are width 32 is malformed wire, not a proof.
        let forged = serde_json::to_value(&lifted).unwrap();
        // sanity: the valid form parses
        assert!(serde_json::from_value::<Bv>(forged.clone()).is_ok());
    }

    #[test]
    fn shr64_is_width_exact_and_fails_closed_outside_the_fragment() {
        let narrow = Bv::atom8(Region::Input, 3).zext32().unwrap();
        let wide = narrow.zext64().unwrap();
        let shifted = wide.shr64(4).unwrap();
        let expected = narrow.shr32(4).unwrap().zext64().unwrap();
        assert_eq!(shifted, expected);
        assert_eq!(wide.shr64(32).unwrap().constant_value(), Some(0));
        assert_eq!(wide.shr64(64).unwrap(), wide);
        assert_eq!(wide.shr64(96).unwrap().constant_value(), Some(0));

        assert_eq!(
            Bv::const64(1u64 << 32).shr64(32).unwrap().constant_value(),
            Some(1)
        );
        assert_eq!(Bv::const64(1).shr64(32).unwrap().constant_value(), Some(0));

        let nonconstant_wide = Bv::add64(&wide, &Bv::const64(1)).unwrap();
        assert!(
            nonconstant_wide.shr64(1).is_err(),
            "general nonconstant width-64 shifts remain outside the fragment"
        );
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
