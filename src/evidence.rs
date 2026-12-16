use crate::{
    bits::{BitByte, Bv},
    common::*,
    machine::{Byte, Claim, Diagnostic, Obligation, Program, Region, Status, Word},
    wasi::{Errno, WasiOutcome},
};
use serde::{Deserialize, Serialize, ser::SerializeStruct};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

/// Version of the machine-checkable evidence representation. This is distinct
/// from the outer proof-document schema, which also binds the artifact and model.
pub const EVIDENCE_FORMAT: &str = "amber-machine-evidence-v19";
/// Versioned external-prover request shape. Requests were unversioned inline
/// obligation arrays before evidence v9. Schema v1 introduced the compact
/// table encoding; schema v2 adds explicit WASI errno-case claims. Schema v3
/// carries untrusted scalar-Wasm stream-transition witness hints separately
/// from the regenerated obligations they may help the generator prove. Schema
/// v5 adds the corresponding untrusted scalar-native transition witness hints.
/// Schema v6 keeps that wire shape but requires rank generation to use the
/// structural scalar span inventory rather than the presence of Wasm hints.
/// Schema v7 carries the explicit scalar native up_commit composition witness
/// inline in otherwise unchanged untrusted native transition hints. Schema v9
/// carries lane-indexed vector byte-sum terms; the corresponding evidence
/// response carries mixed-span rank certificates for machine-checked SSE2
/// stream transitions. Schema v10 admits the canonical width-32 xor32 and
/// constant-mask and32 node tags used by the bounded PNG IDAT envelope.
pub const PROVER_REQUEST_SCHEMA: &str = "amber-machine-prover-request-v10";
const CALLEE_WITNESS_DOMAIN: &[u8] = b"amber-callee-contract-v1\0";

/// Compact commitment to the contiguous block of callee-contract obligations
/// for one entry role and length. The digest is SHA-256 over a domain separator
/// followed by the canonical JSON array of obligation IDs in proof order.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CalleeWitness {
    pub role: Role,
    pub length: usize,
    pub prefix: String,
    pub count: usize,
    pub digest: String,
}

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "rule", deny_unknown_fields)]
pub enum Rule {
    AffineZero {
        difference: Word,
    },
    SameByte {
        atom: Byte,
    },
    SameBitByte {
        width: u8,
        bits: BitByte,
    },
    SameBvByte {
        width: u8,
        /// Index into the evidence-level shared nonlinear bitvector table.
        bitvector: usize,
    },
    /// Certificate-backed nonlinear bitvector equality: the witness is a
    /// serialized LRAT certificate whose input clauses are exactly the
    /// bit-blasted disequality of the two claim expressions, validated by
    /// the independent checker at audit time with no solver present.
    /// Unlike SameBvByte's structural comparison, this rule decides
    /// equalities outside the canonical fragment - associativity, carry
    /// reasoning, distributivity - with evidence a third party can
    /// recheck.  Generation happens at proof time where solver use is
    /// legitimate; audit stays solverless.
    CertifiedBvByte {
        width: u8,
        /// The canonical serialized certificate (see lrat.rs).
        certificate: String,
    },
    CheckedDispatch {
        blocks: usize,
    },
    VerifiedCallee {
        role: Role,
        witness: CalleeWitness,
    },
    CheckedWasmTransition {
        lemma: crate::stream_proof::Lemma,
        case: u16,
        /// Index into the evidence-level canonical context-free witness-body table.
        witness: usize,
    },
    CheckedNativeTransition {
        lemma: crate::stream_proof::Lemma,
        case: u16,
        /// Index into the evidence-level canonical context-free witness-body table.
        witness: usize,
    },
    CheckedStreamRank {
        case: u16,
        /// Canonical uniform-span certificates, one for each span in the
        /// structural backedge inventory, in inventory order.
        witness: Vec<crate::stream_proof::StreamRankWitness>,
    },
    AssumedTransition {
        lemma: crate::stream_proof::Lemma,
        case: u16,
        reason: crate::stream_proof::LegacyTransitionReason,
    },
    CheckedWasiErrnoCase {
        errno: Errno,
        outcome: WasiOutcome,
    },
}

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Step {
    pub obligation: String,
    pub entry: Role,
    pub offset: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub length: Option<usize>,
    /// Obligation IDs whose proof steps must precede this step. The compact
    /// callee witness encodes large contiguous contract dependencies instead
    /// of repeating every byte-obligation ID here.
    pub depends_on: Vec<String>,
    pub rule: Rule,
}

/// Obligation claim shape used only on the external-prover request wire. It
/// is the same strict relation encoding as `machine::Claim`, except that the
/// two sides of a nonlinear bitvector equality are indexes into the
/// request-level shared table rather than repeated inline DAGs. As in the
/// inline encoding, `expected` is omitted when it is identical to `actual`.
#[derive(Debug, Clone, Eq, PartialEq)]
pub enum CompactClaim {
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
        actual: usize,
        expected: usize,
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

impl Serialize for CompactClaim {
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
enum CompactClaimWire {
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
        actual: usize,
        expected: Option<usize>,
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

impl<'de> Deserialize<'de> for CompactClaim {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        macro_rules! canonical_expected {
            ($actual:expr, $expected:expr) => {{
                match $expected {
                    Some(expected) if expected == $actual => {
                        return Err(<D::Error as serde::de::Error>::custom(
                            "noncanonical explicit equal expected claim value",
                        ));
                    }
                    Some(expected) => expected,
                    None => $actual.clone(),
                }
            }};
        }
        Ok(match CompactClaimWire::deserialize(deserializer)? {
            CompactClaimWire::Word { actual, expected } => {
                let expected = canonical_expected!(actual, expected);
                Self::Word { actual, expected }
            }
            CompactClaimWire::Byte { actual, expected } => {
                let expected = canonical_expected!(actual, expected);
                Self::Byte { actual, expected }
            }
            CompactClaimWire::BitByte { actual, expected } => {
                let expected = canonical_expected!(actual, expected);
                Self::BitByte { actual, expected }
            }
            CompactClaimWire::BvByte { actual, expected } => {
                let expected = canonical_expected!(actual, expected);
                Self::BvByte { actual, expected }
            }
            CompactClaimWire::WasiErrnoCase {
                errno,
                actual,
                expected,
            } => {
                let expected = canonical_expected!(actual, expected);
                Self::WasiErrnoCase {
                    errno,
                    actual,
                    expected,
                }
            }
            CompactClaimWire::VectorDispatch { blocks } => Self::VectorDispatch { blocks },
            CompactClaimWire::Callee { role } => Self::Callee { role },
            CompactClaimWire::Transition { lemma, case } => Self::Transition { lemma, case },
        })
    }
}

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CompactObligation {
    pub id: String,
    pub entry: Role,
    pub offset: usize,
    pub length: Option<usize>,
    pub claim: CompactClaim,
}

/// Compact, versioned input to the external proof generator. The verifier
/// remains responsible for regenerating full obligations from the artifact;
/// this wire shape only avoids sending the same canonical nonlinear DAG
/// thousands of times.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProverRequest {
    pub schema: String,
    pub bitvectors: Vec<Bv>,
    /// Canonical first-use-order stream terms used by every compressed witness
    /// body. Indexes never participate in the trusted relation directly.
    pub stream_terms: Vec<crate::stream_proof::Term>,
    /// Canonical first-use-order context-free witness bodies shared by Wasm
    /// and native hint references.
    pub stream_witnesses: Vec<crate::stream_proof::StreamWitnessBody>,
    pub obligations: Vec<CompactObligation>,
    /// Untrusted Wasm generation hints, canonicalized in obligation order.
    /// They are never evidence by themselves.
    pub wasm_stream_hints: Vec<crate::stream_proof::WasmTransitionHint>,
    /// Native hints are likewise untrusted generation input.
    pub native_stream_hints: Vec<crate::stream_proof::NativeTransitionHint>,
}

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "input", deny_unknown_fields)]
pub enum Input {
    Add {
        a: u64,
        b: u64,
    },
    Copy {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    /// User-declared entry inputs carry their entry name because the variant
    /// alone cannot identify them.  The memory shape is the output-input-len
    /// ABI: a span of input bytes and the prior output contents.
    Custom {
        entry: Role,
        len: usize,
        source: Vec<u8>,
        #[serde(default)]
        previous: Vec<u8>,
        prior_output: Vec<u8>,
    },
    Sub {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "sub4")]
    Sub4 {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "avg")]
    Avg {
        len: usize,
        source: Vec<u8>,
        previous: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "paeth")]
    Paeth {
        len: usize,
        source: Vec<u8>,
        previous: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "avg4")]
    Avg4 {
        len: usize,
        source: Vec<u8>,
        previous: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "paeth4")]
    Paeth4 {
        len: usize,
        source: Vec<u8>,
        previous: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png2")]
    Png2 {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "crc32")]
    Crc32 {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "crc32_chunk")]
    Crc32Chunk {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "zlib_stored")]
    ZlibStored {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "zlib2")]
    Zlib2 {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_idat")]
    PngIdat {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_zlib")]
    PngZlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_zlib2")]
    PngZlib2 {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_zlib_split")]
    PngZlibSplit {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_zlib3")]
    PngZlib3 {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_zlib4")]
    PngZlib4 {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_zlib")]
    PngImageZlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_filter1_zlib")]
    PngImageFilter1Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_filter3_zlib")]
    PngImageFilter3Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_filter2_rows2_zlib")]
    PngImageFilter2Rows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_sub_up_rows2_zlib")]
    PngImageSubUpRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_sub_avg_rows2_zlib")]
    PngImageSubAvgRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_up_paeth_rows2_zlib")]
    PngImageUpPaethRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_sub_paeth_rows2_zlib")]
    PngImageSubPaethRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_up_avg_rows2_zlib")]
    PngImageUpAvgRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_avg_paeth_rows2_zlib")]
    PngImageAvgPaethRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_avg_avg_rows2_zlib")]
    PngImageAvgAvgRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_sub_sub_rows2_zlib")]
    PngImageSubSubRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_paeth_paeth_rows2_zlib")]
    PngImagePaethPaethRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_up_sub_rows2_zlib")]
    PngImageUpSubRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_avg_sub_rows2_zlib")]
    PngImageAvgSubRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_avg_up_rows2_zlib")]
    PngImageAvgUpRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_paeth_sub_rows2_zlib")]
    PngImagePaethSubRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_paeth_up_rows2_zlib")]
    PngImagePaethUpRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    #[serde(rename = "png_image_paeth_avg_rows2_zlib")]
    PngImagePaethAvgRows2Zlib {
        len: usize,
        source: Vec<u8>,
        prior_output: Vec<u8>,
    },
    Up {
        len: usize,
        filtered: Vec<u8>,
        previous: Vec<u8>,
        prior_output: Vec<u8>,
        commit: bool,
    },
    ProcessEntry,
    WasiStdout {
        errno: Errno,
    },
}

impl Input {
    pub fn entry_length(&self) -> (Role, Option<usize>) {
        match *self {
            Self::Add { .. } => (Role::Add, None),
            Self::Copy { len, .. } => (Role::Copy, Some(len)),
            Self::Custom { entry, len, .. } => (entry, Some(len)),
            Self::Sub { len, .. } => (Role::SubSpan, Some(len)),
            Self::Sub4 { len, .. } => (Role::Sub4Span, Some(len)),
            Self::Avg { len, .. } => (Role::AvgSpan, Some(len)),
            Self::Paeth { len, .. } => (Role::PaethSpan, Some(len)),
            Self::Avg4 { len, .. } => (Role::Avg4Span, Some(len)),
            Self::Paeth4 { len, .. } => (Role::Paeth4Span, Some(len)),
            Self::Png2 { len, .. } => (Role::Png2Span, Some(len)),
            Self::Crc32 { len, .. } => (Role::Crc32Span, Some(len)),
            Self::Crc32Chunk { len, .. } => (Role::Crc32ChunkSpan, Some(len)),
            Self::ZlibStored { len, .. } => (Role::ZlibStoredSpan, Some(len)),
            Self::Zlib2 { len, .. } => (Role::Zlib2Span, Some(len)),
            Self::PngIdat { len, .. } => (Role::PngIdatSpan, Some(len)),
            Self::PngZlib { len, .. } => (Role::PngZlibSpan, Some(len)),
            Self::PngZlib2 { len, .. } => (Role::PngZlib2Span, Some(len)),
            Self::PngZlibSplit { len, .. } => (Role::PngZlibSplitSpan, Some(len)),
            Self::PngZlib3 { len, .. } => (Role::PngZlib3Span, Some(len)),
            Self::PngZlib4 { len, .. } => (Role::PngZlib4Span, Some(len)),
            Self::PngImageZlib { len, .. } => (Role::PngImageZlibSpan, Some(len)),
            Self::PngImageFilter1Zlib { len, .. } => (Role::PngImageFilter1ZlibSpan, Some(len)),
            Self::PngImageFilter3Zlib { len, .. } => (Role::PngImageFilter3ZlibSpan, Some(len)),
            Self::PngImageFilter2Rows2Zlib { len, .. } => {
                (Role::PngImageFilter2Rows2ZlibSpan, Some(len))
            }
            Self::PngImageSubUpRows2Zlib { len, .. } => {
                (Role::PngImageSubUpRows2ZlibSpan, Some(len))
            }
            Self::PngImageSubAvgRows2Zlib { len, .. } => {
                (Role::PngImageSubAvgRows2ZlibSpan, Some(len))
            }
            Self::PngImageUpPaethRows2Zlib { len, .. } => {
                (Role::PngImageUpPaethRows2ZlibSpan, Some(len))
            }
            Self::PngImageSubPaethRows2Zlib { len, .. } => {
                (Role::PngImageSubPaethRows2ZlibSpan, Some(len))
            }
            Self::PngImageUpAvgRows2Zlib { len, .. } => {
                (Role::PngImageUpAvgRows2ZlibSpan, Some(len))
            }
            Self::PngImageAvgPaethRows2Zlib { len, .. } => {
                (Role::PngImageAvgPaethRows2ZlibSpan, Some(len))
            }
            Self::PngImageAvgAvgRows2Zlib { len, .. } => {
                (Role::PngImageAvgAvgRows2ZlibSpan, Some(len))
            }
            Self::PngImageSubSubRows2Zlib { len, .. } => {
                (Role::PngImageSubSubRows2ZlibSpan, Some(len))
            }
            Self::PngImagePaethPaethRows2Zlib { len, .. } => {
                (Role::PngImagePaethPaethRows2ZlibSpan, Some(len))
            }
            Self::PngImageUpSubRows2Zlib { len, .. } => {
                (Role::PngImageUpSubRows2ZlibSpan, Some(len))
            }
            Self::PngImageAvgSubRows2Zlib { len, .. } => {
                (Role::PngImageAvgSubRows2ZlibSpan, Some(len))
            }
            Self::PngImageAvgUpRows2Zlib { len, .. } => {
                (Role::PngImageAvgUpRows2ZlibSpan, Some(len))
            }
            Self::PngImagePaethSubRows2Zlib { len, .. } => {
                (Role::PngImagePaethSubRows2ZlibSpan, Some(len))
            }
            Self::PngImagePaethUpRows2Zlib { len, .. } => {
                (Role::PngImagePaethUpRows2ZlibSpan, Some(len))
            }
            Self::PngImagePaethAvgRows2Zlib { len, .. } => {
                (Role::PngImagePaethAvgRows2ZlibSpan, Some(len))
            }
            Self::Up { len, commit, .. } => (
                if commit { Role::UpCommit } else { Role::UpSpan },
                Some(len),
            ),
            Self::ProcessEntry => (Role::Start, None),
            Self::WasiStdout { .. } => (Role::WasiStart, None),
        }
    }
}

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "decision", deny_unknown_fields)]
pub enum Decision {
    Evidence {
        format: String,
        bitvectors: Vec<Bv>,
        stream_terms: Vec<crate::stream_proof::Term>,
        stream_witnesses: Vec<crate::stream_proof::StreamWitnessBody>,
        steps: Vec<Step>,
    },
    Counterexample {
        obligation: String,
        input: Input,
    },
}

#[derive(Debug, Serialize, Deserialize)]
pub struct ProverResponse {
    #[serde(flatten)]
    pub decision: Decision,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub generator: Option<crate::metrics::Sample>,
}

pub fn check_format(format: &str) -> Answer<()> {
    require(
        format == EVIDENCE_FORMAT,
        format!("unsupported evidence format {format}"),
    )
}

#[derive(Default)]
struct BvInterner {
    table: Vec<Bv>,
    indexes: HashMap<Bv, usize>,
}

impl BvInterner {
    fn intern(&mut self, expression: &Bv) -> usize {
        if let Some(index) = self.indexes.get(expression) {
            return *index;
        }
        let index = self.table.len();
        self.table.push(expression.clone());
        self.indexes.insert(expression.clone(), index);
        index
    }

    fn finish(self) -> Vec<Bv> {
        self.table
    }
}

fn bv_table_entry(table: &[Bv], index: usize) -> Answer<&Bv> {
    table
        .get(index)
        .ok_or_else(|| format!("nonlinear bitvector table reference {index} is outside the table"))
}

/// Validate the canonical proof/request table discipline independently of any
/// particular claim. Entries are structural DAGs (already validated by `Bv`
/// deserialization), are unique, are all used, and occur in first-use order.
/// The last two rules make table permutation or reference renumbering a
/// different, rejected encoding rather than an equivalent alternative.
fn validate_bv_table(bitvectors: &[Bv], references: impl Iterator<Item = usize>) -> Answer<()> {
    let mut unique = HashSet::new();
    for expression in bitvectors {
        require(
            unique.insert(expression),
            "duplicate nonlinear bitvector table entry",
        )?;
    }

    let mut seen = HashSet::new();
    let mut first_use = Vec::new();
    for reference in references {
        require(
            reference < bitvectors.len(),
            format!("nonlinear bitvector table reference {reference} is outside the table"),
        )?;
        if seen.insert(reference) {
            first_use.push(reference);
        }
    }
    require(
        first_use.len() == bitvectors.len(),
        "nonlinear bitvector table contains an unused entry",
    )?;
    require(
        first_use.iter().copied().eq(0..bitvectors.len()),
        "noncanonical nonlinear bitvector table ordering",
    )
}

fn validate_canonical_table<T: Eq>(
    table: &[T],
    references: impl Iterator<Item = usize>,
    noun: &str,
) -> Answer<()> {
    for (index, entry) in table.iter().enumerate() {
        require(
            !table[..index].contains(entry),
            format!("duplicate {noun} table entry"),
        )?;
    }
    let mut seen = HashSet::new();
    let mut first_use = Vec::new();
    for reference in references {
        require(
            reference < table.len(),
            format!("{noun} table reference {reference} is outside the table"),
        )?;
        if seen.insert(reference) {
            first_use.push(reference);
        }
    }
    require(
        first_use.len() == table.len(),
        format!("{noun} table contains an unused entry"),
    )?;
    require(
        first_use.iter().copied().eq(0..table.len()),
        format!("noncanonical {noun} table ordering"),
    )
}

fn validate_stream_tables(
    terms: &[crate::stream_proof::Term],
    witnesses: &[crate::stream_proof::StreamWitnessBody],
    references: impl Iterator<Item = usize>,
) -> Answer<()> {
    validate_canonical_table(witnesses, references, "stream witness")?;
    validate_canonical_table(
        terms,
        witnesses
            .iter()
            .flat_map(|body| body.term_references().into_iter()),
        "stream term",
    )
}

fn step_stream_witness_references(steps: &[Step]) -> impl Iterator<Item = usize> + '_ {
    steps.iter().filter_map(|step| match step.rule {
        Rule::CheckedWasmTransition { witness, .. }
        | Rule::CheckedNativeTransition { witness, .. } => Some(witness),
        _ => None,
    })
}

fn step_bv_references(steps: &[Step]) -> impl Iterator<Item = usize> + '_ {
    steps.iter().filter_map(|step| match step.rule {
        Rule::SameBvByte { bitvector, .. } => Some(bitvector),
        _ => None,
    })
}

fn compact_bv_references(obligations: &[CompactObligation]) -> impl Iterator<Item = usize> + '_ {
    obligations
        .iter()
        .flat_map(|obligation| match &obligation.claim {
            CompactClaim::BvByte { actual, expected } => vec![*actual, *expected],
            _ => Vec::new(),
        })
}

fn compact_claim(claim: &Claim, interner: &mut BvInterner) -> CompactClaim {
    match claim {
        Claim::Word { actual, expected } => CompactClaim::Word {
            actual: actual.clone(),
            expected: expected.clone(),
        },
        Claim::Byte { actual, expected } => CompactClaim::Byte {
            actual: actual.clone(),
            expected: expected.clone(),
        },
        Claim::BitByte { actual, expected } => CompactClaim::BitByte {
            actual: actual.clone(),
            expected: expected.clone(),
        },
        Claim::BvByte { actual, expected } => CompactClaim::BvByte {
            actual: interner.intern(actual),
            expected: interner.intern(expected),
        },
        Claim::WasiErrnoCase {
            errno,
            actual,
            expected,
        } => CompactClaim::WasiErrnoCase {
            errno: *errno,
            actual: actual.clone(),
            expected: expected.clone(),
        },
        Claim::VectorDispatch { blocks } => CompactClaim::VectorDispatch { blocks: *blocks },
        Claim::Callee { role } => CompactClaim::Callee { role: *role },
        Claim::Transition { lemma, case } => CompactClaim::Transition {
            lemma: *lemma,
            case: *case,
        },
    }
}

fn expand_claim(claim: &CompactClaim, bitvectors: &[Bv]) -> Answer<Claim> {
    Ok(match claim {
        CompactClaim::Word { actual, expected } => Claim::Word {
            actual: actual.clone(),
            expected: expected.clone(),
        },
        CompactClaim::Byte { actual, expected } => Claim::Byte {
            actual: actual.clone(),
            expected: expected.clone(),
        },
        CompactClaim::BitByte { actual, expected } => Claim::BitByte {
            actual: actual.clone(),
            expected: expected.clone(),
        },
        CompactClaim::BvByte { actual, expected } => {
            let actual = bv_table_entry(bitvectors, *actual)?.clone();
            let expected = bv_table_entry(bitvectors, *expected)?.clone();
            require(
                actual.width() == 8 && expected.width() == 8,
                "bv_byte table reference does not resolve to a width-8 bitvector",
            )?;
            Claim::BvByte { actual, expected }
        }
        CompactClaim::WasiErrnoCase {
            errno,
            actual,
            expected,
        } => Claim::WasiErrnoCase {
            errno: *errno,
            actual: actual.clone(),
            expected: expected.clone(),
        },
        CompactClaim::VectorDispatch { blocks } => Claim::VectorDispatch { blocks: *blocks },
        CompactClaim::Callee { role } => Claim::Callee { role: *role },
        CompactClaim::Transition { lemma, case } => Claim::Transition {
            lemma: *lemma,
            case: *case,
        },
    })
}

fn obligation_positions(obligations: &[Obligation]) -> Answer<HashMap<&str, usize>> {
    let mut positions = HashMap::new();
    for (index, obligation) in obligations.iter().enumerate() {
        require(
            positions.insert(obligation.id.as_str(), index).is_none(),
            format!("duplicate obligation id {}", obligation.id),
        )?;
    }
    Ok(positions)
}

fn validate_wasm_stream_hints(
    obligations: &[Obligation],
    positions: &HashMap<&str, usize>,
    hints: &[crate::stream_proof::WasmTransitionHint],
) -> Answer<Vec<(usize, usize)>> {
    let mut previous = None;
    let mut references = Vec::new();
    for hint in hints {
        let index = *positions.get(hint.obligation.as_str()).ok_or_else(|| {
            format!(
                "stream witness hint names unknown obligation {}",
                hint.obligation
            )
        })?;
        require(
            previous.is_none_or(|prior| prior < index),
            "stream witness hints are not unique in canonical obligation order",
        )?;
        previous = Some(index);
        let obligation = &obligations[index];
        let Claim::Transition { lemma, .. } = obligation.claim else {
            return Err(format!(
                "stream witness hint {} is attached to a non-transition obligation",
                hint.obligation
            ));
        };
        require(
            !matches!(lemma, crate::stream_proof::Lemma::StepRank),
            "rank facts cannot use scalar Wasm path witnesses",
        )?;
        references.push((index, hint.witness));
    }
    Ok(references)
}

fn validate_native_stream_hints(
    obligations: &[Obligation],
    positions: &HashMap<&str, usize>,
    hints: &[crate::stream_proof::NativeTransitionHint],
) -> Answer<Vec<(usize, usize)>> {
    let mut previous = None;
    let mut references = Vec::new();
    for hint in hints {
        let index = *positions.get(hint.obligation.as_str()).ok_or_else(|| {
            format!(
                "native stream witness hint names unknown obligation {}",
                hint.obligation
            )
        })?;
        require(
            previous.is_none_or(|prior| prior < index),
            "native stream witness hints are not unique in canonical obligation order",
        )?;
        previous = Some(index);
        let obligation = &obligations[index];
        let Claim::Transition { lemma, .. } = obligation.claim else {
            return Err(format!(
                "native stream witness hint {} is attached to a non-transition obligation",
                hint.obligation
            ));
        };
        require(
            matches!(
                lemma,
                crate::stream_proof::Lemma::Requirements
                    | crate::stream_proof::Lemma::InitCases
                    | crate::stream_proof::Lemma::ResetEstablishes
                    | crate::stream_proof::Lemma::StepEntry
                    | crate::stream_proof::Lemma::StepExit
                    | crate::stream_proof::Lemma::StepBackedge
            ),
            "only non-rank native transition facts can use native path witnesses",
        )?;
        references.push((index, hint.witness));
    }
    Ok(references)
}

fn validate_stream_hints(
    obligations: &[Obligation],
    hints: &crate::stream_proof::StreamWitnessHints,
) -> Answer<()> {
    let positions = obligation_positions(obligations)?;
    let wasm = validate_wasm_stream_hints(obligations, &positions, &hints.wasm)?;
    let native = validate_native_stream_hints(obligations, &positions, &hints.native)?;
    require(
        !hints.wasm.iter().any(|wasm| {
            hints
                .native
                .iter()
                .any(|native| native.obligation == wasm.obligation)
        }),
        "Wasm and native stream witness hints cannot name the same obligation",
    )?;
    let mut ordered = wasm.clone();
    ordered.extend(native.iter().copied());
    ordered.sort_by_key(|(obligation_index, _)| *obligation_index);
    validate_stream_tables(
        &hints.tables.terms,
        &hints.tables.witnesses,
        ordered.iter().map(|(_, witness)| *witness),
    )?;
    for (_, witness) in wasm {
        require(
            matches!(
                hints.tables.witnesses.get(witness),
                Some(crate::stream_proof::StreamWitnessBody::Wasm(_))
            ),
            "Wasm stream witness hint references a non-Wasm witness body",
        )?;
    }
    for (_, witness) in native {
        require(
            matches!(
                hints.tables.witnesses.get(witness),
                Some(crate::stream_proof::StreamWitnessBody::Native(_))
            ),
            "native stream witness hint references a non-native witness body",
        )?;
    }
    Ok(())
}

impl ProverRequest {
    /// Canonical compact encoding of regenerated obligations. Table indexes
    /// are assigned in first-use order while scanning obligations in their
    /// deterministic proof order, with `actual` before `expected` in a claim.
    pub fn encode(obligations: &[Obligation]) -> Answer<Self> {
        Self::encode_with_stream_hints(obligations, &Default::default())
    }

    /// Canonical compact request encoding. Witness hints remain untrusted input to
    /// the generator and are carried separately rather than being expanded
    /// into, or confused with, the regenerated obligation claims.
    pub fn encode_with_stream_hints(
        obligations: &[Obligation],
        stream_witnesses: &crate::stream_proof::StreamWitnessHints,
    ) -> Answer<Self> {
        validate_stream_hints(obligations, stream_witnesses)?;
        let mut interner = BvInterner::default();
        let obligations = obligations
            .iter()
            .map(|obligation| CompactObligation {
                id: obligation.id.clone(),
                entry: obligation.entry,
                offset: obligation.offset,
                length: obligation.length,
                claim: compact_claim(&obligation.claim, &mut interner),
            })
            .collect();
        Ok(Self {
            schema: PROVER_REQUEST_SCHEMA.into(),
            bitvectors: interner.finish(),
            obligations,
            stream_terms: stream_witnesses.tables.terms.clone(),
            stream_witnesses: stream_witnesses.tables.witnesses.clone(),
            wasm_stream_hints: stream_witnesses.wasm.clone(),
            native_stream_hints: stream_witnesses.native.clone(),
        })
    }

    /// Decode a compact request after validating its schema, canonical table,
    /// and hint linkage. Expansion is deliberately structural: indexes never
    /// participate in equality themselves and are always resolved to exactly
    /// one table DAG.
    pub fn decode_with_witnesses(
        &self,
    ) -> Answer<(Vec<Obligation>, crate::stream_proof::StreamWitnessHints)> {
        require(
            self.schema == PROVER_REQUEST_SCHEMA,
            format!("unsupported proof request schema {}", self.schema),
        )?;
        validate_bv_table(&self.bitvectors, compact_bv_references(&self.obligations))?;
        let obligations: Vec<Obligation> = self
            .obligations
            .iter()
            .map(|obligation| {
                Ok(Obligation {
                    id: obligation.id.clone(),
                    entry: obligation.entry,
                    offset: obligation.offset,
                    length: obligation.length,
                    claim: expand_claim(&obligation.claim, &self.bitvectors)?,
                })
            })
            .collect::<Answer<_>>()?;
        let hints = crate::stream_proof::StreamWitnessHints {
            tables: crate::stream_proof::StreamWitnessTables {
                terms: self.stream_terms.clone(),
                witnesses: self.stream_witnesses.clone(),
            },
            wasm: self.wasm_stream_hints.clone(),
            native: self.native_stream_hints.clone(),
        };
        validate_stream_hints(&obligations, &hints)?;
        Ok((obligations, hints))
    }

    pub fn decode(&self) -> Answer<Vec<Obligation>> {
        Ok(self.decode_with_witnesses()?.0)
    }
}

fn dependency_digest(ids: &[&str]) -> String {
    let encoded = serde_json::to_vec(ids).expect("string serialization cannot fail");
    digest(&[CALLEE_WITNESS_DOMAIN, encoded.as_slice()].concat())
}

fn callee_witness(
    obligations: &[Obligation],
    role: Role,
    length: usize,
    before: usize,
) -> Answer<CalleeWitness> {
    let prefix = format!("{}.length-{length}.", role.name());
    let mut positions = Vec::new();
    for (index, obligation) in obligations.iter().enumerate() {
        if obligation.id.starts_with(&prefix) {
            require(
                obligation.entry == role && obligation.length == Some(length),
                format!(
                    "malformed callee contract namespace member {}",
                    obligation.id
                ),
            )?;
            require(
                index < before,
                format!(
                    "callee contract step {} does not precede its dependent step",
                    obligation.id
                ),
            )?;
            positions.push(index);
        }
    }
    // A zero-length leaf contract is vacuous and can therefore have an empty
    // block; nonempty blocks must be one contiguous range of prior steps.
    require(
        positions.windows(2).all(|pair| pair[1] == pair[0] + 1),
        format!("callee contract steps for {prefix} are not contiguous"),
    )?;
    let ids: Vec<&str> = positions
        .iter()
        .map(|index| obligations[*index].id.as_str())
        .collect();
    Ok(CalleeWitness {
        role,
        length,
        prefix,
        count: ids.len(),
        digest: dependency_digest(&ids),
    })
}

fn check_callee_witness(
    obligations: &[Obligation],
    index: usize,
    role: Role,
    length: Option<usize>,
    witness: &CalleeWitness,
) -> Answer<()> {
    let length = length.ok_or("callee obligation length missing")?;
    require(
        witness.role == role && witness.length == length,
        format!("callee witness header does not match {role:?} length {length}"),
    )?;
    let expected = callee_witness(obligations, role, length, index)?;
    require(
        witness == &expected,
        format!("invalid compact callee-contract witness for {role:?} length {length}"),
    )
}

fn validate_dependencies(steps: &[Step]) -> Answer<()> {
    let mut positions = HashMap::new();
    for (index, step) in steps.iter().enumerate() {
        require(
            positions.insert(step.obligation.as_str(), index).is_none(),
            format!("duplicate proof step id {}", step.obligation),
        )?;
    }
    for step in steps {
        let mut unique = HashSet::new();
        for dependency in &step.depends_on {
            require(
                unique.insert(dependency.as_str()),
                format!("duplicate dependency {dependency} in {}", step.obligation),
            )?;
            require(
                dependency != &step.obligation,
                format!("proof step {} depends on itself", step.obligation),
            )?;
            require(
                positions.contains_key(dependency.as_str()),
                format!(
                    "proof step {} has unknown dependency {dependency}",
                    step.obligation
                ),
            )?;
        }
    }

    // Detect cycles before imposing the stricter ordered-proof requirement.
    // Edges point from a dependency to the step that depends on it.
    let mut outgoing = vec![Vec::new(); steps.len()];
    let mut incoming = vec![0usize; steps.len()];
    for (index, step) in steps.iter().enumerate() {
        for dependency in &step.depends_on {
            let dependency_index = positions[dependency.as_str()];
            outgoing[dependency_index].push(index);
            incoming[index] += 1;
        }
    }
    let mut ready: VecDeque<usize> = incoming
        .iter()
        .enumerate()
        .filter_map(|(index, count)| (*count == 0).then_some(index))
        .collect();
    let mut visited = 0;
    while let Some(index) = ready.pop_front() {
        visited += 1;
        for dependent in &outgoing[index] {
            incoming[*dependent] -= 1;
            if incoming[*dependent] == 0 {
                ready.push_back(*dependent);
            }
        }
    }
    require(visited == steps.len(), "proof dependencies contain a cycle")?;

    for (index, step) in steps.iter().enumerate() {
        for dependency in &step.depends_on {
            require(
                positions[dependency.as_str()] < index,
                format!(
                    "proof dependency {dependency} does not precede {}",
                    step.obligation
                ),
            )?;
        }
    }
    Ok(())
}

fn bv_differs(actual: &Bv, expected: &Bv, banks: &[Vec<u8>; 3]) -> bool {
    let [source, previous, prior_output] = banks;
    actual.eval(source, previous, prior_output) != expected.eval(source, previous, prior_output)
}

/// Deterministically search a small input space for a replayable nonlinear
/// bitvector counterexample. This search is only refutation evidence: the
/// verifier never uses success or failure of the search as an equality rule.
fn bv_input(
    role: Role,
    len: usize,
    source: Vec<u8>,
    previous: Vec<u8>,
    prior_output: Vec<u8>,
) -> Answer<Input> {
    if let Role::Custom(_) = role {
        return Ok(Input::Custom {
            entry: role,
            len,
            source,
            previous,
            prior_output,
        });
    }
    match role {
        Role::AvgSpan => Ok(Input::Avg {
            len,
            source,
            previous,
            prior_output,
        }),
        Role::PaethSpan => Ok(Input::Paeth {
            len,
            source,
            previous,
            prior_output,
        }),
        Role::Avg4Span => Ok(Input::Avg4 {
            len,
            source,
            previous,
            prior_output,
        }),
        Role::Paeth4Span => Ok(Input::Paeth4 {
            len,
            source,
            previous,
            prior_output,
        }),
        Role::Png2Span => Ok(Input::Png2 {
            len,
            source,
            prior_output,
        }),
        Role::ZlibStoredSpan => Ok(Input::ZlibStored {
            len,
            source,
            prior_output,
        }),
        Role::Zlib2Span => Ok(Input::Zlib2 {
            len,
            source,
            prior_output,
        }),
        Role::PngIdatSpan => Ok(Input::PngIdat {
            len,
            source,
            prior_output,
        }),
        Role::PngZlibSpan => Ok(Input::PngZlib {
            len,
            source,
            prior_output,
        }),
        Role::PngZlib2Span => Ok(Input::PngZlib2 {
            len,
            source,
            prior_output,
        }),
        Role::PngZlibSplitSpan => Ok(Input::PngZlibSplit {
            len,
            source,
            prior_output,
        }),
        Role::PngZlib3Span => Ok(Input::PngZlib3 {
            len,
            source,
            prior_output,
        }),
        Role::PngZlib4Span => Ok(Input::PngZlib4 {
            len,
            source,
            prior_output,
        }),
        Role::PngImageZlibSpan => Ok(Input::PngImageZlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImageFilter1ZlibSpan => Ok(Input::PngImageFilter1Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImageFilter3ZlibSpan => Ok(Input::PngImageFilter3Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImageFilter2Rows2ZlibSpan => Ok(Input::PngImageFilter2Rows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImageSubUpRows2ZlibSpan => Ok(Input::PngImageSubUpRows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImageSubAvgRows2ZlibSpan => Ok(Input::PngImageSubAvgRows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImageUpPaethRows2ZlibSpan => Ok(Input::PngImageUpPaethRows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImageSubPaethRows2ZlibSpan => Ok(Input::PngImageSubPaethRows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImageUpAvgRows2ZlibSpan => Ok(Input::PngImageUpAvgRows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImageAvgPaethRows2ZlibSpan => Ok(Input::PngImageAvgPaethRows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImageAvgAvgRows2ZlibSpan => Ok(Input::PngImageAvgAvgRows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImageSubSubRows2ZlibSpan => Ok(Input::PngImageSubSubRows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImagePaethPaethRows2ZlibSpan => Ok(Input::PngImagePaethPaethRows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImageUpSubRows2ZlibSpan => Ok(Input::PngImageUpSubRows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImageAvgSubRows2ZlibSpan => Ok(Input::PngImageAvgSubRows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImageAvgUpRows2ZlibSpan => Ok(Input::PngImageAvgUpRows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImagePaethSubRows2ZlibSpan => Ok(Input::PngImagePaethSubRows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImagePaethUpRows2ZlibSpan => Ok(Input::PngImagePaethUpRows2Zlib {
            len,
            source,
            prior_output,
        }),
        Role::PngImagePaethAvgRows2ZlibSpan => Ok(Input::PngImagePaethAvgRows2Zlib {
            len,
            source,
            prior_output,
        }),
        _ => Err("unexpected nonlinear bitvector contract".into()),
    }
}

fn zlib_valid_source(len: usize, payload: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - ZLIB_STORED_MIN_LEN;
    let mut source = vec![0; CAP];
    source[..7].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    let mut a = 1usize;
    let mut b = 0usize;
    for index in 0..n {
        let byte = payload(index);
        source[7 + index] = byte;
        a += usize::from(byte);
        b += a;
    }
    source[7 + n..11 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    source
}

fn zlib2_valid_source(len: usize, payload: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - ZLIB2_MIN_LEN;
    let mut source = vec![0; CAP];
    source[..7].copy_from_slice(&[0x78, 1, 0, 8, 0, 0xf7, 0xff]);
    source[15..20].copy_from_slice(&[1, n as u8, 0, 0xff - n as u8, 0xff]);
    let mut a = 1usize;
    let mut b = 0usize;
    for index in 0..8 + n {
        let byte = payload(index);
        let at = if index < 8 { 7 + index } else { 20 + index - 8 };
        source[at] = byte;
        a += usize::from(byte);
        b += a;
    }
    source[20 + n..24 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    source
}

fn png_idat_valid_source(len: usize, payload: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_IDAT_MIN_LEN;
    let mut source = vec![0; CAP];
    source[..4].copy_from_slice(&[0, 0, 0, n as u8]);
    source[4..8].copy_from_slice(b"IDAT");
    for index in 0..n {
        source[8 + index] = payload(index);
    }
    let mut crc = 0xffff_ffffu32;
    for byte in &source[4..8 + n] {
        crc ^= u32::from(*byte);
        for _ in 0..8 {
            let mask = 0u32.wrapping_sub(crc & 1);
            crc = (crc >> 1) ^ (0xedb8_8320 & mask);
        }
    }
    crc ^= 0xffff_ffff;
    source[8 + n..12 + n].copy_from_slice(&crc.to_be_bytes());
    source
}

fn png_zlib_valid_source(len: usize, payload: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_ZLIB_MIN_LEN;
    let stream_len = 11 + n;
    let mut source = vec![0; CAP];
    source[..4].copy_from_slice(&[0, 0, 0, stream_len as u8]);
    source[4..8].copy_from_slice(b"IDAT");
    source[8..15].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    let mut a = 1usize;
    let mut b = 0usize;
    for index in 0..n {
        let byte = payload(index);
        source[15 + index] = byte;
        a += usize::from(byte);
        b += a;
    }
    source[15 + n..19 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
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
    source
}

fn png_zlib2_valid_source(len: usize, payload: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_ZLIB2_MIN_LEN;
    let stream_len = 24 + n;
    let mut source = vec![0; CAP];
    source[..4].copy_from_slice(&[0, 0, 0, stream_len as u8]);
    source[4..8].copy_from_slice(b"IDAT");
    source[8..15].copy_from_slice(&[0x78, 1, 0, 8, 0, 0xf7, 0xff]);
    source[23..28].copy_from_slice(&[1, n as u8, 0, 0xff - n as u8, 0xff]);
    let mut a = 1usize;
    let mut b = 0usize;
    for index in 0..8 + n {
        let byte = payload(index);
        let at = if index < 8 {
            15 + index
        } else {
            28 + index - 8
        };
        source[at] = byte;
        a += usize::from(byte);
        b += a;
    }
    source[28 + n..32 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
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
    source
}

fn png_zlib_split_valid_source(len: usize, payload: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_ZLIB_SPLIT_MIN_LEN + 1;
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
    source[..4].copy_from_slice(&[0, 0, 0, 8]);
    source[4..8].copy_from_slice(b"IDAT");
    source[8..15].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[20..24].copy_from_slice(&[0, 0, 0, (3 + n) as u8]);
    source[24..28].copy_from_slice(b"IDAT");
    let (mut a, mut b) = (1usize, 0usize);
    for index in 0..n {
        let byte = payload(index);
        source[if index == 0 { 15 } else { 27 + index }] = byte;
        a += usize::from(byte);
        b += a;
    }
    for (offset, byte) in [
        (0, (b >> 8) as u8),
        (1, b as u8),
        (2, (a >> 8) as u8),
        (3, a as u8),
    ] {
        source[27 + n + offset] = byte;
    }
    let first_crc = crc32(&source[4..16]);
    source[16..20].copy_from_slice(&first_crc.to_be_bytes());
    let second_crc = crc32(&source[24..31 + n]);
    source[31 + n..35 + n].copy_from_slice(&second_crc.to_be_bytes());
    source
}

fn png_zlib3_valid_source(len: usize, payload: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_ZLIB3_MIN_LEN;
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
    source[8..15].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[19..23].copy_from_slice(&[0, 0, 0, n as u8]);
    source[23..27].copy_from_slice(b"IDAT");
    let (mut a, mut b) = (1usize, 0usize);
    for index in 0..n {
        let byte = payload(index);
        source[27 + index] = byte;
        a += usize::from(byte);
        b += a;
    }
    source[31 + n..35 + n].copy_from_slice(&[0, 0, 0, 4]);
    source[35 + n..39 + n].copy_from_slice(b"IDAT");
    source[39 + n..43 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let first_crc = crc32(&source[4..15]);
    source[15..19].copy_from_slice(&first_crc.to_be_bytes());
    let second_crc = crc32(&source[23..27 + n]);
    source[27 + n..31 + n].copy_from_slice(&second_crc.to_be_bytes());
    let third_crc = crc32(&source[35 + n..43 + n]);
    source[43 + n..47 + n].copy_from_slice(&third_crc.to_be_bytes());
    source
}

fn png_image_zlib_valid_source(len: usize, pixel: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_IMAGE_ZLIB_MIN_LEN + 2;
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
    source[16..29].copy_from_slice(&[0, 0, 0, (n - 1) as u8, 0, 0, 0, 1, 8, 0, 0, 0, 0]);
    let ihdr_crc = crc32(&source[12..29]);
    source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
    source[33..37].copy_from_slice(&[0, 0, 0, (11 + n) as u8]);
    source[37..41].copy_from_slice(b"IDAT");
    source[41..48].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[48] = 0;
    let (mut a, mut b) = (1usize, 0usize);
    a += usize::from(source[48]);
    b += a;
    for index in 0..n - 1 {
        let byte = pixel(index);
        source[49 + index] = byte;
        a += usize::from(byte);
        b += a;
    }
    source[48 + n..52 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let idat_crc = crc32(&source[37..52 + n]);
    source[52 + n..56 + n].copy_from_slice(&idat_crc.to_be_bytes());
    source
}

fn png_image_filter1_zlib_valid_source(len: usize, pixel: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_IMAGE_FILTER1_ZLIB_MIN_LEN + 2;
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
    source[16..29].copy_from_slice(&[0, 0, 0, (n - 1) as u8, 0, 0, 0, 1, 8, 0, 0, 0, 0]);
    let ihdr_crc = crc32(&source[12..29]);
    source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
    source[33..37].copy_from_slice(&[0, 0, 0, (11 + n) as u8]);
    source[37..41].copy_from_slice(b"IDAT");
    source[41..48].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[48] = 1;
    let (mut a, mut b) = (1usize, 0usize);
    a += usize::from(source[48]);
    b += a;
    let mut left = 0u8;
    for index in 0..n - 1 {
        let reconstructed = pixel(index);
        let residual = reconstructed.wrapping_sub(left);
        source[49 + index] = residual;
        left = reconstructed;
        a += usize::from(residual);
        b += a;
    }
    source[48 + n..52 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let idat_crc = crc32(&source[37..52 + n]);
    source[52 + n..56 + n].copy_from_slice(&idat_crc.to_be_bytes());
    source
}

fn png_image_filter3_zlib_valid_source(len: usize, pixel: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_IMAGE_FILTER3_ZLIB_MIN_LEN + 2;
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
    source[16..29].copy_from_slice(&[0, 0, 0, (n - 1) as u8, 0, 0, 0, 1, 8, 0, 0, 0, 0]);
    let ihdr_crc = crc32(&source[12..29]);
    source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
    source[33..37].copy_from_slice(&[0, 0, 0, (11 + n) as u8]);
    source[37..41].copy_from_slice(b"IDAT");
    source[41..48].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[48] = 3;
    let (mut a, mut b) = (1usize, 0usize);
    a += usize::from(source[48]);
    b += a;
    let mut left = 0u8;
    for index in 0..n - 1 {
        let reconstructed = pixel(index);
        let residual = reconstructed.wrapping_sub(left / 2);
        source[49 + index] = residual;
        left = reconstructed;
        a += usize::from(residual);
        b += a;
    }
    source[48 + n..52 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let idat_crc = crc32(&source[37..52 + n]);
    source[52 + n..56 + n].copy_from_slice(&idat_crc.to_be_bytes());
    source
}

fn png_image_filter2_rows2_zlib_valid_source(len: usize, pixel: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_IMAGE_FILTER2_ROWS2_ZLIB_MIN_LEN + 4;
    let width = (n - 2) / 2;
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
    let mut scanline = vec![2u8];
    for index in 0..width {
        scanline.push(pixel(index));
    }
    scanline.push(2);
    for index in 0..width {
        scanline.push(pixel(width + index).wrapping_sub(pixel(index)));
    }
    while scanline.len() < n {
        scanline.push(0);
    }
    let mut source = vec![0; CAP];
    source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
    source[8..12].copy_from_slice(&[0, 0, 0, 13]);
    source[12..16].copy_from_slice(b"IHDR");
    source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
    let ihdr_crc = crc32(&source[12..29]);
    source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
    source[33..37].copy_from_slice(&[0, 0, 0, (11 + n) as u8]);
    source[37..41].copy_from_slice(b"IDAT");
    source[41..48].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[48..48 + n].copy_from_slice(&scanline);
    let (mut a, mut b) = (1usize, 0usize);
    for byte in &scanline {
        a += usize::from(*byte);
        b += a;
    }
    source[48 + n..52 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let idat_crc = crc32(&source[37..52 + n]);
    source[52 + n..56 + n].copy_from_slice(&idat_crc.to_be_bytes());
    source
}

fn png_image_sub_up_rows2_zlib_valid_source(len: usize, pixel: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_IMAGE_SUB_UP_ROWS2_ZLIB_MIN_LEN + 4;
    let width = (n - 2) / 2;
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
    let mut scanline = vec![1u8];
    scanline.push(pixel(0));
    for index in 1..width {
        scanline.push(pixel(index).wrapping_sub(pixel(index - 1)));
    }
    scanline.push(2);
    for index in 0..width {
        scanline.push(pixel(width + index).wrapping_sub(pixel(index)));
    }
    while scanline.len() < n {
        scanline.push(0);
    }
    let mut source = vec![0; CAP];
    source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
    source[8..12].copy_from_slice(&[0, 0, 0, 13]);
    source[12..16].copy_from_slice(b"IHDR");
    source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
    let ihdr_crc = crc32(&source[12..29]);
    source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
    source[33..37].copy_from_slice(&[0, 0, 0, (11 + n) as u8]);
    source[37..41].copy_from_slice(b"IDAT");
    source[41..48].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[48..48 + n].copy_from_slice(&scanline);
    let (mut a, mut b) = (1usize, 0usize);
    for byte in &scanline {
        a += usize::from(*byte);
        b += a;
    }
    source[48 + n..52 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let idat_crc = crc32(&source[37..52 + n]);
    source[52 + n..56 + n].copy_from_slice(&idat_crc.to_be_bytes());
    source
}

fn png_image_sub_avg_rows2_zlib_valid_source(len: usize, pixel: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_MIN_LEN + 4;
    let width = (n - 2) / 2;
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
    let mut scanline = vec![1u8];
    scanline.push(pixel(0));
    for index in 1..width {
        scanline.push(pixel(index).wrapping_sub(pixel(index - 1)));
    }
    scanline.push(3);
    let mut left = 0u8;
    for index in 0..width {
        let predictor = ((u16::from(left) + u16::from(pixel(index))) / 2) as u8;
        scanline.push(pixel(width + index).wrapping_sub(predictor));
        left = pixel(width + index);
    }
    while scanline.len() < n {
        scanline.push(0);
    }
    let mut source = vec![0; CAP];
    source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
    source[8..12].copy_from_slice(&[0, 0, 0, 13]);
    source[12..16].copy_from_slice(b"IHDR");
    source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
    let ihdr_crc = crc32(&source[12..29]);
    source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
    source[33..37].copy_from_slice(&[0, 0, 0, (11 + n) as u8]);
    source[37..41].copy_from_slice(b"IDAT");
    source[41..48].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[48..48 + n].copy_from_slice(&scanline);
    let (mut a, mut b) = (1usize, 0usize);
    for byte in &scanline {
        a += usize::from(*byte);
        b += a;
    }
    source[48 + n..52 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let idat_crc = crc32(&source[37..52 + n]);
    source[52 + n..56 + n].copy_from_slice(&idat_crc.to_be_bytes());
    source
}

fn png_image_up_avg_rows2_zlib_valid_source(len: usize, pixel: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_IMAGE_UP_AVG_ROWS2_ZLIB_MIN_LEN + 4;
    let width = (n - 2) / 2;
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
    let mut scanline = vec![2u8];
    for index in 0..width {
        scanline.push(pixel(index));
    }
    scanline.push(3);
    let mut left = 0u8;
    for index in 0..width {
        let predictor = ((u16::from(left) + u16::from(pixel(index))) / 2) as u8;
        scanline.push(pixel(width + index).wrapping_sub(predictor));
        left = pixel(width + index);
    }
    while scanline.len() < n {
        scanline.push(0);
    }
    let mut source = vec![0; CAP];
    source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
    source[8..12].copy_from_slice(&[0, 0, 0, 13]);
    source[12..16].copy_from_slice(b"IHDR");
    source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
    let ihdr_crc = crc32(&source[12..29]);
    source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
    source[33..37].copy_from_slice(&[0, 0, 0, (11 + n) as u8]);
    source[37..41].copy_from_slice(b"IDAT");
    source[41..48].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[48..48 + n].copy_from_slice(&scanline);
    let (mut a, mut b) = (1usize, 0usize);
    for byte in &scanline {
        a += usize::from(*byte);
        b += a;
    }
    source[48 + n..52 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let idat_crc = crc32(&source[37..52 + n]);
    source[52 + n..56 + n].copy_from_slice(&idat_crc.to_be_bytes());
    source
}

fn png_image_sub_sub_rows2_zlib_valid_source(len: usize, pixel: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_MIN_LEN + 4;
    let width = (n - 2) / 2;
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
    let mut scanline = vec![1u8];
    scanline.push(pixel(0));
    for index in 1..width {
        scanline.push(pixel(index).wrapping_sub(pixel(index - 1)));
    }
    scanline.push(1);
    scanline.push(pixel(width));
    for index in 1..width {
        scanline.push(pixel(width + index).wrapping_sub(pixel(width + index - 1)));
    }
    while scanline.len() < n {
        scanline.push(0);
    }
    let mut source = vec![0; CAP];
    source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
    source[8..12].copy_from_slice(&[0, 0, 0, 13]);
    source[12..16].copy_from_slice(b"IHDR");
    source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
    let ihdr_crc = crc32(&source[12..29]);
    source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
    source[33..37].copy_from_slice(&[0, 0, 0, (11 + n) as u8]);
    source[37..41].copy_from_slice(b"IDAT");
    source[41..48].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[48..48 + n].copy_from_slice(&scanline);
    let (mut a, mut b) = (1usize, 0usize);
    for byte in &scanline {
        a += usize::from(*byte);
        b += a;
    }
    source[48 + n..52 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let idat_crc = crc32(&source[37..52 + n]);
    source[52 + n..56 + n].copy_from_slice(&idat_crc.to_be_bytes());
    source
}

fn png_image_avg_avg_rows2_zlib_valid_source(len: usize, pixel: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_MIN_LEN + 4;
    let width = (n - 2) / 2;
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
    let mut scanline = vec![3u8];
    scanline.push(pixel(0));
    for index in 1..width {
        scanline.push(pixel(index).wrapping_sub(pixel(index - 1) / 2));
    }
    scanline.push(3);
    let mut left = 0u8;
    for index in 0..width {
        let predictor = ((u16::from(left) + u16::from(pixel(index))) / 2) as u8;
        scanline.push(pixel(width + index).wrapping_sub(predictor));
        left = pixel(width + index);
    }
    while scanline.len() < n {
        scanline.push(0);
    }
    let mut source = vec![0; CAP];
    source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
    source[8..12].copy_from_slice(&[0, 0, 0, 13]);
    source[12..16].copy_from_slice(b"IHDR");
    source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
    let ihdr_crc = crc32(&source[12..29]);
    source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
    source[33..37].copy_from_slice(&[0, 0, 0, (11 + n) as u8]);
    source[37..41].copy_from_slice(b"IDAT");
    source[41..48].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[48..48 + n].copy_from_slice(&scanline);
    let (mut a, mut b) = (1usize, 0usize);
    for byte in &scanline {
        a += usize::from(*byte);
        b += a;
    }
    source[48 + n..52 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let idat_crc = crc32(&source[37..52 + n]);
    source[52 + n..56 + n].copy_from_slice(&idat_crc.to_be_bytes());
    source
}

fn png_image_avg_paeth_rows2_zlib_valid_source(len: usize, pixel: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_MIN_LEN + 4;
    let width = (n - 2) / 2;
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
    let mut scanline = vec![3u8];
    scanline.push(pixel(0));
    for index in 1..width {
        scanline.push(pixel(index).wrapping_sub(pixel(index - 1) / 2));
    }
    scanline.push(4);
    let mut left = 0u8;
    for index in 0..width {
        let a = i32::from(left);
        let b = i32::from(pixel(index));
        let c = if index == 0 {
            0
        } else {
            i32::from(pixel(index - 1))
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
        scanline.push(pixel(width + index).wrapping_sub(predictor as u8));
        left = pixel(width + index);
    }
    while scanline.len() < n {
        scanline.push(0);
    }
    let mut source = vec![0; CAP];
    source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
    source[8..12].copy_from_slice(&[0, 0, 0, 13]);
    source[12..16].copy_from_slice(b"IHDR");
    source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
    let ihdr_crc = crc32(&source[12..29]);
    source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
    source[33..37].copy_from_slice(&[0, 0, 0, (11 + n) as u8]);
    source[37..41].copy_from_slice(b"IDAT");
    source[41..48].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[48..48 + n].copy_from_slice(&scanline);
    let (mut a, mut b) = (1usize, 0usize);
    for byte in &scanline {
        a += usize::from(*byte);
        b += a;
    }
    source[48 + n..52 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let idat_crc = crc32(&source[37..52 + n]);
    source[52 + n..56 + n].copy_from_slice(&idat_crc.to_be_bytes());
    source
}

fn png_image_reverse_rows2_zlib_valid_source(
    len: usize,
    row0_type: u8,
    row1_type: u8,
    pixel: impl Fn(usize) -> u8,
) -> Vec<u8> {
    let n = len - PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_MIN_LEN + 4;
    let width = (n - 2) / 2;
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
    let encode_row = |filter: u8, offset: usize, above_offset: Option<usize>| {
        let mut encoded = Vec::with_capacity(width);
        for index in 0..width {
            let left = if index == 0 {
                0
            } else {
                pixel(offset + index - 1)
            };
            let up = above_offset.map_or(0, |base| pixel(base + index));
            let upleft = above_offset.map_or(0, |base| {
                if index == 0 {
                    0
                } else {
                    pixel(base + index - 1)
                }
            });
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
            encoded.push(pixel(offset + index).wrapping_sub(predictor));
        }
        encoded
    };
    let mut scanline = vec![row0_type];
    scanline.extend(encode_row(row0_type, 0, None));
    scanline.push(row1_type);
    scanline.extend(encode_row(row1_type, width, Some(0)));
    while scanline.len() < n {
        scanline.push(0);
    }
    let mut source = vec![0; CAP];
    source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
    source[8..12].copy_from_slice(&[0, 0, 0, 13]);
    source[12..16].copy_from_slice(b"IHDR");
    source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
    let ihdr_crc = crc32(&source[12..29]);
    source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
    source[33..37].copy_from_slice(&[0, 0, 0, (11 + n) as u8]);
    source[37..41].copy_from_slice(b"IDAT");
    source[41..48].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[48..48 + n].copy_from_slice(&scanline);
    let (mut a, mut b) = (1usize, 0usize);
    for byte in &scanline {
        a += usize::from(*byte);
        b += a;
    }
    source[48 + n..52 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let idat_crc = crc32(&source[37..52 + n]);
    source[52 + n..56 + n].copy_from_slice(&idat_crc.to_be_bytes());
    source
}

fn png_image_paeth_paeth_rows2_zlib_valid_source(
    len: usize,
    pixel: impl Fn(usize) -> u8,
) -> Vec<u8> {
    let n = len - PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_MIN_LEN + 4;
    let width = (n - 2) / 2;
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
    let mut scanline = vec![4u8];
    scanline.push(pixel(0));
    for index in 1..width {
        scanline.push(pixel(index).wrapping_sub(pixel(index - 1)));
    }
    scanline.push(4);
    let mut left = 0u8;
    for index in 0..width {
        let a = i32::from(left);
        let b = i32::from(pixel(index));
        let c = if index == 0 {
            0
        } else {
            i32::from(pixel(index - 1))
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
        scanline.push(pixel(width + index).wrapping_sub(predictor as u8));
        left = pixel(width + index);
    }
    while scanline.len() < n {
        scanline.push(0);
    }
    let mut source = vec![0; CAP];
    source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
    source[8..12].copy_from_slice(&[0, 0, 0, 13]);
    source[12..16].copy_from_slice(b"IHDR");
    source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
    let ihdr_crc = crc32(&source[12..29]);
    source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
    source[33..37].copy_from_slice(&[0, 0, 0, (11 + n) as u8]);
    source[37..41].copy_from_slice(b"IDAT");
    source[41..48].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[48..48 + n].copy_from_slice(&scanline);
    let (mut a, mut b) = (1usize, 0usize);
    for byte in &scanline {
        a += usize::from(*byte);
        b += a;
    }
    source[48 + n..52 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let idat_crc = crc32(&source[37..52 + n]);
    source[52 + n..56 + n].copy_from_slice(&idat_crc.to_be_bytes());
    source
}

fn png_image_sub_paeth_rows2_zlib_valid_source(len: usize, pixel: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_MIN_LEN + 4;
    let width = (n - 2) / 2;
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
    let mut scanline = vec![1u8];
    scanline.push(pixel(0));
    for index in 1..width {
        scanline.push(pixel(index).wrapping_sub(pixel(index - 1)));
    }
    scanline.push(4);
    let mut left = 0u8;
    for index in 0..width {
        let a = i32::from(left);
        let b = i32::from(pixel(index));
        let c = if index == 0 {
            0
        } else {
            i32::from(pixel(index - 1))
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
        scanline.push(pixel(width + index).wrapping_sub(predictor as u8));
        left = pixel(width + index);
    }
    while scanline.len() < n {
        scanline.push(0);
    }
    let mut source = vec![0; CAP];
    source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
    source[8..12].copy_from_slice(&[0, 0, 0, 13]);
    source[12..16].copy_from_slice(b"IHDR");
    source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
    let ihdr_crc = crc32(&source[12..29]);
    source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
    source[33..37].copy_from_slice(&[0, 0, 0, (11 + n) as u8]);
    source[37..41].copy_from_slice(b"IDAT");
    source[41..48].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[48..48 + n].copy_from_slice(&scanline);
    let (mut a, mut b) = (1usize, 0usize);
    for byte in &scanline {
        a += usize::from(*byte);
        b += a;
    }
    source[48 + n..52 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let idat_crc = crc32(&source[37..52 + n]);
    source[52 + n..56 + n].copy_from_slice(&idat_crc.to_be_bytes());
    source
}

fn png_image_up_paeth_rows2_zlib_valid_source(len: usize, pixel: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_MIN_LEN + 4;
    let width = (n - 2) / 2;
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
    let mut scanline = vec![2u8];
    for index in 0..width {
        scanline.push(pixel(index));
    }
    scanline.push(4);
    let mut left = 0u8;
    for index in 0..width {
        let a = i32::from(left);
        let b = i32::from(pixel(index));
        let c = if index == 0 {
            0
        } else {
            i32::from(pixel(index - 1))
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
        scanline.push(pixel(width + index).wrapping_sub(predictor as u8));
        left = pixel(width + index);
    }
    while scanline.len() < n {
        scanline.push(0);
    }
    let mut source = vec![0; CAP];
    source[..8].copy_from_slice(&[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
    source[8..12].copy_from_slice(&[0, 0, 0, 13]);
    source[12..16].copy_from_slice(b"IHDR");
    source[16..29].copy_from_slice(&[0, 0, 0, width as u8, 0, 0, 0, 2, 8, 0, 0, 0, 0]);
    let ihdr_crc = crc32(&source[12..29]);
    source[29..33].copy_from_slice(&ihdr_crc.to_be_bytes());
    source[33..37].copy_from_slice(&[0, 0, 0, (11 + n) as u8]);
    source[37..41].copy_from_slice(b"IDAT");
    source[41..48].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    source[48..48 + n].copy_from_slice(&scanline);
    let (mut a, mut b) = (1usize, 0usize);
    for byte in &scanline {
        a += usize::from(*byte);
        b += a;
    }
    source[48 + n..52 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let idat_crc = crc32(&source[37..52 + n]);
    source[52 + n..56 + n].copy_from_slice(&idat_crc.to_be_bytes());
    source
}

fn png_zlib4_valid_source(len: usize, payload: impl Fn(usize) -> u8) -> Vec<u8> {
    let n = len - PNG_ZLIB4_MIN_LEN + 1;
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
    source[8..15].copy_from_slice(&[0x78, 1, 1, n as u8, 0, 0xff - n as u8, 0xff]);
    let first_crc = crc32(&source[4..15]);
    source[15..19].copy_from_slice(&first_crc.to_be_bytes());
    source[19..23].copy_from_slice(&[0, 0, 0, 1]);
    source[23..27].copy_from_slice(b"IDAT");
    source[27] = payload(0);
    let second_crc = crc32(&source[23..28]);
    source[28..32].copy_from_slice(&second_crc.to_be_bytes());
    source[32..36].copy_from_slice(&[0, 0, 0, (n - 1) as u8]);
    source[36..40].copy_from_slice(b"IDAT");
    let (mut a, mut b) = (1usize, 0usize);
    a += usize::from(source[27]);
    b += a;
    for index in 0..n - 1 {
        let byte = payload(index + 1);
        source[40 + index] = byte;
        a += usize::from(byte);
        b += a;
    }
    let third_crc = crc32(&source[36..39 + n]);
    source[39 + n..43 + n].copy_from_slice(&third_crc.to_be_bytes());
    source[43 + n..47 + n].copy_from_slice(&[0, 0, 0, 4]);
    source[47 + n..51 + n].copy_from_slice(b"IDAT");
    source[51 + n..55 + n].copy_from_slice(&[(b >> 8) as u8, b as u8, (a >> 8) as u8, a as u8]);
    let fourth_crc = crc32(&source[47 + n..55 + n]);
    source[55 + n..59 + n].copy_from_slice(&fourth_crc.to_be_bytes());
    source
}

fn bv_counterexample(role: Role, actual: &Bv, expected: &Bv, len: usize) -> Answer<Input> {
    let atoms: BTreeSet<_> = actual.atoms().chain(expected.atoms()).collect();
    let zero = || -> [Vec<u8>; 3] { std::array::from_fn(|_| vec![0; CAP]) };
    if role.is_zlib_stored() || role.is_png_idat() || role.is_png_zlib_family() {
        // Validation dependencies are conjunctive, so isolated one-hot input
        // bytes almost never expose a validation mutation. Start with exact
        // in-domain well-formed stored blocks (including their Adler bytes),
        // then vary only the payload. These are ordinary model inputs: the
        // contract deliberately specifies both valid and invalid messages.
        let patterns: [fn(usize) -> u8; 4] = [
            |_| 0,
            |_| 255,
            |index| index as u8,
            |index| (index as u8).wrapping_mul(73).wrapping_add(41),
        ];
        for pattern in patterns {
            let valid_source = if role == Role::ZlibStoredSpan {
                zlib_valid_source(len, pattern)
            } else if role == Role::Zlib2Span {
                zlib2_valid_source(len, pattern)
            } else if role == Role::PngIdatSpan {
                png_idat_valid_source(len, pattern)
            } else if role == Role::PngZlibSpan {
                png_zlib_valid_source(len, pattern)
            } else if role == Role::PngZlib2Span {
                png_zlib2_valid_source(len, pattern)
            } else if role == Role::PngZlibSplitSpan {
                png_zlib_split_valid_source(len, pattern)
            } else if role == Role::PngZlib3Span {
                png_zlib3_valid_source(len, pattern)
            } else if role == Role::PngZlib4Span {
                png_zlib4_valid_source(len, pattern)
            } else if role == Role::PngImageZlibSpan {
                png_image_zlib_valid_source(len, pattern)
            } else if role == Role::PngImageFilter1ZlibSpan {
                png_image_filter1_zlib_valid_source(len, pattern)
            } else if role == Role::PngImageFilter3ZlibSpan {
                png_image_filter3_zlib_valid_source(len, pattern)
            } else if role == Role::PngImageFilter2Rows2ZlibSpan {
                png_image_filter2_rows2_zlib_valid_source(len, pattern)
            } else if role == Role::PngImageSubUpRows2ZlibSpan {
                png_image_sub_up_rows2_zlib_valid_source(len, pattern)
            } else if role == Role::PngImageSubAvgRows2ZlibSpan {
                png_image_sub_avg_rows2_zlib_valid_source(len, pattern)
            } else if role == Role::PngImageUpPaethRows2ZlibSpan {
                png_image_up_paeth_rows2_zlib_valid_source(len, pattern)
            } else if role == Role::PngImageSubPaethRows2ZlibSpan {
                png_image_sub_paeth_rows2_zlib_valid_source(len, pattern)
            } else if role == Role::PngImageUpAvgRows2ZlibSpan {
                png_image_up_avg_rows2_zlib_valid_source(len, pattern)
            } else if role == Role::PngImageAvgPaethRows2ZlibSpan {
                png_image_avg_paeth_rows2_zlib_valid_source(len, pattern)
            } else if role == Role::PngImageSubSubRows2ZlibSpan {
                png_image_sub_sub_rows2_zlib_valid_source(len, pattern)
            } else if role == Role::PngImageAvgAvgRows2ZlibSpan {
                png_image_avg_avg_rows2_zlib_valid_source(len, pattern)
            } else if role == Role::PngImagePaethPaethRows2ZlibSpan {
                png_image_paeth_paeth_rows2_zlib_valid_source(len, pattern)
            } else if role == Role::PngImageUpSubRows2ZlibSpan {
                png_image_reverse_rows2_zlib_valid_source(len, 2, 1, pattern)
            } else if role == Role::PngImageAvgSubRows2ZlibSpan {
                png_image_reverse_rows2_zlib_valid_source(len, 3, 1, pattern)
            } else if role == Role::PngImageAvgUpRows2ZlibSpan {
                png_image_reverse_rows2_zlib_valid_source(len, 3, 2, pattern)
            } else if role == Role::PngImagePaethSubRows2ZlibSpan {
                png_image_reverse_rows2_zlib_valid_source(len, 4, 1, pattern)
            } else if role == Role::PngImagePaethUpRows2ZlibSpan {
                png_image_reverse_rows2_zlib_valid_source(len, 4, 2, pattern)
            } else {
                png_image_reverse_rows2_zlib_valid_source(len, 4, 3, pattern)
            };
            let mut trial = zero();
            trial[0] = valid_source.clone();
            if bv_differs(actual, expected, &trial) {
                let [source, previous, prior_output] = trial;
                return bv_input(role, len, source, previous, prior_output);
            }
            // Validation-weakening mutations often agree on every valid
            // message and differ only after a length/type/header/checksum byte
            // is corrupted. Flip each supplied byte without repairing any
            // checksums so those invalid messages are ordinary in-domain
            // counterexample candidates rather than being invisible to search.
            for at in 0..len {
                for bit in [1u8, 128] {
                    let mut corrupted = zero();
                    corrupted[0] = valid_source.clone();
                    corrupted[0][at] ^= bit;
                    if bv_differs(actual, expected, &corrupted) {
                        let [source, previous, prior_output] = corrupted;
                        return bv_input(role, len, source, previous, prior_output);
                    }
                }
            }
        }
    }
    let inputs = zero();
    if bv_differs(actual, expected, &inputs) {
        let [source, previous, prior_output] = inputs;
        return bv_input(role, len, source, previous, prior_output);
    }
    // Distinguishing inputs for constant-corrupting mutations need the
    // constants themselves: a mutated magic byte only differs when the input
    // carries exactly the original or mutated value, which fixed small
    // trial bytes almost never hit.  Harvest every byte-range constant from
    // both bitvectors so the trials cover the comparisons the artifact
    // actually performs.
    let mut trial_bytes: Vec<u8> = vec![1u8, 2, 128, 255];
    for bv in [actual, expected] {
        for byte in bv.byte_constants() {
            if !trial_bytes.contains(&byte) {
                trial_bytes.push(byte);
            }
        }
    }
    for atom in atoms.iter().copied() {
        for byte in trial_bytes.iter().copied() {
            let mut trial = zero();
            let bank = match atom.region {
                Region::Input => 0,
                Region::Output => 2,
                Region::Previous => 1,
                Region::Scratch => continue,
            };
            if atom.index >= CAP {
                continue;
            }
            trial[bank][atom.index] = byte;
            if bv_differs(actual, expected, &trial) {
                let [source, previous, prior_output] = trial;
                return bv_input(role, len, source, previous, prior_output);
            }
        }
    }
    // Bounded deterministic pseudorandom search catches carry-dependent
    // differences that one-hot byte tests can miss. It is deliberately small
    // and incomplete; failure is a generator error/fail-closed outcome.
    // Validation-style proofs compare input bytes against envelope constants
    // or computed checksum lanes: a distinguishing stream must satisfy most of
    // those equalities at once, which random or single-byte trials essentially
    // never construct.  Solve the comparison constraints iteratively instead:
    // assign every compared input byte its companion expression's current
    // value, re-evaluate, and repeat - a few rounds converge onto streams the
    // specification accepts, which is exactly where constant-corrupting
    // mutants diverge.
    let mut guided = zero();
    for byte in guided[0].iter_mut() {
        *byte = 1;
    }
    for _round in 0..64 {
        let mut changed = false;
        if let Some(values) = expected.eval_all(&guided[0], &guided[1], &guided[2]) {
            for (index, companion) in expected.input_comparisons() {
                if index < guided[0].len() {
                    let byte = values[companion] as u8;
                    if guided[0][index] != byte {
                        guided[0][index] = byte;
                        changed = true;
                    }
                }
            }
        }
        if bv_differs(actual, expected, &guided) {
            let [source, previous, prior_output] = guided;
            return bv_input(role, len, source, previous, prior_output);
        }
        if !changed {
            break;
        }
    }
    let atoms: Vec<_> = atoms.iter().copied().collect();
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    for _ in 0..64 {
        let mut trial = zero();
        for atom in &atoms {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let bank = match atom.region {
                Region::Input => 0,
                Region::Output => 2,
                Region::Previous => 1,
                // Scratch atoms never arise from machine execution; they
                // have no counterexample bank either way.
                Region::Scratch => continue,
            };
            if atom.index >= CAP {
                continue;
            }
            trial[bank][atom.index] = state as u8;
        }
        if bv_differs(actual, expected, &trial) {
            let [source, previous, prior_output] = trial;
            return bv_input(role, len, source, previous, prior_output);
        }
    }
    Err("could not construct nonlinear bitvector counterexample".into())
}

/// Structural rank-application inventory recovered from regenerated
/// obligations. `dependencies` names StepEntry.0 followed by every scalar
/// (span-1) StepBackedge in proof order. `spans` is the complete backedge
/// callee-span inventory, including any vector span. These facts never come
/// from prover hints: generation receives the regenerated obligation stream,
/// and audit independently regenerates that stream from the decoded artifact.
#[derive(Debug, Clone, Eq, PartialEq)]
struct StreamRankInventory {
    dependencies: Vec<String>,
    spans: Vec<u8>,
}

fn stream_rank_inventory(obligations: &[Obligation]) -> Answer<StreamRankInventory> {
    let mut dependencies = Vec::new();
    let mut spans = BTreeSet::new();
    let mut step_entry = false;
    let mut scalar_backedges = 0usize;
    for (index, obligation) in obligations.iter().enumerate() {
        if obligation.entry != Role::UpStep {
            continue;
        }
        let Claim::Transition { lemma, case } = obligation.claim else {
            continue;
        };
        match lemma {
            crate::stream_proof::Lemma::StepEntry if case == 0 => {
                require(
                    obligation.id == "up_step.StepEntry.0",
                    "structural stream rank step-entry dependency does not match its case",
                )?;
                require(
                    !step_entry,
                    "duplicate structural stream rank step-entry dependency",
                )?;
                step_entry = true;
                dependencies.push(obligation.id.clone());
            }
            crate::stream_proof::Lemma::StepBackedge => {
                require(
                    obligation.id == format!("up_step.StepBackedge.{case}"),
                    "structural stream rank backedge dependency does not match its case",
                )?;
                require(
                    index > 0,
                    "structural stream rank backedge lacks its callee obligation",
                )?;
                let callee = &obligations[index - 1];
                require(
                    callee.id == format!("{}.callee", obligation.id)
                        && callee.entry == Role::UpStep
                        && matches!(
                            callee.claim,
                            Claim::Callee {
                                role: Role::UpCommit
                            }
                        ),
                    "structural stream rank backedge is not paired with its up_commit callee obligation",
                )?;
                let span = callee
                    .length
                    .and_then(|length| u8::try_from(length).ok())
                    .ok_or_else(|| {
                        "stream backedge callee length is outside the rank span encoding"
                            .to_string()
                    })?;
                require(
                    matches!(span, 1 | 16),
                    "stream backedge callee length is outside the admitted rank span rules",
                )?;
                require(
                    span == crate::stream_proof::backedge_span_case_bits(case),
                    "stream backedge callee length does not match its structural span case",
                )?;
                spans.insert(span);
                if span == 1 {
                    scalar_backedges += 1;
                }
                dependencies.push(obligation.id.clone());
            }
            _ => {}
        }
    }
    require(
        step_entry,
        "stream rank lacks its structural StepEntry.0 dependency",
    )?;
    require(
        scalar_backedges != 0,
        "stream rank lacks structural scalar StepBackedge dependencies",
    )?;
    require(
        dependencies
            .first()
            .is_some_and(|id| id == "up_step.StepEntry.0"),
        "stream rank dependencies are not in structural proof order",
    )?;
    Ok(StreamRankInventory {
        dependencies,
        spans: spans.into_iter().collect(),
    })
}

/// The target-independent arithmetic rank is machine-checkable for the exact
/// scalar uniform inventory and for the SSE2 mixed inventory. In the mixed
/// case the certificate list must contain independent span-1 and span-16
/// arithmetic certificates, and every scalar or vector backedge obligation is
/// a structural dependency of the rank step.
fn machine_checked_stream_rank_inventory(inventory: &StreamRankInventory) -> bool {
    inventory.spans == [1] || inventory.spans == [1, 16]
}

/// The dependency list of a proof step, shared by the main production
/// path and the certificate fast path so both push structurally identical
/// steps.  Only transition obligations carry dependencies.
fn step_dependencies(
    obligation: &Obligation,
    index: usize,
    obligations: &[Obligation],
    rank_inventory: &Option<StreamRankInventory>,
) -> Vec<String> {
    if matches!(
        obligation.claim,
        Claim::Transition {
            lemma: crate::stream_proof::Lemma::StepRank,
            ..
        }
    ) {
        rank_inventory
            .as_ref()
            .expect("rank inventory is constructed whenever a rank obligation exists")
            .dependencies
            .clone()
    } else if index > 0
        && matches!(
            obligation.claim,
            Claim::Transition {
                lemma: crate::stream_proof::Lemma::StepBackedge,
                ..
            }
        )
    {
        let prior = &obligations[index - 1];
        if prior.id == format!("{}.callee", obligation.id)
            && matches!(prior.claim, Claim::Callee { .. })
        {
            vec![prior.id.clone()]
        } else {
            Vec::new()
        }
    } else {
        Vec::new()
    }
}

pub fn produce(obligations: &[Obligation]) -> Answer<Decision> {
    produce_with_stream_hints(obligations, &Default::default())
}

pub fn produce_with_stream_hints(
    obligations: &[Obligation],
    stream_witnesses: &crate::stream_proof::StreamWitnessHints,
) -> Answer<Decision> {
    validate_stream_hints(obligations, stream_witnesses)?;
    let witness_hints: HashMap<&str, usize> = stream_witnesses
        .wasm
        .iter()
        .map(|hint| (hint.obligation.as_str(), hint.witness))
        .collect();
    let native_witness_hints: HashMap<&str, usize> = stream_witnesses
        .native
        .iter()
        .map(|hint| (hint.obligation.as_str(), hint.witness))
        .collect();
    let mut output_stream_tables = crate::stream_proof::StreamWitnessTables::default();
    let rank_inventory = if obligations.iter().any(|obligation| {
        matches!(
            obligation.claim,
            Claim::Transition {
                lemma: crate::stream_proof::Lemma::StepRank,
                ..
            }
        )
    }) {
        Some(stream_rank_inventory(obligations)?)
    } else {
        None
    };
    let mut steps = Vec::new();
    let mut bitvectors = BvInterner::default();
    let mut counterexample_failures = 0usize;
    for (index, obligation) in obligations.iter().enumerate() {
        let rule = match &obligation.claim {
            Claim::Word { actual, expected } => {
                let difference = actual.combine(expected, true, u64::MAX);
                if !difference.is_zero() {
                    let input = if obligation.entry == Role::Start {
                        Input::ProcessEntry
                    } else {
                        let (a, b) = [(0, 0), (1, 0), (0, 1)]
                            .into_iter()
                            .find(|(a, b)| actual.evaluate(*a, *b) != expected.evaluate(*a, *b))
                            .ok_or("invalid affine counterexample")?;
                        Input::Add { a, b }
                    };
                    return Ok(Decision::Counterexample {
                        obligation: obligation.id.clone(),
                        input,
                    });
                }
                Rule::AffineZero { difference }
            }
            Claim::Byte { actual, expected } => {
                if actual != expected {
                    // For affine bytes, the zero input and the canonical basis
                    // vectors over the referenced atoms distinguish any two
                    // different terms, however many atoms they mention.
                    let atoms: BTreeSet<_> = actual.atoms().chain(expected.atoms()).collect();
                    let mut inputs: [Vec<u8>; 3] = std::array::from_fn(|_| vec![0; CAP]);
                    let differs = |inputs: &[Vec<u8>; 3]| {
                        let [source, previous, prior_output] = inputs;
                        actual.eval(source, previous, prior_output)
                            != expected.eval(source, previous, prior_output)
                    };
                    let mut found = differs(&inputs);
                    if !found {
                        for atom in atoms {
                            // Atoms outside the model buffers cannot be set in a
                            // counterexample input; they cannot arise from machine
                            // execution and evaluate to a missing byte either way.
                            if atom.index >= CAP {
                                continue;
                            }
                            let bank = match atom.region {
                                Region::Input => 0,
                                Region::Previous => 1,
                                Region::Output => 2,
                                Region::Scratch => continue,
                            };
                            inputs[bank][atom.index] = 1;
                            if differs(&inputs) {
                                found = true;
                                break;
                            }
                            inputs[bank][atom.index] = 0;
                        }
                    }
                    if !found {
                        return Err("could not construct byte counterexample".into());
                    }
                    let len = obligation.length.ok_or("buffer length missing")?;
                    let [mut source, previous, mut prior_output] = inputs;
                    let input = match obligation.entry {
                        Role::Copy => {
                            // Copy obligations cover every length from zero to capacity.
                            let capacity = obligations
                                .iter()
                                .filter(|item| item.entry == Role::Copy)
                                .filter_map(|item| item.length)
                                .max()
                                .ok_or("copy capacity missing")?;
                            source.truncate(capacity);
                            prior_output.truncate(capacity);
                            Input::Copy {
                                len,
                                source,
                                prior_output,
                            }
                        }
                        Role::SubSpan => Input::Sub {
                            len,
                            source,
                            prior_output,
                        },
                        Role::Sub4Span => Input::Sub4 {
                            len,
                            source,
                            prior_output,
                        },
                        Role::UpSpan | Role::UpCommit => Input::Up {
                            len,
                            filtered: source,
                            previous,
                            prior_output,
                            commit: obligation.entry == Role::UpCommit,
                        },
                        _ => return Err("unexpected byte contract".into()),
                    };
                    return Ok(Decision::Counterexample {
                        obligation: obligation.id.clone(),
                        input,
                    });
                }
                Rule::SameByte {
                    atom: actual.clone(),
                }
            }
            Claim::BitByte { actual, expected } => {
                if actual != expected {
                    // GF(2) terms are distinguished, if at all, at the zero
                    // vector or at a one-hot basis vector of one referenced
                    // input bit. The scan is over bits, not whole bytes, so a
                    // single differing lane is replayable concrete evidence.
                    let atoms: BTreeSet<_> = actual.atoms().chain(expected.atoms()).collect();
                    let mut inputs: [Vec<u8>; 3] = std::array::from_fn(|_| vec![0; CAP]);
                    let differs = |inputs: &[Vec<u8>; 3]| {
                        let [source, previous, prior_output] = inputs;
                        actual.eval(source, previous, prior_output)
                            != expected.eval(source, previous, prior_output)
                    };
                    let mut found = differs(&inputs);
                    if !found {
                        for atom in atoms.iter().copied() {
                            let bank = match atom.region {
                                Region::Input => 0,
                                Region::Previous => 1,
                                Region::Output => 2,
                                Region::Scratch => continue,
                            };
                            if atom.index >= CAP {
                                continue;
                            }
                            inputs[bank][atom.index] = 1u8 << atom.bit;
                            if differs(&inputs) {
                                found = true;
                                break;
                            }
                            inputs[bank][atom.index] = 0;
                        }
                    }
                    if !found {
                        return Err("could not construct GF(2) bit counterexample".into());
                    }
                    let len = obligation.length.ok_or("buffer length missing")?;
                    let [source, previous, prior_output] = inputs;
                    let input = match obligation.entry {
                        role if role.is_crc32()
                            && atoms.iter().all(|atom| atom.region == Region::Input)
                            && previous.iter().all(|byte| *byte == 0)
                            && prior_output.iter().all(|byte| *byte == 0) =>
                        {
                            if role == Role::Crc32Span {
                                Input::Crc32 {
                                    len,
                                    source,
                                    prior_output,
                                }
                            } else {
                                Input::Crc32Chunk {
                                    len,
                                    source,
                                    prior_output,
                                }
                            }
                        }
                        _ => {
                            return Err(
                                "GF(2) counterexample atom is outside the replayable input".into(),
                            );
                        }
                    };
                    return Ok(Decision::Counterexample {
                        obligation: obligation.id.clone(),
                        input,
                    });
                }
                Rule::SameBitByte {
                    width: 8,
                    bits: actual.clone(),
                }
            }
            Claim::BvByte { actual, expected } => {
                if actual != expected {
                    // Structural equality is sound but incomplete: before
                    // concluding inequality, decide the equality exactly
                    // with the certificate path.  A certificate both proves
                    // the obligation and carries solverless audit evidence -
                    // equalities this pipeline previously could not accept.
                    match crate::bitsbridge::generate_certificate(actual, expected) {
                        Ok(certificate) => {
                            steps.push(Step {
                                obligation: obligation.id.clone(),
                                entry: obligation.entry,
                                offset: obligation.offset,
                                length: obligation.length,
                                depends_on: step_dependencies(
                                    obligation,
                                    index,
                                    obligations,
                                    &rank_inventory,
                                ),
                                rule: Rule::CertifiedBvByte {
                                    width: 8,
                                    certificate,
                                },
                            });
                            continue;
                        }
                        Err(crate::bitsbridge::GenerateFailure::Unequal) => {}
                        Err(crate::bitsbridge::GenerateFailure::Encoding(_)) => {}
                    }
                    let len = obligation.length.ok_or("buffer length missing")?;
                    if !(obligation.entry.is_png_nonlinear()
                        || obligation.entry == Role::Png2Span
                        || obligation.entry.is_zlib_stored()
                        || obligation.entry.is_png_idat()
                        || obligation.entry.is_png_zlib_family()
                        || matches!(obligation.entry, Role::Custom(_)))
                    {
                        return Err("unexpected nonlinear bitvector contract".into());
                    }
                    let input = match bv_counterexample(obligation.entry, actual, expected, len) {
                        Ok(input) => input,
                        Err(_) => {
                            counterexample_failures += 1;
                            continue;
                        }
                    };
                    return Ok(Decision::Counterexample {
                        obligation: obligation.id.clone(),
                        input,
                    });
                }
                Rule::SameBvByte {
                    width: 8,
                    bitvector: bitvectors.intern(actual),
                }
            }
            Claim::WasiErrnoCase {
                errno,
                actual,
                expected,
            } => {
                if actual != expected {
                    return Ok(Decision::Counterexample {
                        obligation: obligation.id.clone(),
                        input: Input::WasiStdout { errno: *errno },
                    });
                }
                Rule::CheckedWasiErrnoCase {
                    errno: *errno,
                    outcome: actual.clone(),
                }
            }
            Claim::Callee { role } => {
                let length = obligation
                    .length
                    .ok_or("callee obligation length missing")?;
                Rule::VerifiedCallee {
                    role: *role,
                    witness: callee_witness(obligations, *role, length, index)?,
                }
            }
            Claim::VectorDispatch { blocks } => Rule::CheckedDispatch { blocks: *blocks },
            Claim::Transition { lemma, case } => {
                if *lemma == crate::stream_proof::Lemma::StepRank
                    && rank_inventory
                        .as_ref()
                        .is_some_and(machine_checked_stream_rank_inventory)
                {
                    Rule::CheckedStreamRank {
                        case: *case,
                        witness: rank_inventory
                            .as_ref()
                            .expect(
                                "rank inventory is constructed whenever a rank obligation exists",
                            )
                            .spans
                            .iter()
                            .map(|span| {
                                crate::stream_proof::stream_rank_certificate(*span)
                                    .expect("rank inventory admits only span 1 and span 16")
                            })
                            .collect(),
                    }
                } else if let Some(hint_index) = native_witness_hints.get(obligation.id.as_str()) {
                    let body = &stream_witnesses.tables.witnesses[*hint_index];
                    let witness = output_stream_tables
                        .intern_wire_body(body, &stream_witnesses.tables.terms)?;
                    Rule::CheckedNativeTransition {
                        lemma: *lemma,
                        case: *case,
                        witness,
                    }
                } else if let Some(hint_index) = witness_hints.get(obligation.id.as_str()) {
                    let body = &stream_witnesses.tables.witnesses[*hint_index];
                    let witness = output_stream_tables
                        .intern_wire_body(body, &stream_witnesses.tables.terms)?;
                    Rule::CheckedWasmTransition {
                        lemma: *lemma,
                        case: *case,
                        witness,
                    }
                } else {
                    let reason = match lemma {
                        crate::stream_proof::Lemma::StepBackedge => {
                            crate::stream_proof::LegacyTransitionReason::StepBackedgeOutsideMachineCheckedSlice
                        }
                        crate::stream_proof::Lemma::StepRank => {
                            crate::stream_proof::LegacyTransitionReason::StepRankOutsideMachineCheckedSlice
                        }
                        _ => {
                            crate::stream_proof::LegacyTransitionReason::TargetOutsideMachineCheckedSlice
                        }
                    };
                    Rule::AssumedTransition {
                        lemma: *lemma,
                        case: *case,
                        reason,
                    }
                }
            }
        };
        let depends_on = step_dependencies(obligation, index, obligations, &rank_inventory);
        steps.push(Step {
            obligation: obligation.id.clone(),
            entry: obligation.entry,
            offset: obligation.offset,
            length: obligation.length,
            depends_on,
            rule,
        });
    }
    if counterexample_failures > 0 {
        return Err("could not construct nonlinear bitvector counterexample".into());
    }
    Ok(Decision::Evidence {
        format: EVIDENCE_FORMAT.into(),
        bitvectors: bitvectors.finish(),
        stream_terms: output_stream_tables.terms,
        stream_witnesses: output_stream_tables.witnesses,
        steps,
    })
}

pub fn check(
    program: &Program,
    obligations: &[Obligation],
    bitvectors: &[Bv],
    steps: &[Step],
) -> Answer<()> {
    check_with_stream_tables(program, obligations, bitvectors, &[], &[], steps)
}

pub fn check_with_stream_tables(
    program: &Program,
    obligations: &[Obligation],
    bitvectors: &[Bv],
    stream_terms: &[crate::stream_proof::Term],
    stream_witnesses: &[crate::stream_proof::StreamWitnessBody],
    steps: &[Step],
) -> Answer<()> {
    require(
        obligations.len() == steps.len(),
        "proof step count differs from regenerated obligations",
    )?;
    validate_bv_table(bitvectors, step_bv_references(steps))?;
    validate_stream_tables(
        stream_terms,
        stream_witnesses,
        step_stream_witness_references(steps),
    )?;
    validate_dependencies(steps)?;
    let rank_inventory = if obligations.iter().any(|obligation| {
        matches!(
            obligation.claim,
            Claim::Transition {
                lemma: crate::stream_proof::Lemma::StepRank,
                ..
            }
        )
    }) {
        Some(stream_rank_inventory(obligations)?)
    } else {
        None
    };
    for (index, (obligation, step)) in obligations.iter().zip(steps).enumerate() {
        let expected_dependencies = if matches!(
            obligation.claim,
            Claim::Transition {
                lemma: crate::stream_proof::Lemma::StepRank,
                ..
            }
        ) {
            rank_inventory
                .as_ref()
                .expect("rank inventory is constructed whenever a rank obligation exists")
                .dependencies
                .clone()
        } else if matches!(
            obligation.claim,
            Claim::Transition {
                lemma: crate::stream_proof::Lemma::StepBackedge,
                ..
            }
        ) {
            vec![format!("{}.callee", obligation.id)]
        } else {
            Vec::new()
        };
        let transition_kind = if let Claim::Transition { lemma, case } = &obligation.claim {
            Some(crate::stream_proof::transition_evidence_kind(
                program,
                obligation.entry,
                *lemma,
                *case,
            )?)
        } else {
            None
        };
        let matches = match (&obligation.claim, &step.rule) {
            (Claim::Word { actual, expected }, Rule::AffineZero { difference }) => {
                // The difference must be the zero affine expression and exactly
                // the width-64 difference of the two obligated expressions, so
                // a zero witness cannot be forged for unequal words.
                difference.is_zero() && &actual.combine(expected, true, u64::MAX) == difference
            }
            (Claim::Byte { actual, expected }, Rule::SameByte { atom }) => {
                actual == atom && expected == atom
            }
            (Claim::BitByte { actual, expected }, Rule::SameBitByte { width, bits }) => {
                *width == 8 && actual == bits && expected == bits
            }
            (Claim::BvByte { actual, expected }, Rule::SameBvByte { width, bitvector }) => {
                // The numeric wire reference is never itself an equality
                // witness. Resolve it to exactly one validated canonical DAG,
                // then compare that DAG with both expressions independently
                // regenerated from the decoded machine artifact.
                match bitvectors.get(*bitvector) {
                    Some(expression) => {
                        *width == 8 && actual == expression && expected == expression
                    }
                    None => false,
                }
            }
            (Claim::BvByte { actual, expected }, Rule::CertifiedBvByte { width, certificate }) => {
                // The certificate witness never appeals to structural
                // equality: the disequality encoding is reconstructed
                // from the regenerated claim expressions and must match
                // the certificate input exactly, then the derivation is
                // independently checked.  Both sides of the equality are
                // thereby tied to the decoded artifact, and the proof is
                // solverless-audit evidence in the design's sense.
                *width == 8
                    && crate::bitsbridge::validate_certificate(actual, expected, certificate)
                        .is_ok()
            }
            (
                Claim::WasiErrnoCase {
                    errno,
                    actual,
                    expected,
                },
                Rule::CheckedWasiErrnoCase {
                    errno: checked_errno,
                    outcome,
                },
            ) => {
                errno == checked_errno
                    && actual == outcome
                    && expected == outcome
                    && expected == &WasiOutcome::expected_fixed_stdout(*errno)
            }
            (
                Claim::Callee { role },
                Rule::VerifiedCallee {
                    role: checked,
                    witness,
                },
            ) => {
                if role == checked {
                    check_callee_witness(obligations, index, *role, step.length, witness)?;
                    true
                } else {
                    false
                }
            }
            (
                Claim::Transition {
                    lemma: crate::stream_proof::Lemma::StepRank,
                    case,
                },
                Rule::CheckedStreamRank {
                    case: checked_case,
                    witness,
                },
            ) => {
                if case == checked_case
                    && transition_kind
                        == Some(crate::stream_proof::TransitionEvidenceKind::CheckedStreamRank)
                {
                    let inventory = rank_inventory
                        .as_ref()
                        .expect("rank inventory is constructed whenever a rank obligation exists");
                    crate::stream_proof::validate_stream_rank_inventory(witness, &inventory.spans)
                        .map_err(|reason| {
                            format!("invalid proof step for {}: {reason}", obligation.id)
                        })?;
                    true
                } else {
                    false
                }
            }
            (
                Claim::Transition { lemma, case },
                Rule::CheckedNativeTransition {
                    lemma: checked_lemma,
                    case: checked_case,
                    witness,
                },
            ) => {
                if lemma == checked_lemma
                    && case == checked_case
                    && transition_kind
                        == Some(
                            crate::stream_proof::TransitionEvidenceKind::CheckedNativeTransition,
                        )
                {
                    match stream_witnesses.get(*witness) {
                        Some(crate::stream_proof::StreamWitnessBody::Native(body)) => {
                            let validated = crate::stream_proof::validate_native_transition(
                                program,
                                obligation.entry,
                                *lemma,
                                *case,
                                stream_terms,
                                body,
                            )
                            .map_err(|reason| {
                                format!("invalid proof step for {}: {reason}", obligation.id)
                            })?;
                            let callee_matches =
                                if *lemma == crate::stream_proof::Lemma::StepBackedge {
                                    let dependency = format!("{}.callee", obligation.id);
                                    obligations
                                        .iter()
                                        .find(|item| item.id == dependency)
                                        .is_some_and(|item| {
                                            Some(item.offset) == validated.callee_offset
                                        })
                                } else {
                                    validated.callee_offset.is_none()
                                };
                            validated.terminal_offset == obligation.offset && callee_matches
                        }
                        _ => false,
                    }
                } else {
                    false
                }
            }
            (
                Claim::Transition { lemma, case },
                Rule::CheckedWasmTransition {
                    lemma: checked_lemma,
                    case: checked_case,
                    witness,
                },
            ) => {
                if lemma == checked_lemma
                    && case == checked_case
                    && transition_kind
                        == Some(
                            crate::stream_proof::TransitionEvidenceKind::CheckedWasmScalarTerminal,
                        )
                {
                    match stream_witnesses.get(*witness) {
                        Some(crate::stream_proof::StreamWitnessBody::Wasm(body)) => {
                            let validated = crate::stream_proof::validate_wasm_transition(
                                program,
                                obligation.entry,
                                *lemma,
                                *case,
                                stream_terms,
                                body,
                            )
                            .map_err(|reason| {
                                format!("invalid proof step for {}: {reason}", obligation.id)
                            })?;
                            let callee_matches =
                                if *lemma == crate::stream_proof::Lemma::StepBackedge {
                                    let dependency = format!("{}.callee", obligation.id);
                                    obligations
                                        .iter()
                                        .find(|item| item.id == dependency)
                                        .is_some_and(|item| {
                                            Some(item.offset) == validated.callee_offset
                                        })
                                } else {
                                    validated.callee_offset.is_none()
                                };
                            validated.terminal_offset == obligation.offset && callee_matches
                        }
                        _ => false,
                    }
                } else {
                    false
                }
            }
            (
                Claim::Transition { lemma, case },
                Rule::AssumedTransition {
                    lemma: assumed_lemma,
                    case: assumed_case,
                    reason,
                },
            ) => {
                lemma == assumed_lemma
                    && case == assumed_case
                    && transition_kind
                        == Some(crate::stream_proof::TransitionEvidenceKind::Assumed(
                            *reason,
                        ))
            }
            (Claim::VectorDispatch { blocks }, Rule::CheckedDispatch { blocks: checked }) => {
                blocks == checked
            }
            _ => false,
        };
        require(
            step.obligation == obligation.id
                && step.entry == obligation.entry
                && step.offset == obligation.offset
                && step.length == obligation.length
                && step.depends_on == expected_dependencies
                && matches,
            format!("invalid proof step for {}", obligation.id),
        )?;
    }
    Ok(())
}

fn counterexample_condition<'a>(obligations: &'a [Obligation], id: &str) -> Answer<&'a Obligation> {
    obligations
        .iter()
        .find(|item| item.id == id)
        .ok_or("unknown counterexample obligation".into())
}

/// Evaluate the scalar values in a non-WASI counterexample obligation. The
/// pair is `(actual, expected)`, both evaluated on the same concrete input.
pub fn counterexample_value_pair(
    obligations: &[Obligation],
    id: &str,
    input: &Input,
) -> Answer<(u64, u64)> {
    let condition = counterexample_condition(obligations, id)?;
    if matches!(condition.claim, Claim::WasiErrnoCase { .. }) {
        return Err("WASI counterexamples do not have scalar byte values".into());
    }
    let values = match (condition.entry, &condition.claim, input) {
        (Role::Add, Claim::Word { actual, expected }, Input::Add { a, b }) => {
            (actual.evaluate(*a, *b), expected.evaluate(*a, *b))
        }
        (Role::Start, Claim::Word { actual, expected }, Input::ProcessEntry) => (
            actual.constant().ok_or("symbolic process result")?,
            expected.constant().ok_or("symbolic process contract")?,
        ),
        (
            Role::Copy,
            Claim::Byte { actual, expected },
            Input::Copy {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length => {
            byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::SubSpan,
            Claim::Byte { actual, expected },
            Input::Sub {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length => {
            byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::Sub4Span,
            Claim::Byte { actual, expected },
            Input::Sub4 {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length => {
            byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::AvgSpan,
            Claim::BvByte { actual, expected },
            Input::Avg {
                len,
                source,
                previous,
                prior_output,
            },
        ) if Some(*len) == condition.length => {
            bv_byte_values(actual, expected, source, previous, prior_output)?
        }
        (
            Role::PaethSpan,
            Claim::BvByte { actual, expected },
            Input::Paeth {
                len,
                source,
                previous,
                prior_output,
            },
        ) if Some(*len) == condition.length => {
            bv_byte_values(actual, expected, source, previous, prior_output)?
        }
        (
            Role::Avg4Span,
            Claim::BvByte { actual, expected },
            Input::Avg4 {
                len,
                source,
                previous,
                prior_output,
            },
        ) if Some(*len) == condition.length && *len % SUB4_BPP == 0 => {
            bv_byte_values(actual, expected, source, previous, prior_output)?
        }
        (
            Role::Paeth4Span,
            Claim::BvByte { actual, expected },
            Input::Paeth4 {
                len,
                source,
                previous,
                prior_output,
            },
        ) if Some(*len) == condition.length && *len % SUB4_BPP == 0 => {
            bv_byte_values(actual, expected, source, previous, prior_output)?
        }
        (
            Role::Png2Span,
            Claim::BvByte { actual, expected },
            Input::Png2 {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length && *len == PNG2_ROW_WIDTH => {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::ZlibStoredSpan,
            Claim::BvByte { actual, expected },
            Input::ZlibStored {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (ZLIB_STORED_MIN_LEN..=ZLIB_STORED_MAX_LEN).contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::Zlib2Span,
            Claim::BvByte { actual, expected },
            Input::Zlib2 {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length && (ZLIB2_MIN_LEN..=ZLIB2_MAX_LEN).contains(len) => {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngIdatSpan,
            Claim::BvByte { actual, expected },
            Input::PngIdat {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IDAT_MIN_LEN..=PNG_IDAT_MAX_LEN).contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngZlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_ZLIB_MIN_LEN..=PNG_ZLIB_MAX_LEN).contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngZlib2Span,
            Claim::BvByte { actual, expected },
            Input::PngZlib2 {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_ZLIB2_MIN_LEN..=PNG_ZLIB2_MAX_LEN).contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngZlibSplitSpan,
            Claim::BvByte { actual, expected },
            Input::PngZlibSplit {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_ZLIB_SPLIT_MIN_LEN..=PNG_ZLIB_SPLIT_MAX_LEN).contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngZlib3Span,
            Claim::BvByte { actual, expected },
            Input::PngZlib3 {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_ZLIB3_MIN_LEN..=PNG_ZLIB3_MAX_LEN).contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngZlib4Span,
            Claim::BvByte { actual, expected },
            Input::PngZlib4 {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_ZLIB4_MIN_LEN..=PNG_ZLIB4_MAX_LEN).contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageZlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_ZLIB_MIN_LEN..=PNG_IMAGE_ZLIB_MAX_LEN).contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageFilter1ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageFilter1Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_FILTER1_ZLIB_MIN_LEN..=PNG_IMAGE_FILTER1_ZLIB_MAX_LEN).contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageFilter3ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageFilter3Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_FILTER3_ZLIB_MIN_LEN..=PNG_IMAGE_FILTER3_ZLIB_MAX_LEN).contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageFilter2Rows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageFilter2Rows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_FILTER2_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_FILTER2_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageSubUpRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageSubUpRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_SUB_UP_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_SUB_UP_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageSubAvgRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageSubAvgRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageUpPaethRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageUpPaethRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageSubPaethRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageSubPaethRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_MIN_LEN
                ..=PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageUpAvgRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageUpAvgRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_UP_AVG_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_UP_AVG_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageAvgPaethRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageAvgPaethRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_MIN_LEN
                ..=PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageAvgAvgRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageAvgAvgRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageSubSubRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageSubSubRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImagePaethPaethRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImagePaethPaethRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_MIN_LEN
                ..=PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageUpSubRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageUpSubRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_UP_SUB_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_UP_SUB_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageAvgSubRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageAvgSubRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImageAvgUpRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImageAvgUpRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_AVG_UP_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_AVG_UP_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImagePaethSubRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImagePaethSubRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_MIN_LEN
                ..=PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImagePaethUpRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImagePaethUpRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_MIN_LEN..=PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::PngImagePaethAvgRows2ZlibSpan,
            Claim::BvByte { actual, expected },
            Input::PngImagePaethAvgRows2Zlib {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length
            && (PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_MIN_LEN
                ..=PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_MAX_LEN)
                .contains(len) =>
        {
            bv_byte_values(actual, expected, source, &[], prior_output)?
        }
        (
            Role::Crc32Span,
            Claim::BitByte { actual, expected },
            Input::Crc32 {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length => {
            bit_byte_values(actual, expected, source, prior_output)?
        }
        (
            Role::Crc32ChunkSpan,
            Claim::BitByte { actual, expected },
            Input::Crc32Chunk {
                len,
                source,
                prior_output,
            },
        ) if Some(*len) == condition.length && *len >= CRC32_CHUNK_TYPE_BYTES => {
            bit_byte_values(actual, expected, source, prior_output)?
        }
        (
            role @ (Role::UpSpan | Role::UpCommit),
            Claim::Byte { actual, expected },
            Input::Up {
                len,
                filtered,
                previous,
                prior_output,
                commit,
            },
        ) if Some(*len) == condition.length && *commit == (role == Role::UpCommit) => {
            byte_values(actual, expected, filtered, previous, prior_output)?
        }
        (
            role @ Role::Custom(_),
            Claim::BvByte { actual, expected },
            Input::Custom {
                entry,
                len,
                source,
                previous,
                prior_output,
            },
        ) if *entry == role && Some(*len) == condition.length => {
            bv_byte_values(actual, expected, source, previous, prior_output)?
        }
        _ => {
            return Err(format!(
                "counterexample input has the wrong shape for {id}: obligation {:?}, input {:?}",
                condition.entry,
                input.entry_length()
            )
            .into());
        }
    };
    require(
        values.0 != values.1,
        "claimed counterexample does not violate the obligation",
    )?;
    Ok(values)
}

pub fn counterexample(obligations: &[Obligation], id: &str, input: &Input) -> Answer<Diagnostic> {
    let condition = counterexample_condition(obligations, id)?;
    if let (
        Role::WasiStart,
        Claim::WasiErrnoCase {
            errno,
            actual,
            expected,
        },
        Input::WasiStdout { errno: input_errno },
    ) = (condition.entry, &condition.claim, input)
    {
        require(
            input_errno == errno,
            "counterexample errno does not match the obligation case",
        )?;
        require(
            actual != expected,
            "claimed counterexample does not violate the obligation",
        )?;
        return Ok(Diagnostic {
            status: Status::Refuted,
            obligation: id.to_owned(),
            entry: Some(condition.entry),
            offset: Some(condition.offset),
            length: condition.length,
            message: format!(
                "errno {} observed {}, required {}",
                errno.get(),
                serde_json::to_string(actual).map_err(|e| e.to_string())?,
                serde_json::to_string(expected).map_err(|e| e.to_string())?
            ),
        });
    }
    let values = counterexample_value_pair(obligations, id, input)?;
    Ok(Diagnostic {
        status: Status::Refuted,
        obligation: id.to_owned(),
        entry: Some(condition.entry),
        offset: Some(condition.offset),
        length: condition.length,
        message: format!("observed {}, required {}", values.0, values.1),
    })
}

fn byte_values(
    actual: &Byte,
    expected: &Byte,
    source: &[u8],
    previous: &[u8],
    output: &[u8],
) -> Answer<(u64, u64)> {
    let evaluate = |term: &Byte| {
        term.eval(source, previous, output)
            .map(u64::from)
            .ok_or_else(|| "counterexample input has a missing byte".to_string())
    };
    Ok((evaluate(actual)?, evaluate(expected)?))
}

fn bv_byte_values(
    actual: &Bv,
    expected: &Bv,
    source: &[u8],
    previous: &[u8],
    output: &[u8],
) -> Answer<(u64, u64)> {
    let evaluate = |term: &Bv| {
        term.eval(source, previous, output)
            .ok_or_else(|| "counterexample input has a missing byte".to_string())
    };
    Ok((evaluate(actual)?, evaluate(expected)?))
}

fn bit_byte_values(
    actual: &BitByte,
    expected: &BitByte,
    source: &[u8],
    output: &[u8],
) -> Answer<(u64, u64)> {
    let evaluate = |term: &BitByte| {
        term.eval(source, &[], output)
            .map(u64::from)
            .ok_or_else(|| "counterexample input has a missing byte".to_string())
    };
    Ok((evaluate(actual)?, evaluate(expected)?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn empty_program() -> Program {
        Program::Wasm(Default::default())
    }

    fn native_stream_shell() -> Program {
        let entry = |offset: usize| {
            crate::native::Code::from([(offset, (crate::native::Op::Ret, offset + 1))])
        };
        Program::Native(std::collections::BTreeMap::from([
            (Role::UpRequirements, entry(100)),
            (Role::UpInit, entry(200)),
            (Role::UpReset, entry(300)),
            (
                Role::UpStep,
                crate::native::Code::from([
                    (400, (crate::native::Op::Nop, 410)),
                    (410, (crate::native::Op::Jump(true, 400), 420)),
                ]),
            ),
            // Keeping this shell vector-shaped exercises the fail-closed boundary
            // for hint-less generated transition assumptions in callee-composition
            // tests now that vector native backedges are also machine-checked.
            (
                Role::UpSpan,
                crate::native::Code::from([(500, (crate::native::Op::VectorStore, 501))]),
            ),
        ]))
    }

    fn scalar_wasm_stream_program() -> Program {
        let package = crate::source::parse(include_str!("../examples/up-stream.amber")).unwrap();
        let (bytes, _) = crate::wasm::link(&package).unwrap();
        Program::Wasm(crate::wasm::inspect(&bytes, Stage::P1Stream).unwrap())
    }

    type StreamEvidenceFixture = (
        Program,
        Vec<Obligation>,
        Vec<Bv>,
        Vec<crate::stream_proof::Term>,
        Vec<crate::stream_proof::StreamWitnessBody>,
        Vec<Step>,
    );

    fn scalar_wasm_stream_evidence() -> StreamEvidenceFixture {
        let program = scalar_wasm_stream_program();
        let derived = program.derive(FUEL).unwrap();
        assert_eq!(derived.stream_witnesses.wasm.len(), 78);
        let request = ProverRequest::encode_with_stream_hints(
            &derived.obligations,
            &derived.stream_witnesses,
        )
        .unwrap();
        assert_eq!(request.schema, PROVER_REQUEST_SCHEMA);
        let (obligations, hints) = request.decode_with_witnesses().unwrap();
        let Decision::Evidence {
            bitvectors,
            stream_terms,
            stream_witnesses,
            steps,
            ..
        } = produce_with_stream_hints(&obligations, &hints).unwrap()
        else {
            panic!("the scalar Wasm stream artifact produces evidence");
        };
        check_with_stream_tables(
            &program,
            &obligations,
            &bitvectors,
            &stream_terms,
            &stream_witnesses,
            &steps,
        )
        .unwrap();
        (
            program,
            obligations,
            bitvectors,
            stream_terms,
            stream_witnesses,
            steps,
        )
    }

    fn scalar_native_stream_program() -> Program {
        let package = crate::source::parse(include_str!("../examples/up-stream.amber")).unwrap();
        let (bytes, spans, _) = crate::native::link(&package).unwrap();
        Program::Native(crate::native::inspect(&bytes, &spans, Stage::P1Stream).unwrap())
    }

    fn scalar_native_stream_evidence() -> StreamEvidenceFixture {
        let program = scalar_native_stream_program();
        let derived = program.derive(FUEL).unwrap();
        assert_eq!(derived.stream_witnesses.native.len(), 78);
        assert!(derived.stream_witnesses.wasm.is_empty());
        let request = ProverRequest::encode_with_stream_hints(
            &derived.obligations,
            &derived.stream_witnesses,
        )
        .unwrap();
        assert_eq!(request.schema, PROVER_REQUEST_SCHEMA);
        assert_eq!(request.native_stream_hints.len(), 78);
        stream_evidence_fixture(program, &request)
    }

    fn vector_native_stream_program() -> Program {
        let package =
            crate::source::parse(include_str!("../examples/up-stream-sse2.amber")).unwrap();
        let (bytes, spans, _) = crate::native::link(&package).unwrap();
        Program::Native(crate::native::inspect(&bytes, &spans, Stage::P2Stream).unwrap())
    }

    fn stream_evidence_fixture(program: Program, request: &ProverRequest) -> StreamEvidenceFixture {
        let (obligations, hints) = request.decode_with_witnesses().unwrap();
        let Decision::Evidence {
            bitvectors,
            stream_terms,
            stream_witnesses,
            steps,
            ..
        } = produce_with_stream_hints(&obligations, &hints).unwrap()
        else {
            panic!("the stream artifact produces evidence");
        };
        check_with_stream_tables(
            &program,
            &obligations,
            &bitvectors,
            &stream_terms,
            &stream_witnesses,
            &steps,
        )
        .unwrap();
        (
            program,
            obligations,
            bitvectors,
            stream_terms,
            stream_witnesses,
            steps,
        )
    }

    fn vector_native_stream_evidence() -> StreamEvidenceFixture {
        let program = vector_native_stream_program();
        let derived = program.derive(FUEL).unwrap();
        assert_eq!(derived.stream_witnesses.native.len(), 1038);
        assert!(derived.stream_witnesses.wasm.is_empty());
        let request = ProverRequest::encode_with_stream_hints(
            &derived.obligations,
            &derived.stream_witnesses,
        )
        .unwrap();
        assert_eq!(request.schema, PROVER_REQUEST_SCHEMA);
        assert_eq!(request.native_stream_hints.len(), 1038);
        stream_evidence_fixture(program, &request)
    }

    fn checked_native_witness_mut<'a>(
        bodies: &'a mut [crate::stream_proof::StreamWitnessBody],
        steps: &[Step],
        obligation: &str,
    ) -> &'a mut crate::stream_proof::CompactNativeTransitionWitness {
        let step = steps
            .iter()
            .find(|step| step.obligation == obligation)
            .unwrap();
        let Rule::CheckedNativeTransition { witness, .. } = step.rule else {
            panic!("{obligation} uses a checked native transition witness");
        };
        let crate::stream_proof::StreamWitnessBody::Native(body) = &mut bodies[witness] else {
            panic!("{obligation} references a native witness body");
        };
        body
    }

    fn zero_byte() -> Byte {
        serde_json::from_value(json!({"width":8,"constant":0,"terms":[]})).unwrap()
    }

    fn atom(region: Region, index: usize) -> Byte {
        Byte::from_region(region, index)
    }

    /// A byte expression over three distinct atoms plus a constant. Execution
    /// cannot produce this shape through the supported instructions today, but
    /// the representation, prover and checker must not forbid it.
    fn multi_atom_byte() -> Byte {
        use Region::{Input, Output, Previous};
        atom(Input, 0)
            .combine(&atom(Previous, 2), false)
            .combine(&atom(Output, 3), false)
            .combine(&Byte::literal(5), false)
    }

    fn byte_claim_obligation(actual: Byte, expected: Byte) -> Obligation {
        Obligation {
            id: "copy.length-4.byte-0".into(),
            entry: Role::Copy,
            offset: 0,
            length: Some(4),
            claim: Claim::Byte { actual, expected },
        }
    }

    #[test]
    fn valid_multi_atom_same_byte_evidence_is_accepted() {
        let byte = multi_atom_byte();
        let obligations = vec![byte_claim_obligation(byte.clone(), byte)];
        let Decision::Evidence { steps, .. } = produce(&obligations).unwrap() else {
            panic!("equal multi-atom bytes produce evidence");
        };
        check(&empty_program(), &obligations, &[], &steps).unwrap();
        let Rule::SameByte { atom } = &steps[0].rule else {
            panic!("byte equality uses same_byte");
        };
        assert_eq!(atom.atoms().count(), 3);
        // The proof step carries the generalized canonical encoding.
        let serialized = serde_json::to_value(&steps[0].rule).unwrap();
        assert_eq!(serialized["atom"]["width"], json!(8));
        assert_eq!(serialized["atom"]["terms"].as_array().unwrap().len(), 3);
    }

    #[test]
    fn mismatched_multi_atom_bytes_are_refuted_not_verified() {
        use Region::Previous;
        let actual = multi_atom_byte();
        // Expected lacks the output atom term, so the expressions differ only
        // in a coefficient of the third referenced atom. The up_span entry
        // observes all three memory banks, so the atoms are evaluable.
        let expected = atom(Region::Input, 0)
            .combine(&atom(Previous, 2), false)
            .combine(&Byte::literal(5), false);
        let obligation = Obligation {
            id: "up_span.length-4.byte-0".into(),
            entry: Role::UpSpan,
            offset: 0,
            length: Some(4),
            claim: Claim::Byte {
                actual: actual.clone(),
                expected: expected.clone(),
            },
        };
        let obligations = vec![obligation];
        let Decision::Counterexample { obligation, input } = produce(&obligations).unwrap() else {
            panic!("mismatched bytes must yield a counterexample, never evidence");
        };
        assert_eq!(obligation, "up_span.length-4.byte-0");
        let Input::Up {
            len,
            filtered,
            previous,
            prior_output,
            commit,
        } = &input
        else {
            panic!("up counterexample input");
        };
        assert_eq!(*len, 4);
        assert!(!commit);
        // The distinguishing input is a canonical basis vector: only the output
        // bank position of the differing atom is set.
        assert!(filtered.iter().all(|value| *value == 0));
        assert!(previous.iter().all(|value| *value == 0));
        assert_eq!(prior_output[3], 1);
        assert_eq!(prior_output.iter().filter(|value| **value != 0).count(), 1);
        let diagnostic = counterexample(&obligations, &obligation, &input).unwrap();
        assert_eq!(diagnostic.status, Status::Refuted);

        // A forged same_byte step over unequal multi-atom terms is rejected.
        let forged = vec![Step {
            obligation: obligations[0].id.clone(),
            entry: Role::UpSpan,
            offset: 0,
            length: Some(4),
            depends_on: Vec::new(),
            rule: Rule::SameByte { atom: actual },
        }];
        let error = check(&empty_program(), &obligations, &[], &forged).unwrap_err();
        assert!(error.contains("invalid proof step"), "{error}");
        let forged = vec![Step {
            obligation: obligations[0].id.clone(),
            entry: Role::UpSpan,
            offset: 0,
            length: Some(4),
            depends_on: Vec::new(),
            rule: Rule::SameByte { atom: expected },
        }];
        assert!(check(&empty_program(), &obligations, &[], &forged).is_err());
    }

    #[test]
    fn byte_counterexample_scan_covers_atoms_across_regions() {
        use Region::{Output, Previous};
        // The difference appears only in the coefficient of a previous-region
        // atom; input and output coefficients agree. The scan must reach the
        // previous bank rather than stopping at the first two regions.
        let shared = atom(Region::Input, 1).combine(&atom(Output, 2), false);
        let actual = shared
            .combine(&atom(Previous, 40), false)
            .combine(&atom(Previous, 40), false);
        let expected = shared.combine(&atom(Previous, 40), false);
        let obligation = Obligation {
            id: "up_span.length-4.byte-0".into(),
            entry: Role::UpSpan,
            offset: 0,
            length: Some(4),
            claim: Claim::Byte { actual, expected },
        };
        let obligations = vec![obligation];
        let Decision::Counterexample { input, .. } = produce(&obligations).unwrap() else {
            panic!("mismatched bytes yield a counterexample");
        };
        let Input::Up {
            filtered,
            previous,
            prior_output,
            commit,
            ..
        } = &input
        else {
            panic!("up counterexample input");
        };
        assert!(!commit);
        assert_eq!(previous[40], 1);
        assert_eq!(previous.iter().filter(|value| **value != 0).count(), 1);
        assert!(filtered.iter().all(|value| *value == 0));
        assert!(prior_output.iter().all(|value| *value == 0));
        let diagnostic = counterexample(&obligations, "up_span.length-4.byte-0", &input).unwrap();
        assert_eq!(diagnostic.status, Status::Refuted);
    }

    fn bit_obligation(actual: BitByte, expected: BitByte) -> Obligation {
        Obligation {
            id: "crc32_span.length-1.bit-byte-0".into(),
            entry: Role::Crc32Span,
            offset: 0,
            length: Some(1),
            claim: Claim::BitByte { actual, expected },
        }
    }

    #[test]
    fn gf2_bit_evidence_is_structural_and_counterexamples_are_one_hot_bits() {
        let actual = BitByte::atom_byte(Region::Input, 0);
        let equal = vec![bit_obligation(actual.clone(), actual.clone())];
        let Decision::Evidence { format, steps, .. } = produce(&equal).unwrap() else {
            panic!("equal GF(2) bytes produce evidence");
        };
        assert_eq!(format, EVIDENCE_FORMAT);
        check(&empty_program(), &equal, &[], &steps).unwrap();
        let Rule::SameBitByte { width, bits } = &steps[0].rule else {
            panic!("bit equality uses same_bit_byte");
        };
        assert_eq!(*width, 8);
        assert_eq!(bits, &actual);
        assert_eq!(
            serde_json::to_value(&steps[0].rule).unwrap()["rule"],
            json!("same_bit_byte")
        );

        let expected = BitByte::constant(0);
        let obligations = vec![bit_obligation(actual, expected.clone())];
        let Decision::Counterexample { obligation, input } = produce(&obligations).unwrap() else {
            panic!("unequal GF(2) bytes must be refuted");
        };
        assert_eq!(obligation, "crc32_span.length-1.bit-byte-0");
        let Input::Crc32 {
            len,
            source,
            prior_output,
        } = &input
        else {
            panic!("crc32 counterexample input");
        };
        assert_eq!(*len, 1);
        assert_eq!(source[0], 1);
        assert_eq!(source.iter().filter(|byte| **byte != 0).count(), 1);
        assert!(prior_output.iter().all(|byte| *byte == 0));
        let diagnostic = counterexample(&obligations, &obligation, &input).unwrap();
        assert_eq!(diagnostic.status, Status::Refuted);

        for rule in [
            Rule::SameBitByte {
                width: 32,
                bits: expected.clone(),
            },
            Rule::SameBitByte {
                width: 8,
                bits: expected,
            },
        ] {
            let forged = vec![Step {
                obligation: obligations[0].id.clone(),
                entry: Role::Crc32Span,
                offset: 0,
                length: Some(1),
                depends_on: Vec::new(),
                rule,
            }];
            assert!(check(&empty_program(), &obligations, &[], &forged).is_err());
        }
    }

    fn byte_obligation(role: Role, len: usize, name: &str, at: usize) -> Obligation {
        Obligation {
            id: format!("{}.length-{len}.{name}-{at}", role.name()),
            entry: role,
            offset: 0,
            length: Some(len),
            claim: Claim::Byte {
                actual: zero_byte(),
                expected: zero_byte(),
            },
        }
    }

    fn callee_obligation(id: &str, entry: Role, callee: Role, len: usize) -> Obligation {
        Obligation {
            id: id.into(),
            entry,
            offset: 0,
            length: Some(len),
            claim: Claim::Callee { role: callee },
        }
    }

    fn contract_and_caller() -> (Vec<Obligation>, Vec<Step>) {
        let obligations = vec![
            byte_obligation(Role::Copy, 2, "byte", 0),
            byte_obligation(Role::Copy, 2, "byte", 1),
            callee_obligation(
                "up_commit.length-2.callee-copy",
                Role::UpCommit,
                Role::Copy,
                2,
            ),
        ];
        let Decision::Evidence { format, steps, .. } = produce(&obligations).unwrap() else {
            panic!("byte obligations are constructed to be valid");
        };
        assert_eq!(format, EVIDENCE_FORMAT);
        (obligations, steps)
    }

    #[test]
    fn produced_callee_witnesses_audit_and_cover_stream_facts() {
        let stream_callee = "up_step.StepBackedge.0.callee";
        let stream_transition = "up_step.StepBackedge.0";
        let obligations = vec![
            byte_obligation(Role::Copy, 1, "byte", 0),
            byte_obligation(Role::UpSpan, 1, "byte", 0),
            byte_obligation(Role::UpCommit, 1, "byte", 0),
            byte_obligation(Role::UpCommit, 1, "previous", 0),
            callee_obligation(
                "up_commit.length-1.callee-up_span",
                Role::UpCommit,
                Role::UpSpan,
                1,
            ),
            callee_obligation(
                "up_commit.length-1.callee-copy",
                Role::UpCommit,
                Role::Copy,
                1,
            ),
            callee_obligation(stream_callee, Role::UpStep, Role::UpCommit, 1),
            Obligation {
                id: stream_transition.into(),
                entry: Role::UpStep,
                offset: 0,
                length: None,
                claim: Claim::Transition {
                    lemma: crate::stream_proof::Lemma::StepBackedge,
                    case: 0,
                },
            },
        ];
        let Decision::Evidence { format, steps, .. } = produce(&obligations).unwrap() else {
            panic!("synthetic contract obligations are valid");
        };
        assert_eq!(format, EVIDENCE_FORMAT);
        // The callee-contract proof steps are independently auditable. The
        // synthetic final transition itself is not: native stream transitions
        // are now inside the machine-checked slice, so its hint-less generated
        // assumption is correctly rejected rather than accepted as evidence.
        let audited = obligations.len() - 1;
        check(
            &native_stream_shell(),
            &obligations[..audited],
            &[],
            &steps[..audited],
        )
        .unwrap();
        assert!(check(&native_stream_shell(), &obligations, &[], &steps).is_err());

        let nested = steps
            .iter()
            .find(|step| step.obligation == "up_commit.length-1.callee-up_span")
            .unwrap();
        let Rule::VerifiedCallee { witness, .. } = &nested.rule else {
            panic!("callee fact uses verified_callee");
        };
        assert_eq!(witness.role, Role::UpSpan);
        assert_eq!(witness.prefix, "up_span.length-1.");
        assert_eq!(witness.count, 1);

        let stream = steps
            .iter()
            .find(|step| step.obligation == stream_callee)
            .unwrap();
        let Rule::VerifiedCallee { witness, .. } = &stream.rule else {
            panic!("stream callee fact uses verified_callee");
        };
        assert_eq!(witness.role, Role::UpCommit);
        assert_eq!(witness.prefix, "up_commit.length-1.");
        assert_eq!(witness.count, 4);

        let transition = steps.last().unwrap();
        assert_eq!(transition.depends_on, [stream_callee.to_owned()]);
        let serialized = serde_json::to_value(&steps[0]).unwrap();
        assert_eq!(serialized["depends_on"], json!([]));
    }

    fn word_steps() -> (Vec<Obligation>, Vec<Step>) {
        let word = |id: &str| Obligation {
            id: id.into(),
            entry: Role::Add,
            offset: 0,
            length: None,
            claim: Claim::Word {
                actual: Word::sum(),
                expected: Word::sum(),
            },
        };
        let obligations = vec![word("a"), word("b")];
        let Decision::Evidence { steps, .. } = produce(&obligations).unwrap() else {
            panic!("equal words produce evidence");
        };
        (obligations, steps)
    }

    #[test]
    fn dependency_validation_rejects_bad_edges() {
        let (obligations, mut steps) = word_steps();
        steps[1].depends_on = vec!["a".into(), "a".into()];
        let error = check(&empty_program(), &obligations, &[], &steps).unwrap_err();
        assert!(error.contains("duplicate dependency"), "{error}");

        let (_, mut steps) = word_steps();
        steps[1].depends_on = vec!["missing".into()];
        let error = check(&empty_program(), &obligations, &[], &steps).unwrap_err();
        assert!(error.contains("unknown dependency"), "{error}");

        let (_, mut steps) = word_steps();
        steps[0].depends_on = vec!["a".into()];
        let error = check(&empty_program(), &obligations, &[], &steps).unwrap_err();
        assert!(error.contains("depends on itself"), "{error}");

        let (_, mut steps) = word_steps();
        steps[0].depends_on = vec!["b".into()];
        steps[1].depends_on = vec!["a".into()];
        let error = check(&empty_program(), &obligations, &[], &steps).unwrap_err();
        assert!(error.contains("cycle"), "{error}");

        let (_, mut steps) = word_steps();
        steps[1].depends_on = vec!["a".into()];
        steps.swap(0, 1);
        let error = check(&empty_program(), &obligations, &[], &steps).unwrap_err();
        assert!(error.contains("does not precede"), "{error}");
    }

    #[test]
    fn callee_witness_tampering_is_rejected() {
        let (obligations, steps) = contract_and_caller();
        check(&empty_program(), &obligations, &[], &steps).unwrap();

        for mutate in [
            (|witness: &mut CalleeWitness| witness.count += 1) as fn(&mut CalleeWitness),
            |witness| witness.digest.clear(),
            |witness| witness.prefix = "copy.length-1.".into(),
        ] {
            let mut steps = steps.clone();
            let Rule::VerifiedCallee { witness, .. } = &mut steps[2].rule else {
                panic!("caller fact uses verified_callee");
            };
            mutate(witness);
            let error = check(&empty_program(), &obligations, &[], &steps).unwrap_err();
            assert!(error.contains("callee-contract witness"), "{error}");
        }
    }

    #[test]
    fn wasi_errno_case_evidence_is_exact_and_mismatches_replay_their_errno() {
        let errno = Errno::new(1).unwrap();
        let expected = WasiOutcome::expected_fixed_stdout(errno);
        let obligation = |actual| Obligation {
            id: "wasi_start.errno-1.fd-write-errno-guard".into(),
            entry: Role::WasiStart,
            offset: 103,
            length: None,
            claim: Claim::WasiErrnoCase {
                errno,
                actual,
                expected: expected.clone(),
            },
        };

        let obligations = vec![obligation(expected.clone())];
        let Decision::Evidence { steps, .. } = produce(&obligations).unwrap() else {
            panic!("the exact errno outcome produces evidence");
        };
        check(&empty_program(), &obligations, &[], &steps).unwrap();
        assert_eq!(
            serde_json::to_value(&steps[0].rule).unwrap(),
            json!({
                "rule": "checked_wasi_errno_case",
                "errno": 1,
                "outcome": {
                    "host_events": [{
                        "event": "wasi_fd_write",
                        "fd": 1,
                        "iovs": 0,
                        "iovs_len": 2,
                        "nwritten": 16,
                    }],
                    "termination": "trap",
                }
            })
        );
        let request = ProverRequest::encode(&obligations).unwrap();
        assert_eq!(request.decode().unwrap(), obligations);

        let mut wrong = expected.clone();
        wrong.host_events[0] = crate::wasi::HostEvent::WasiFdWrite {
            fd: 2,
            iovs: 0,
            iovs_len: 1,
            nwritten: 8,
        };
        let obligations = vec![obligation(wrong)];
        let Decision::Counterexample { obligation, input } = produce(&obligations).unwrap() else {
            panic!("a changed errno-case outcome must be refuted");
        };
        assert_eq!(obligation, "wasi_start.errno-1.fd-write-errno-guard");
        assert_eq!(input, Input::WasiStdout { errno });
        let diagnostic = counterexample(&obligations, &obligation, &input).unwrap();
        assert_eq!(diagnostic.status, Status::Refuted);
        assert!(diagnostic.message.contains("errno 1"), "{diagnostic:?}");
        assert!(diagnostic.message.contains("\"fd\":2"), "{diagnostic:?}");
        assert!(
            counterexample(
                &obligations,
                &obligation,
                &Input::WasiStdout { errno: Errno::ZERO }
            )
            .is_err()
        );

        for mutate in [0usize, 1] {
            let mut forged = steps.clone();
            let Rule::CheckedWasiErrnoCase {
                errno: rule_errno,
                outcome,
            } = &mut forged[0].rule
            else {
                panic!("errno case uses checked_wasi_errno_case");
            };
            if mutate == 0 {
                *rule_errno = Errno::ZERO;
            } else {
                outcome.termination = crate::wasi::Termination::Return;
            }
            let error = check(&empty_program(), &obligations, &[], &forged).unwrap_err();
            assert!(
                error.contains("invalid proof step")
                    || error.contains("stream term table contains an unused entry"),
                "{error}"
            );
        }
    }

    fn bv_obligation(id: &str, actual: Bv, expected: Bv) -> Obligation {
        Obligation {
            id: id.into(),
            entry: Role::AvgSpan,
            offset: 0,
            length: Some(2),
            claim: Claim::BvByte { actual, expected },
        }
    }

    fn compact_bv_case() -> (Vec<Obligation>, Vec<Bv>, Vec<Step>) {
        let suffix = Bv::atom8(Region::Output, 0);
        let average = crate::bits::png_average_output(0);
        let obligations = vec![
            bv_obligation(
                "avg_span.length-1.bv-byte-0",
                suffix.clone(),
                suffix.clone(),
            ),
            bv_obligation("avg_span.length-1.bv-byte-1", suffix.clone(), suffix),
            bv_obligation("avg_span.length-1.bv-byte-2", average.clone(), average),
        ];
        let Decision::Evidence {
            format,
            bitvectors,
            steps,
            ..
        } = produce(&obligations).unwrap()
        else {
            panic!("equal nonlinear bitvectors produce evidence");
        };
        assert_eq!(format, EVIDENCE_FORMAT);
        (obligations, bitvectors, steps)
    }

    #[test]
    fn compact_bv_evidence_shares_canonical_dags_and_resolves_exactly() {
        let (obligations, bitvectors, steps) = compact_bv_case();
        assert_eq!(bitvectors.len(), 2);
        assert_eq!(bitvectors[0], Bv::atom8(Region::Output, 0));
        assert_eq!(bitvectors[1], crate::bits::png_average_output(0));
        let references: Vec<usize> = steps
            .iter()
            .map(|step| match step.rule {
                Rule::SameBvByte { bitvector, .. } => bitvector,
                _ => panic!("synthetic obligations use same_bv_byte"),
            })
            .collect();
        assert_eq!(references, [0, 0, 1]);
        check(&empty_program(), &obligations, &bitvectors, &steps).unwrap();
        assert_eq!(
            serde_json::to_value(&steps[0].rule).unwrap(),
            json!({"rule":"same_bv_byte","width":8,"bitvector":0})
        );
    }

    /// The producer upgrade, end to end: an obligation whose sides are
    /// semantically equal but structurally distinct could previously only
    /// be skipped after a futile counterexample search.  produce() now
    /// decides the equality exactly, emits certificate-backed evidence,
    /// and the solverless audit accepts it.
    #[test]
    fn produce_certifies_semantic_equality_structural_equality_misses() {
        let x = Bv::atom8(Region::Input, 0).zext32().unwrap();
        let y = Bv::atom8(Region::Input, 1).zext32().unwrap();
        let z = Bv::atom8(Region::Input, 2).zext32().unwrap();
        let xy_z = Bv::add32(&Bv::add32(&x, &y).unwrap(), &z).unwrap();
        let x_yz = Bv::add32(&x, &Bv::add32(&y, &z).unwrap()).unwrap();
        let actual = xy_z.trunc8().unwrap();
        let expected = x_yz.trunc8().unwrap();
        let obligations = vec![bv_obligation("assoc.case", actual, expected)];
        let Decision::Evidence {
            bitvectors, steps, ..
        } = produce(&obligations).expect("certified evidence")
        else {
            panic!("certificate path produces evidence");
        };
        assert!(
            matches!(steps[0].rule, Rule::CertifiedBvByte { width: 8, .. }),
            "the rule is certificate-backed"
        );
        check(&empty_program(), &obligations, &bitvectors, &steps).unwrap();

        // Genuinely unequal obligations still refute through the
        // counterexample path, never through a certificate.
        let different = Bv::atom8(Region::Input, 3)
            .zext32()
            .unwrap()
            .trunc8()
            .unwrap();
        let wrong = vec![bv_obligation(
            "assoc.wrong",
            x_yz.trunc8().unwrap(),
            different,
        )];
        match produce(&wrong) {
            Ok(Decision::Counterexample { .. }) | Err(_) => {}
            Ok(_) => panic!("inequality must not produce evidence"),
        }
    }

    /// The certificate-backed equality rule, end to end through audit:
    /// truncated addition reassociations are structurally different DAGs
    /// - no SameBvByte witness can exist for them - yet they are the same
    /// function, and the independently checked certificate proves it with
    /// the audit staying solverless.
    #[test]
    fn certified_bv_byte_rule_accepts_certificate_backed_equality() {
        let x = Bv::atom8(Region::Input, 0).zext32().unwrap();
        let y = Bv::atom8(Region::Input, 1).zext32().unwrap();
        let z = Bv::atom8(Region::Input, 2).zext32().unwrap();
        let xy_z = Bv::add32(&Bv::add32(&x, &y).unwrap(), &z).unwrap();
        let x_yz = Bv::add32(&x, &Bv::add32(&y, &z).unwrap()).unwrap();
        let actual = xy_z.trunc8().unwrap();
        let expected = x_yz.trunc8().unwrap();
        assert_ne!(actual, expected, "structurally distinct reassociations");
        let certificate =
            crate::bitsbridge::generate_certificate(&actual, &expected).expect("theorem");
        let obligations = vec![bv_obligation("cert.case", actual.clone(), expected.clone())];
        let steps = vec![Step {
            obligation: "cert.case".into(),
            entry: Role::AvgSpan,
            offset: 0,
            length: Some(2),
            depends_on: Vec::new(),
            rule: Rule::CertifiedBvByte {
                width: 8,
                certificate: certificate.clone(),
            },
        }];
        check(&empty_program(), &obligations, &[], &steps).unwrap();

        // A tampered certificate no longer derives the empty clause.
        let mut forged = steps.clone();
        let Rule::CertifiedBvByte {
            certificate: text, ..
        } = &mut forged[0].rule
        else {
            panic!("certified rule");
        };
        *text = text.replacen("l ", "l -", 1);
        let error = check(&empty_program(), &obligations, &[], &forged).unwrap_err();
        assert!(error.contains("invalid proof step"), "{error}");

        // A certificate for a DIFFERENT equality fails the input-clause
        // comparison even though it is a genuine certificate of something.
        let other = crate::bitsbridge::generate_certificate(&actual, &actual).unwrap();
        let mut mismatched = steps.clone();
        let Rule::CertifiedBvByte {
            certificate: text, ..
        } = &mut mismatched[0].rule
        else {
            panic!("certified rule");
        };
        *text = other;
        let error = check(&empty_program(), &obligations, &[], &mismatched).unwrap_err();
        assert!(error.contains("invalid proof step"), "{error}");

        // And no certificate can exist for genuinely unequal expressions:
        // generation itself must refuse.
        let different = Bv::atom8(Region::Input, 3)
            .zext32()
            .unwrap()
            .trunc8()
            .unwrap();
        assert!(crate::bitsbridge::generate_certificate(&actual, &different).is_err());
    }

    #[test]
    fn shared_bv_table_entry_reference_order_duplicate_and_unused_tampering_is_rejected() {
        let (obligations, bitvectors, steps) = compact_bv_case();
        check(&empty_program(), &obligations, &bitvectors, &steps).unwrap();

        // Changing the DAG behind a reference changes the resolved witness and
        // cannot prove the independently regenerated obligation expression.
        let mut changed_table = bitvectors.clone();
        changed_table[0] = Bv::atom8(Region::Output, 1);
        let error = check(&empty_program(), &obligations, &changed_table, &steps).unwrap_err();
        assert!(error.contains("invalid proof step"), "{error}");

        // Retargeting a reference at another well-formed entry is not an alias
        // for the obligated expression.
        let mut changed_steps = steps.clone();
        let Rule::SameBvByte { bitvector, .. } = &mut changed_steps[1].rule else {
            panic!("same_bv_byte");
        };
        *bitvector = 1;
        let error = check(&empty_program(), &obligations, &bitvectors, &changed_steps).unwrap_err();
        assert!(error.contains("invalid proof step"), "{error}");

        // Duplicate entries would let two different indexes denote the same
        // canonical expression and are rejected before proof-rule checking.
        let mut duplicate = bitvectors.clone();
        duplicate[1] = duplicate[0].clone();
        let error = check(&empty_program(), &obligations, &duplicate, &steps).unwrap_err();
        assert!(
            error.contains("duplicate nonlinear bitvector table entry"),
            "{error}"
        );

        // A logically equivalent renumbering is still noncanonical: the table
        // must be in first-use order. Swap the entries and compensate every
        // reference; validation must reject the reordered encoding anyway.
        let mut reordered = bitvectors.clone();
        reordered.swap(0, 1);
        let mut renumbered = steps.clone();
        for step in &mut renumbered {
            let Rule::SameBvByte { bitvector, .. } = &mut step.rule else {
                panic!("same_bv_byte");
            };
            *bitvector = 1 - *bitvector;
        }
        let error = check(&empty_program(), &obligations, &reordered, &renumbered).unwrap_err();
        assert!(
            error.contains("noncanonical nonlinear bitvector table ordering"),
            "{error}"
        );

        let mut unused = bitvectors.clone();
        unused.push(Bv::atom8(Region::Output, 2));
        let error = check(&empty_program(), &obligations, &unused, &steps).unwrap_err();
        assert!(error.contains("unused entry"), "{error}");

        let mut outside = steps.clone();
        let Rule::SameBvByte { bitvector, .. } = &mut outside[0].rule else {
            panic!("same_bv_byte");
        };
        *bitvector = bitvectors.len();
        let error = check(&empty_program(), &obligations, &bitvectors, &outside).unwrap_err();
        assert!(error.contains("outside the table"), "{error}");
    }

    #[test]
    fn compact_prover_request_roundtrips_and_rejects_noncanonical_tables() {
        let first = crate::bits::png_average_output(0);
        let second = crate::bits::png_average_output(1);
        let suffix = Bv::atom8(Region::Output, 0);
        let obligations = vec![
            bv_obligation("avg.length-1.byte-0", first.clone(), first.clone()),
            bv_obligation("avg.length-2.byte-1", first.clone(), second.clone()),
            bv_obligation("avg.length-2.byte-2", suffix.clone(), suffix.clone()),
        ];
        let request = ProverRequest::encode(&obligations).unwrap();
        assert_eq!(request.schema, PROVER_REQUEST_SCHEMA);
        assert_eq!(
            request.bitvectors,
            [first.clone(), second.clone(), suffix.clone()]
        );
        assert_eq!(request.decode().unwrap(), obligations);

        let wire = serde_json::to_value(&request).unwrap();
        assert_eq!(
            wire["obligations"][0]["claim"],
            json!({"relation":"bv_byte","actual":0})
        );
        assert_eq!(
            wire["obligations"][1]["claim"],
            json!({"relation":"bv_byte","actual":0,"expected":1})
        );
        assert_eq!(
            wire["obligations"][2]["claim"],
            json!({"relation":"bv_byte","actual":2})
        );
        let encoded = serde_json::to_vec(&request).unwrap();
        let reparsed: ProverRequest = serde_json::from_slice(&encoded).unwrap();
        assert_eq!(reparsed, request);
        assert_eq!(reparsed.decode().unwrap(), obligations);

        let mut wrong_schema = request.clone();
        wrong_schema.schema = "amber-machine-prover-request-v8".into();
        assert!(wrong_schema.decode().is_err());
        wrong_schema.schema = "amber-machine-prover-request-v7".into();
        assert!(wrong_schema.decode().is_err());

        let mut duplicate = request.clone();
        duplicate.bitvectors[1] = duplicate.bitvectors[0].clone();
        let error = duplicate.decode().unwrap_err();
        assert!(
            error.contains("duplicate nonlinear bitvector table entry"),
            "{error}"
        );

        let mut outside = request.clone();
        let CompactClaim::BvByte { actual, .. } = &mut outside.obligations[0].claim else {
            panic!("compact bv claim");
        };
        *actual = request.bitvectors.len();
        let error = outside.decode().unwrap_err();
        assert!(error.contains("outside the table"), "{error}");

        let mut wide = request.clone();
        wide.bitvectors[0] = Bv::const32(0);
        let error = wide.decode().unwrap_err();
        assert!(error.contains("width-8 bitvector"), "{error}");

        let mut unused = request.clone();
        unused.bitvectors.push(Bv::atom8(Region::Output, 3));
        let error = unused.decode().unwrap_err();
        assert!(error.contains("unused entry"), "{error}");

        // Renumber references to match a permuted table. The encoding is still
        // noncanonical because first use must introduce entries as 0,1,2,....
        let mut reordered = request.clone();
        reordered.bitvectors.swap(0, 1);
        for obligation in &mut reordered.obligations {
            let CompactClaim::BvByte { actual, expected } = &mut obligation.claim else {
                panic!("compact bv claim");
            };
            *actual = match *actual {
                0 => 1,
                1 => 0,
                other => other,
            };
            *expected = match *expected {
                0 => 1,
                1 => 0,
                other => other,
            };
        }
        let error = reordered.decode().unwrap_err();
        assert!(
            error.contains("noncanonical nonlinear bitvector table ordering"),
            "{error}"
        );

        let mut redundant = serde_json::to_value(&request).unwrap();
        redundant["obligations"][0]["claim"]["expected"] = json!(0);
        assert!(serde_json::from_value::<ProverRequest>(redundant).is_err());

        // Noncanonical DAGs inside table entries are rejected by the strict
        // bitvector deserializer before any obligation expansion or proof use.
        let mut malformed = serde_json::to_value(&request).unwrap();
        malformed["bitvectors"][0] = json!({"width":8,"nodes":[[2,0,0],[3,0],[6,1]]});
        assert!(serde_json::from_value::<ProverRequest>(malformed).is_err());
    }

    fn check_fixture(fixture: &StreamEvidenceFixture) -> Answer<()> {
        check_with_stream_tables(
            &fixture.0, &fixture.1, &fixture.2, &fixture.3, &fixture.4, &fixture.5,
        )
    }

    fn remap_body(
        body: &crate::stream_proof::StreamWitnessBody,
        map: impl Fn(usize) -> usize + Copy,
    ) -> crate::stream_proof::StreamWitnessBody {
        use crate::stream_proof::MapStreamTerms;
        match body {
            crate::stream_proof::StreamWitnessBody::Wasm(witness) => {
                crate::stream_proof::StreamWitnessBody::Wasm(
                    witness
                        .clone()
                        .try_map_terms(&mut |index| {
                            Ok::<usize, std::convert::Infallible>(map(index))
                        })
                        .unwrap(),
                )
            }
            crate::stream_proof::StreamWitnessBody::Native(witness) => {
                crate::stream_proof::StreamWitnessBody::Native(
                    witness
                        .clone()
                        .try_map_terms(&mut |index| {
                            Ok::<usize, std::convert::Infallible>(map(index))
                        })
                        .unwrap(),
                )
            }
        }
    }

    fn renumber_body_zero_one(
        body: &crate::stream_proof::StreamWitnessBody,
    ) -> crate::stream_proof::StreamWitnessBody {
        remap_body(body, |index| match index {
            0 => 1,
            1 => 0,
            other => other,
        })
    }

    fn replace_term_reference(
        body: &mut crate::stream_proof::StreamWitnessBody,
        from: usize,
        to: usize,
    ) {
        *body = remap_body(body, |index| if index == from { to } else { index });
    }

    #[test]
    fn scalar_stream_witnesses_cover_transitions_rank_and_compressed_tables() {
        for (fixture, wasm) in [
            (scalar_wasm_stream_evidence(), true),
            (scalar_native_stream_evidence(), false),
        ] {
            check_fixture(&fixture).unwrap();
            let steps = &fixture.5;
            let checked: Vec<_> = steps
                .iter()
                .filter(|step| {
                    if wasm {
                        matches!(step.rule, Rule::CheckedWasmTransition { .. })
                    } else {
                        matches!(step.rule, Rule::CheckedNativeTransition { .. })
                    }
                })
                .collect();
            assert_eq!(checked.len(), 78);
            for (prefix, count) in [
                ("up_requirements.Requirements.", 1),
                ("up_init.InitCases.", 4),
                ("up_reset.ResetEstablishes.", 1),
                ("up_step.StepEntry.", 8),
                ("up_step.StepExit.", 56),
                ("up_step.StepBackedge.", 8),
            ] {
                assert_eq!(
                    checked
                        .iter()
                        .filter(|step| step.obligation.starts_with(prefix))
                        .count(),
                    count,
                    "{prefix}"
                );
            }
            assert_eq!(
                steps
                    .iter()
                    .filter(|step| matches!(step.rule, Rule::CheckedStreamRank { .. }))
                    .count(),
                1
            );
            assert!(
                steps
                    .iter()
                    .all(|step| !matches!(step.rule, Rule::AssumedTransition { .. }))
            );
            assert!(!fixture.3.is_empty(), "stream term table is populated");
            assert!(
                fixture.4.len() < checked.len(),
                "context-free witness bodies are shared: {} bodies for {} references",
                fixture.4.len(),
                checked.len()
            );
        }
    }

    #[test]
    fn vector_native_stream_witnesses_cover_all_transitions_and_mixed_rank() {
        let fixture = vector_native_stream_evidence();
        check_fixture(&fixture).unwrap();
        let checked = fixture
            .5
            .iter()
            .filter(|step| matches!(step.rule, Rule::CheckedNativeTransition { .. }))
            .count();
        assert_eq!(checked, 1038);
        let rank = fixture
            .5
            .iter()
            .find(|step| step.obligation == "up_step.StepRank.0")
            .unwrap();
        let Rule::CheckedStreamRank { witness, .. } = &rank.rule else {
            panic!("mixed vector rank is machine-checked")
        };
        assert_eq!(
            witness
                .iter()
                .map(|certificate| certificate.span)
                .collect::<Vec<_>>(),
            [1, 16]
        );
        assert_eq!(rank.depends_on.len(), 129);
        assert!(
            rank.depends_on
                .contains(&"up_step.StepBackedge.960".to_owned())
        );
        assert!(
            fixture
                .5
                .iter()
                .all(|step| !matches!(step.rule, Rule::AssumedTransition { .. }))
        );
    }

    #[test]
    fn vector_composition_lane_terms_spans_alignment_and_transplants_are_exact() {
        use crate::stream_proof::{CompactNativeTransitionWitness, StreamWitnessBody, Term};
        let fixture = vector_native_stream_evidence();
        let wide_index = witness_index(&fixture.5, "up_step.StepBackedge.960");
        let StreamWitnessBody::Native(wide_body) = &fixture.4[wide_index] else {
            panic!("wide backedge uses a native witness")
        };
        let wide = wide_body
            .steps
            .iter()
            .find_map(|step| step.callee.as_ref())
            .expect("span-16 backedge has vector composition evidence");
        assert_eq!(wide.writes.len(), 32);
        let mut lane_indexes = BTreeSet::new();
        let mut addresses = BTreeSet::new();
        for write in &wide.writes {
            addresses.insert((write.address, write.role));
            match fixture.3[write.value] {
                Term::ByteSum { .. } => {
                    lane_indexes.insert(0);
                }
                Term::ByteSumLane { lane, .. } => {
                    lane_indexes.insert(lane);
                }
                ref other => panic!("vector composition value is not a lane byte sum: {other:?}"),
            }
        }
        assert_eq!(lane_indexes, (0..16).collect::<BTreeSet<_>>());
        assert_eq!(addresses.len(), 32);
        // Addresses remain dynamic `base + processed/col + lane` terms. There
        // is no divisibility predicate or aligned-base alternative: movdqu is
        // validated as unaligned byte-wise vector memory.
        assert!(
            wide.writes
                .iter()
                .all(|write| matches!(fixture.3[write.address], Term::Ptr(_, _, Some(_))))
        );

        let scalar_index = witness_index(&fixture.5, "up_step.StepBackedge.0");
        let StreamWitnessBody::Native(scalar_body) = &fixture.4[scalar_index] else {
            panic!("span-1 vector-artifact backedge uses a native witness")
        };
        let scalar = scalar_body
            .steps
            .iter()
            .find_map(|step| step.callee.as_ref())
            .expect("span-1 backedge has composition evidence");
        assert_eq!(scalar.writes.len(), 2);
        assert!(
            scalar
                .writes
                .iter()
                .all(|write| matches!(fixture.3[write.value], Term::ByteSum { .. }))
        );

        // Reordering simultaneous canonical lane writes is not accepted: the
        // checker independently enumerates the exact lane footprint order.
        let mut reordered = fixture.clone();
        {
            let body: &mut CompactNativeTransitionWitness = checked_native_witness_mut(
                &mut reordered.4,
                &reordered.5,
                "up_step.StepBackedge.960",
            );
            let callee = body
                .steps
                .iter_mut()
                .find_map(|step| step.callee.as_mut())
                .unwrap();
            callee.writes.swap(0, 1);
        }
        assert!(check_fixture(&reordered).is_err());

        // A span-16 composition cannot be transplanted onto a span-1 backedge.
        let mut transplanted = fixture.clone();
        for step in &mut transplanted.5 {
            if step.obligation == "up_step.StepBackedge.0"
                && let Rule::CheckedNativeTransition { lemma, case, .. } = step.rule
            {
                step.rule = Rule::CheckedNativeTransition {
                    lemma,
                    case,
                    witness: wide_index,
                };
            }
        }
        assert!(check_fixture(&transplanted).is_err());

        // Moving one output write to another lane term is a lane-independence
        // violation, not a benign renumbering of equivalent byte sums.
        let mut lane_mutated = fixture.clone();
        {
            let body = checked_native_witness_mut(
                &mut lane_mutated.4,
                &lane_mutated.5,
                "up_step.StepBackedge.960",
            );
            let callee = body
                .steps
                .iter_mut()
                .find_map(|step| step.callee.as_mut())
                .unwrap();
            assert_ne!(callee.writes[1].value, callee.writes[2].value);
            callee.writes[1].value = callee.writes[2].value;
        }
        assert!(check_fixture(&lane_mutated).is_err());
    }

    #[test]
    fn vector_subtraction_and_unknown_outer_dispatch_fail_closed() {
        let fixture = vector_native_stream_evidence();

        let mut subtractive = fixture.0.clone();
        let Program::Native(entries) = &mut subtractive else {
            panic!("vector fixture is native")
        };
        for (op, _) in entries
            .get_mut(&Role::UpSpan)
            .expect("vector artifact has up_span")
            .values_mut()
        {
            if matches!(op, crate::native::Op::VectorAdd { subtract: false }) {
                *op = crate::native::Op::VectorAdd { subtract: true };
            }
        }
        assert!(
            check_with_stream_tables(
                &subtractive,
                &fixture.1,
                &fixture.2,
                &fixture.3,
                &fixture.4,
                &fixture.5,
            )
            .is_err()
        );

        let mut unknown_dispatch = fixture.0.clone();
        let Program::Native(entries) = &mut unknown_dispatch else {
            panic!("vector fixture is native")
        };
        for (op, _) in entries
            .get_mut(&Role::UpStep)
            .expect("vector artifact has up_step")
            .values_mut()
        {
            if *op == crate::native::Op::Stream("mov ecx, 16") {
                *op = crate::native::Op::Stream("mov ecx, 15");
            }
        }
        assert!(
            check_with_stream_tables(
                &unknown_dispatch,
                &fixture.1,
                &fixture.2,
                &fixture.3,
                &fixture.4,
                &fixture.5,
            )
            .is_err()
        );
    }

    #[test]
    fn vector_mixed_rank_certificates_and_dependencies_are_complete() {
        let fixture = vector_native_stream_evidence();
        let rank_index = fixture
            .5
            .iter()
            .position(|step| step.obligation == "up_step.StepRank.0")
            .unwrap();

        let mut missing_certificate = fixture.clone();
        let Rule::CheckedStreamRank { witness, .. } = &mut missing_certificate.5[rank_index].rule
        else {
            panic!("vector rank is checked")
        };
        witness.retain(|certificate| certificate.span == 1);
        assert!(check_fixture(&missing_certificate).is_err());

        let mut missing_dependency = fixture.clone();
        missing_dependency.5[rank_index]
            .depends_on
            .retain(|dependency| dependency != "up_step.StepBackedge.960");
        assert!(check_fixture(&missing_dependency).is_err());
    }

    #[test]
    fn compressed_witness_bodies_are_context_free_and_location_free_on_the_wire() {
        let fixture = scalar_wasm_stream_evidence();
        let body = serde_json::to_value(&fixture.4[0]).unwrap();
        let text = body.to_string();
        for forbidden in [
            "\"role\"",
            "\"lemma\"",
            "\"case\"",
            "\"entry_pc\"",
            "\"entry_offset\"",
            "\"next_pc\"",
            "\"target_pc\"",
            "\"target_offset\"",
        ] {
            assert!(!text.contains(forbidden), "{forbidden} in {text}");
        }
        let native = scalar_native_stream_evidence();
        let composition = native
            .4
            .iter()
            .filter_map(|body| match body {
                crate::stream_proof::StreamWitnessBody::Native(witness) => Some(witness),
                _ => None,
            })
            .flat_map(|witness| witness.steps.iter())
            .any(|step| step.callee.is_some());
        assert!(
            composition,
            "native composition is encoded through the witness table"
        );
    }

    fn witness_index(steps: &[Step], obligation: &str) -> usize {
        let step = steps
            .iter()
            .find(|step| step.obligation == obligation)
            .unwrap();
        match step.rule {
            Rule::CheckedWasmTransition { witness, .. }
            | Rule::CheckedNativeTransition { witness, .. } => witness,
            _ => panic!("{obligation} is not a checked stream transition"),
        }
    }

    fn mutate_first_term_reference(
        body: &mut crate::stream_proof::StreamWitnessBody,
        mutate: impl FnOnce(&mut usize),
    ) {
        match body {
            crate::stream_proof::StreamWitnessBody::Wasm(witness) => {
                for write in witness.writes.iter_mut() {
                    mutate(&mut write.value);
                    return;
                }
                for step in witness.steps.iter_mut() {
                    if let Some(write) = step.local_writes.first_mut() {
                        mutate(&mut write.value);
                        return;
                    }
                }
                panic!("Wasm witness body has no mutable term reference")
            }
            crate::stream_proof::StreamWitnessBody::Native(witness) => {
                for write in witness.writes.iter_mut() {
                    mutate(&mut write.value);
                    return;
                }
                for step in witness.steps.iter_mut() {
                    if let Some(write) = step.registers.first_mut() {
                        mutate(&mut write.value);
                        return;
                    }
                }
                panic!("native witness body has no mutable term reference")
            }
        }
    }

    #[test]
    fn stream_witness_table_duplicate_unused_out_of_range_and_permutation_are_rejected() {
        let fixture = scalar_wasm_stream_evidence();
        check_fixture(&fixture).unwrap();

        let mut duplicate = fixture.clone();
        duplicate.4.push(duplicate.4[0].clone());
        let error = check_fixture(&duplicate).unwrap_err();
        assert!(
            error.contains("duplicate stream witness table entry"),
            "{error}"
        );

        let mut unused = fixture.clone();
        let crate::stream_proof::StreamWitnessBody::Wasm(extra) = &mut unused.4[0] else {
            panic!("Wasm fixture")
        };
        let mut extra = extra.clone();
        extra.steps.pop();
        unused
            .4
            .push(crate::stream_proof::StreamWitnessBody::Wasm(extra));
        let error = check_fixture(&unused).unwrap_err();
        assert!(
            error.contains("stream witness table contains an unused entry"),
            "{error}"
        );

        let mut outside = fixture.clone();
        let index = witness_index(&outside.5, "up_init.InitCases.0");
        for step in &mut outside.5 {
            if let Rule::CheckedWasmTransition {
                lemma,
                case,
                witness,
            } = step.rule
                && witness == index
            {
                step.rule = Rule::CheckedWasmTransition {
                    lemma,
                    case,
                    witness: outside.4.len(),
                };
                break;
            }
        }
        let error = check_fixture(&outside).unwrap_err();
        assert!(error.contains("stream witness table reference"), "{error}");

        if fixture.4.len() >= 2 {
            let mut permuted = fixture.clone();
            permuted.4.swap(0, 1);
            for step in &mut permuted.5 {
                if let Rule::CheckedWasmTransition {
                    lemma,
                    case,
                    witness,
                } = step.rule
                {
                    step.rule = Rule::CheckedWasmTransition {
                        lemma,
                        case,
                        witness: match witness {
                            0 => 1,
                            1 => 0,
                            other => other,
                        },
                    };
                }
            }
            let error = check_fixture(&permuted).unwrap_err();
            assert!(
                error.contains("noncanonical stream witness table ordering"),
                "{error}"
            );
        }
    }

    #[test]
    fn stream_term_table_duplicate_unused_out_of_range_permutation_and_substitution_are_rejected() {
        let fixture = scalar_wasm_stream_evidence();
        check_fixture(&fixture).unwrap();

        let mut duplicate = fixture.clone();
        duplicate.3.push(duplicate.3[0]);
        let error = check_fixture(&duplicate).unwrap_err();
        assert!(
            error.contains("duplicate stream term table entry"),
            "{error}"
        );

        let mut unused = fixture.clone();
        unused.3.push(crate::stream_proof::Term::Saved(999));
        let error = check_fixture(&unused).unwrap_err();
        assert!(
            error.contains("stream term table contains an unused entry"),
            "{error}"
        );

        let mut outside = fixture.clone();
        let term_len = outside.3.len();
        let target = outside
            .4
            .iter_mut()
            .find(|body| match body {
                crate::stream_proof::StreamWitnessBody::Wasm(witness) => !witness.writes.is_empty(),
                crate::stream_proof::StreamWitnessBody::Native(witness) => {
                    !witness.writes.is_empty()
                }
            })
            .expect("a compressed witness has a final write term reference");
        mutate_first_term_reference(target, |reference| {
            *reference = term_len;
        });
        let error = check_fixture(&outside).unwrap_err();
        assert!(error.contains("stream term table reference"), "{error}");

        if fixture.3.len() >= 2 {
            let mut permuted = fixture.clone();
            permuted.3.swap(0, 1);
            for body in &mut permuted.4 {
                *body = renumber_body_zero_one(body);
            }
            let error = check_fixture(&permuted).unwrap_err();
            assert!(
                error.contains("noncanonical stream term table ordering"),
                "{error}"
            );
        }

        let col = fixture
            .3
            .iter()
            .position(|term| *term == crate::stream_proof::Term::V(crate::stream_proof::Var::Col));
        let width = fixture.3.iter().position(|term| {
            *term == crate::stream_proof::Term::V(crate::stream_proof::Var::Width)
        });
        if let (Some(col), Some(width)) = (col, width) {
            let mut substituted = fixture.clone();
            for body in &mut substituted.4 {
                replace_term_reference(body, col, width);
            }
            let error = check_fixture(&substituted).unwrap_err();
            assert!(
                error.contains("invalid proof step")
                    || error.contains("stream term table contains an unused entry"),
                "{error}"
            );
        } else {
            panic!("scalar stream proof contains col and width terms");
        }
    }

    #[test]
    fn scalar_wasm_stream_witness_tampering_is_rejected() {
        let fixture = scalar_wasm_stream_evidence();
        let body_index = fixture
            .4
            .iter()
            .position(|body| match body {
                crate::stream_proof::StreamWitnessBody::Wasm(witness) => witness
                    .steps
                    .iter()
                    .any(|step| !step.local_writes.is_empty() && step.stack.is_some()),
                _ => false,
            })
            .expect("some scalar Wasm witness has local and stack deltas");

        let mut duplicate = fixture.clone();
        {
            let crate::stream_proof::StreamWitnessBody::Wasm(body) = &mut duplicate.4[body_index]
            else {
                panic!("Wasm fixture")
            };
            let step = body
                .steps
                .iter_mut()
                .find(|step| !step.local_writes.is_empty())
                .unwrap();
            let write = step.local_writes[0];
            step.local_writes.push(write);
        }
        assert!(check_fixture(&duplicate).is_err());

        let mut unsorted = fixture.clone();
        {
            let crate::stream_proof::StreamWitnessBody::Wasm(body) = &mut unsorted.4[body_index]
            else {
                panic!("Wasm fixture")
            };
            let step = body
                .steps
                .iter_mut()
                .find(|step| !step.local_writes.is_empty())
                .unwrap();
            let mut high = step.local_writes[0];
            high.index += 1;
            step.local_writes.push(high);
            step.local_writes.reverse();
        }
        assert!(check_fixture(&unsorted).is_err());

        let mut outside = fixture.clone();
        {
            let crate::stream_proof::StreamWitnessBody::Wasm(body) = &mut outside.4[body_index]
            else {
                panic!("Wasm fixture")
            };
            body.steps
                .iter_mut()
                .find_map(|step| step.local_writes.first_mut())
                .unwrap()
                .index = usize::MAX;
        }
        let error = check_fixture(&outside).unwrap_err();
        assert!(
            error.contains("outside the frame") || error.contains("invalid proof step"),
            "{error}"
        );

        let mut underflow = fixture.clone();
        {
            let crate::stream_proof::StreamWitnessBody::Wasm(body) = &mut underflow.4[body_index]
            else {
                panic!("Wasm fixture")
            };
            let delta = body
                .steps
                .iter_mut()
                .find_map(|step| step.stack.as_mut())
                .expect("selected witness has a stack delta");
            delta.pops = usize::MAX;
        }
        let error = check_fixture(&underflow).unwrap_err();
        assert!(error.contains("stack pop underflow"), "{error}");

        let mut pushes = fixture.clone();
        {
            let crate::stream_proof::StreamWitnessBody::Wasm(body) = &mut pushes.4[body_index]
            else {
                panic!("Wasm fixture")
            };
            let delta = body
                .steps
                .iter_mut()
                .find_map(|step| step.stack.as_mut())
                .unwrap();
            if delta.pushes.len() == 1 {
                delta.pushes.push(delta.pushes[0]);
            } else {
                delta.pushes.reverse();
            }
        }
        assert!(check_fixture(&pushes).is_err());
    }

    #[test]
    fn cross_case_and_cross_target_witness_transplants_are_rejected() {
        let fixture = scalar_wasm_stream_evidence();
        let donor = witness_index(&fixture.5, "up_init.InitCases.0");
        let mut transplanted = fixture.clone();
        for step in &mut transplanted.5 {
            if step.obligation == "up_reset.ResetEstablishes.0"
                && let Rule::CheckedWasmTransition { lemma, case, .. } = step.rule
            {
                step.rule = Rule::CheckedWasmTransition {
                    lemma,
                    case,
                    witness: donor,
                };
            }
        }
        assert!(check_fixture(&transplanted).is_err());

        let native = scalar_native_stream_evidence();
        let mut wrong_target = native.clone();
        wrong_target.4[witness_index(&wrong_target.5, "up_init.InitCases.0")] =
            fixture.4[witness_index(&fixture.5, "up_init.InitCases.0")].clone();
        assert!(check_fixture(&wrong_target).is_err());
    }

    #[test]
    fn scalar_native_stream_backedge_composition_tampering_is_rejected() {
        let fixture = scalar_native_stream_evidence();
        check_fixture(&fixture).unwrap();
        let backedge = "up_step.StepBackedge.0";

        let mut register_order = fixture.clone();
        {
            let mut reordered = false;
            for body in &mut register_order.4 {
                let crate::stream_proof::StreamWitnessBody::Native(witness) = body else {
                    continue;
                };
                if let Some(step) = witness
                    .steps
                    .iter_mut()
                    .find(|step| step.registers.len() > 1)
                {
                    step.registers.swap(0, 1);
                    reordered = true;
                    break;
                }
            }
            if !reordered {
                let witness =
                    checked_native_witness_mut(&mut register_order.4, &register_order.5, backedge);
                let step = witness
                    .steps
                    .iter_mut()
                    .find(|step| !step.registers.is_empty())
                    .expect("a native step writes a register");
                let write = step.registers[0].clone();
                step.registers.push(write);
            }
        }
        assert!(check_fixture(&register_order).is_err());

        let mut write_order = fixture.clone();
        {
            let body = checked_native_witness_mut(&mut write_order.4, &write_order.5, backedge);
            assert!(body.writes.len() > 1);
            body.writes.swap(0, 1);
        }
        assert!(check_fixture(&write_order).is_err());

        let mut composition = fixture.clone();
        {
            let body = checked_native_witness_mut(&mut composition.4, &composition.5, backedge);
            let callee = body
                .steps
                .iter_mut()
                .find_map(|step| step.callee.as_mut())
                .expect("native backedge carries composition evidence");
            assert_eq!(callee.nested_calls.len(), 2);
            assert!(callee.writes.iter().any(|write| {
                matches!(
                    composition.3.get(write.value),
                    Some(crate::stream_proof::Term::ByteSum { .. })
                )
            }));
            callee.nested_calls.swap(0, 1);
        }
        assert!(check_fixture(&composition).is_err());
    }

    #[test]
    fn scalar_native_stream_witness_tampering_is_rejected() {
        let fixture = scalar_native_stream_evidence();
        let backedge = "up_step.StepBackedge.0";
        let mut write_order = fixture.clone();
        {
            let body = checked_native_witness_mut(&mut write_order.4, &write_order.5, backedge);
            assert!(body.writes.len() > 1);
            body.writes.swap(0, 1);
        }
        assert!(check_fixture(&write_order).is_err());

        let mut terminal = fixture.clone();
        {
            let body = checked_native_witness_mut(&mut terminal.4, &terminal.5, backedge);
            let crate::stream_proof::NativeTerminalWitness::LoopHeader { registers, .. } =
                &mut body.terminal
            else {
                panic!("backedge terminal is a loop header")
            };
            registers.swap(0, 1);
        }
        assert!(check_fixture(&terminal).is_err());
    }

    #[test]
    fn scalar_native_commit_composition_witness_tampering_is_rejected() {
        let fixture = scalar_native_stream_evidence();
        let backedge = "up_step.StepBackedge.0";
        let mut composition = fixture.clone();
        {
            let body = checked_native_witness_mut(&mut composition.4, &composition.5, backedge);
            let callee = body
                .steps
                .iter_mut()
                .find_map(|step| step.callee.as_mut())
                .expect("native backedge carries composition evidence");
            assert!(callee.writes.iter().any(|write| {
                matches!(
                    composition.3.get(write.value),
                    Some(crate::stream_proof::Term::ByteSum { .. })
                )
            }));
            callee.nested_calls.swap(0, 1);
        }
        assert!(check_fixture(&composition).is_err());
    }

    #[test]
    fn compressed_stream_hints_are_canonical_linked_and_untrusted() {
        for program in [scalar_wasm_stream_program(), scalar_native_stream_program()] {
            let derived = program.derive(FUEL).unwrap();
            let request = ProverRequest::encode_with_stream_hints(
                &derived.obligations,
                &derived.stream_witnesses,
            )
            .unwrap();
            let (obligations, hints) = request.decode_with_witnesses().unwrap();
            assert_eq!(hints.wasm.len() + hints.native.len(), 78);

            let mut duplicate = request.clone();
            if duplicate.wasm_stream_hints.is_empty() {
                duplicate
                    .native_stream_hints
                    .push(duplicate.native_stream_hints[0].clone());
            } else {
                duplicate
                    .wasm_stream_hints
                    .push(duplicate.wasm_stream_hints[0].clone());
            }
            assert!(duplicate.decode_with_witnesses().is_err());

            // Without generation hints the prover emits explicit assumptions,
            // which artifact-aware audit rejects inside the machine-checked slice.
            let Decision::Evidence {
                stream_terms,
                stream_witnesses,
                steps,
                ..
            } = produce_with_stream_hints(
                &obligations,
                &crate::stream_proof::StreamWitnessHints::default(),
            )
            .unwrap()
            else {
                panic!("stream obligations produce evidence")
            };
            assert_eq!(
                steps
                    .iter()
                    .filter(|step| matches!(step.rule, Rule::AssumedTransition { .. }))
                    .count(),
                78
            );
            assert!(
                check_with_stream_tables(
                    &program,
                    &obligations,
                    &[],
                    &stream_terms,
                    &stream_witnesses,
                    &steps,
                )
                .is_err()
            );
        }
    }

    #[test]
    fn stream_rank_generation_uses_structural_inventory_not_hint_presence() {
        for program in [scalar_wasm_stream_program(), scalar_native_stream_program()] {
            let derived = program.derive(FUEL).unwrap();
            let Decision::Evidence { steps, .. } = produce_with_stream_hints(
                &derived.obligations,
                &crate::stream_proof::StreamWitnessHints::default(),
            )
            .unwrap() else {
                panic!("scalar stream obligations produce evidence")
            };
            let rank = steps
                .iter()
                .find(|step| step.obligation == "up_step.StepRank.0")
                .unwrap();
            assert!(matches!(rank.rule, Rule::CheckedStreamRank { .. }));
        }

        let transition = |id: &str, lemma, case| Obligation {
            id: id.into(),
            entry: Role::UpStep,
            offset: 0,
            length: None,
            claim: Claim::Transition { lemma, case },
        };
        let callee = |id: &str, span| Obligation {
            id: id.into(),
            entry: Role::UpStep,
            offset: 0,
            length: Some(span),
            claim: Claim::Callee {
                role: Role::UpCommit,
            },
        };
        let obligations = vec![
            transition(
                "up_step.StepEntry.0",
                crate::stream_proof::Lemma::StepEntry,
                0,
            ),
            callee("up_step.StepBackedge.0.callee", 1),
            transition(
                "up_step.StepBackedge.0",
                crate::stream_proof::Lemma::StepBackedge,
                0,
            ),
            callee("up_step.StepBackedge.960.callee", 16),
            transition(
                "up_step.StepBackedge.960",
                crate::stream_proof::Lemma::StepBackedge,
                960,
            ),
            transition(
                "up_step.StepRank.0",
                crate::stream_proof::Lemma::StepRank,
                0,
            ),
        ];
        let inventory = stream_rank_inventory(&obligations).unwrap();
        assert_eq!(inventory.spans, [1, 16]);
        assert!(machine_checked_stream_rank_inventory(&inventory));
        assert_eq!(
            inventory.dependencies,
            [
                "up_step.StepEntry.0",
                "up_step.StepBackedge.0",
                "up_step.StepBackedge.960",
            ]
        );
        let Decision::Evidence { steps, .. } = produce(&obligations).unwrap() else {
            panic!("synthetic mixed-span stream obligations produce explicit evidence")
        };
        let rank = steps
            .iter()
            .find(|step| step.obligation == "up_step.StepRank.0")
            .unwrap();
        let Rule::CheckedStreamRank { witness, .. } = &rank.rule else {
            panic!("mixed-span rank inventory uses checked certificates")
        };
        assert_eq!(
            witness
                .iter()
                .map(|certificate| certificate.span)
                .collect::<Vec<_>>(),
            [1, 16]
        );
        assert_eq!(
            rank.depends_on,
            [
                "up_step.StepEntry.0",
                "up_step.StepBackedge.0",
                "up_step.StepBackedge.960",
            ]
        );
    }

    #[test]
    fn nonlinear_structural_equality_remains_one_way_without_a_semantic_oracle() {
        let zext = |index| {
            Bv::atom8(Region::Input, index)
                .zext32()
                .expect("atom has width 8")
        };
        let (x, y, z) = (zext(0), zext(1), zext(2));
        let xy = Bv::add32(&x, &y).unwrap();
        let yz = Bv::add32(&y, &z).unwrap();
        // Wrapping addition is associative, so these are semantically equal.
        // The admitted equality rule is deliberately only structural and does
        // not use that algebraic fact.
        let left = Bv::add32(&xy, &z).unwrap().trunc8().unwrap();
        let right = Bv::add32(&x, &yz).unwrap().trunc8().unwrap();
        assert_ne!(left, right);
        let input = [255u8; CAP];
        let empty = [0u8; CAP];
        assert_eq!(
            left.eval(&input, &empty, &empty),
            right.eval(&input, &empty, &empty)
        );

        let obligations = vec![bv_obligation("avg.length-2.byte-1", left.clone(), right)];
        // Historical note: before the semantic oracle existed, this case was
        // fail-closed - the counterexample search neither proved nor disproved
        // semantic equality, so generation errored out.  The certificate path
        // now decides the equality exactly and emits solverless-auditable
        // evidence, upgrading the admitted fragment from incomplete to
        // complete for width-8 equalities within the node cap.
        let Decision::Evidence { steps, .. } =
            produce(&obligations).expect("the oracle decides the equality")
        else {
            panic!("certificate-backed evidence");
        };
        assert!(
            matches!(steps[0].rule, Rule::CertifiedBvByte { width: 8, .. }),
            "reassociation is certified, not structurally witnessed"
        );

        // A forged step for the left DAG cannot claim the structurally
        // different right-hand expected DAG, even though no counterexample exists.
        let steps = vec![Step {
            obligation: obligations[0].id.clone(),
            entry: Role::AvgSpan,
            offset: 0,
            length: Some(2),
            depends_on: Vec::new(),
            rule: Rule::SameBvByte {
                width: 8,
                bitvector: 0,
            },
        }];
        let error = check(&empty_program(), &obligations, &[left], &steps).unwrap_err();
        assert!(error.contains("invalid proof step"), "{error}");
    }

    #[test]
    fn strict_evidence_schema_requires_witness_dependencies_and_version() {
        let (_, steps) = contract_and_caller();
        let mut rule = serde_json::to_value(&steps[2].rule).unwrap();
        rule.as_object_mut().unwrap().remove("witness");
        assert!(serde_json::from_value::<Rule>(rule).is_err());
        let mut rule = serde_json::to_value(&steps[2].rule).unwrap();
        rule.as_object_mut()
            .unwrap()
            .insert("extension".into(), json!(true));
        assert!(serde_json::from_value::<Rule>(rule).is_err());

        let mut step = serde_json::to_value(&steps[0]).unwrap();
        step.as_object_mut().unwrap().remove("depends_on");
        assert!(serde_json::from_value::<Step>(step).is_err());

        let (_, _, _, _, stream_bodies, stream_steps) = scalar_wasm_stream_evidence();
        let checked = stream_steps
            .iter()
            .find(|step| matches!(step.rule, Rule::CheckedWasmTransition { .. }))
            .unwrap();
        let mut witness_rule = serde_json::to_value(&checked.rule).unwrap();
        assert!(witness_rule["witness"].is_u64());
        witness_rule["witness"] = json!("0");
        assert!(serde_json::from_value::<Rule>(witness_rule).is_err());
        let mut body = serde_json::to_value(
            stream_bodies
                .iter()
                .find(|body| matches!(body, crate::stream_proof::StreamWitnessBody::Wasm(_)))
                .unwrap(),
        )
        .unwrap();
        body["wasm"].as_object_mut().unwrap().remove("steps");
        assert!(serde_json::from_value::<crate::stream_proof::StreamWitnessBody>(body).is_err());

        assert!(check_format(EVIDENCE_FORMAT).is_ok());
        assert!(check_format("amber-machine-evidence-v18").is_err());
        assert!(check_format("amber-machine-evidence-v17").is_err());
        assert!(check_format("amber-machine-evidence-v16").is_err());
        assert!(check_format("amber-machine-evidence-v11").is_err());
        assert!(check_format("amber-machine-evidence-v5").is_err());
    }
}
