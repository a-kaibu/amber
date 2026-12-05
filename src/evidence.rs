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
pub const EVIDENCE_FORMAT: &str = "amber-machine-evidence-v16";
/// Versioned external-prover request shape. Requests were unversioned inline
/// obligation arrays before evidence v9. Schema v1 introduced the compact
/// table encoding; schema v2 adds explicit WASI errno-case claims. Schema v3
/// carries untrusted scalar-Wasm stream-transition witness hints separately
/// from the regenerated obligations they may help the generator prove. Schema
/// v5 adds the corresponding untrusted scalar-native transition witness hints.
/// Schema v6 keeps that wire shape but requires rank generation to use the
/// structural scalar span inventory rather than the presence of Wasm hints.
/// Schema v7 carries the explicit scalar native up_commit composition witness
/// inline in otherwise unchanged untrusted native transition hints.
pub const PROVER_REQUEST_SCHEMA: &str = "amber-machine-prover-request-v7";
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
        witness: crate::stream_proof::WasmTransitionWitness,
    },
    CheckedNativeTransition {
        lemma: crate::stream_proof::Lemma,
        case: u16,
        witness: crate::stream_proof::NativeTransitionWitness,
    },
    CheckedStreamRank {
        case: u16,
        witness: crate::stream_proof::StreamRankWitness,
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
    pub obligations: Vec<CompactObligation>,
    /// Untrusted generation hints, canonicalized in obligation order. They are
    /// not part of the trusted claim expansion and are never sufficient as
    /// evidence; a v16 checked transition must be independently validated.
    pub stream_witnesses: Vec<crate::stream_proof::WasmTransitionHint>,
    /// Native hints are likewise untrusted generation input. They are kept in
    /// target-specific canonical order and never expand the trusted claims.
    pub native_stream_witnesses: Vec<crate::stream_proof::NativeTransitionHint>,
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
            Self::Sub { len, .. } => (Role::SubSpan, Some(len)),
            Self::Sub4 { len, .. } => (Role::Sub4Span, Some(len)),
            Self::Avg { len, .. } => (Role::AvgSpan, Some(len)),
            Self::Paeth { len, .. } => (Role::PaethSpan, Some(len)),
            Self::Avg4 { len, .. } => (Role::Avg4Span, Some(len)),
            Self::Paeth4 { len, .. } => (Role::Paeth4Span, Some(len)),
            Self::Png2 { len, .. } => (Role::Png2Span, Some(len)),
            Self::Crc32 { len, .. } => (Role::Crc32Span, Some(len)),
            Self::Crc32Chunk { len, .. } => (Role::Crc32ChunkSpan, Some(len)),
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

fn validate_wasm_stream_hints(
    obligations: &[Obligation],
    hints: &[crate::stream_proof::WasmTransitionHint],
) -> Answer<()> {
    let mut positions = HashMap::new();
    for (index, obligation) in obligations.iter().enumerate() {
        require(
            positions.insert(obligation.id.as_str(), index).is_none(),
            format!("duplicate obligation id {}", obligation.id),
        )?;
    }
    let positions: HashMap<&str, usize> = positions;
    let mut previous = None;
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
        let Claim::Transition { lemma, case } = obligation.claim else {
            return Err(format!(
                "stream witness hint {} is attached to a non-transition obligation",
                hint.obligation
            ));
        };
        require(
            !matches!(lemma, crate::stream_proof::Lemma::StepRank),
            "rank facts cannot use scalar Wasm path witnesses",
        )?;
        require(
            hint.witness.role == obligation.entry
                && hint.witness.lemma == lemma
                && hint.witness.case == case,
            format!(
                "stream witness hint {} does not match its obligation",
                hint.obligation
            ),
        )?;
    }
    Ok(())
}

fn validate_native_stream_hints(
    obligations: &[Obligation],
    hints: &[crate::stream_proof::NativeTransitionHint],
) -> Answer<()> {
    let mut positions = HashMap::new();
    for (index, obligation) in obligations.iter().enumerate() {
        require(
            positions.insert(obligation.id.as_str(), index).is_none(),
            format!("duplicate obligation id {}", obligation.id),
        )?;
    }
    let mut previous = None;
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
        let Claim::Transition { lemma, case } = obligation.claim else {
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
            "only scalar native transition facts can use native path witnesses",
        )?;
        require(
            hint.witness.role == obligation.entry
                && hint.witness.lemma == lemma
                && hint.witness.case == case,
            format!(
                "native stream witness hint {} does not match its obligation",
                hint.obligation
            ),
        )?;
    }
    Ok(())
}

fn validate_stream_hints(
    obligations: &[Obligation],
    hints: &crate::stream_proof::StreamWitnessHints,
) -> Answer<()> {
    validate_wasm_stream_hints(obligations, &hints.wasm)?;
    validate_native_stream_hints(obligations, &hints.native)?;
    require(
        !hints.wasm.iter().any(|wasm| {
            hints
                .native
                .iter()
                .any(|native| native.obligation == wasm.obligation)
        }),
        "Wasm and native stream witness hints cannot name the same obligation",
    )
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
            stream_witnesses: stream_witnesses.wasm.clone(),
            native_stream_witnesses: stream_witnesses.native.clone(),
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
            wasm: self.stream_witnesses.clone(),
            native: self.native_stream_witnesses.clone(),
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
        _ => Err("unexpected nonlinear bitvector contract".into()),
    }
}

fn bv_counterexample(role: Role, actual: &Bv, expected: &Bv, len: usize) -> Answer<Input> {
    let atoms: BTreeSet<_> = actual.atoms().chain(expected.atoms()).collect();
    let zero = || -> [Vec<u8>; 3] { std::array::from_fn(|_| vec![0; CAP]) };
    let inputs = zero();
    if bv_differs(actual, expected, &inputs) {
        let [source, previous, prior_output] = inputs;
        return bv_input(role, len, source, previous, prior_output);
    }
    for atom in atoms.iter().copied() {
        for byte in [1u8, 2, 128, 255] {
            let mut trial = zero();
            let bank = match atom.region {
                Region::Input => 0,
                Region::Output => 2,
                Region::Previous => 1,
            };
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
            };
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
                    dependencies.push(obligation.id.clone());
                }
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

/// The target-independent arithmetic rank is machine-checkable precisely for
/// the uniform scalar span inventory. A mixed scalar/vector inventory remains
/// outside the checked slice even though its span-1 dependencies are still
/// named explicitly.
fn machine_checked_stream_rank_inventory(inventory: &StreamRankInventory) -> bool {
    inventory.spans == [1]
}

pub fn produce(obligations: &[Obligation]) -> Answer<Decision> {
    produce_with_stream_hints(obligations, &Default::default())
}

pub fn produce_with_stream_hints(
    obligations: &[Obligation],
    stream_witnesses: &crate::stream_proof::StreamWitnessHints,
) -> Answer<Decision> {
    validate_stream_hints(obligations, stream_witnesses)?;
    let witness_hints: HashMap<&str, &crate::stream_proof::WasmTransitionWitness> =
        stream_witnesses
            .wasm
            .iter()
            .map(|hint| (hint.obligation.as_str(), &hint.witness))
            .collect();
    let native_witness_hints: HashMap<&str, &crate::stream_proof::NativeTransitionWitness> =
        stream_witnesses
            .native
            .iter()
            .map(|hint| (hint.obligation.as_str(), &hint.witness))
            .collect();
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
                            };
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
                    let len = obligation.length.ok_or("buffer length missing")?;
                    if !(obligation.entry.is_png_nonlinear() || obligation.entry == Role::Png2Span)
                    {
                        return Err("unexpected nonlinear bitvector contract".into());
                    }
                    return Ok(Decision::Counterexample {
                        obligation: obligation.id.clone(),
                        input: bv_counterexample(obligation.entry, actual, expected, len)?,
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
                        witness: crate::stream_proof::scalar_stream_rank_certificate(),
                    }
                } else if let Some(witness) = native_witness_hints.get(obligation.id.as_str()) {
                    Rule::CheckedNativeTransition {
                        lemma: *lemma,
                        case: *case,
                        witness: (*witness).clone(),
                    }
                } else if let Some(witness) = witness_hints.get(obligation.id.as_str()) {
                    Rule::CheckedWasmTransition {
                        lemma: *lemma,
                        case: *case,
                        witness: (*witness).clone(),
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
        let depends_on = if matches!(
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
        };
        steps.push(Step {
            obligation: obligation.id.clone(),
            entry: obligation.entry,
            offset: obligation.offset,
            length: obligation.length,
            depends_on,
            rule,
        });
    }
    Ok(Decision::Evidence {
        format: EVIDENCE_FORMAT.into(),
        bitvectors: bitvectors.finish(),
        steps,
    })
}

pub fn check(
    program: &Program,
    obligations: &[Obligation],
    bitvectors: &[Bv],
    steps: &[Step],
) -> Answer<()> {
    require(
        obligations.len() == steps.len(),
        "proof step count differs from regenerated obligations",
    )?;
    validate_bv_table(bitvectors, step_bv_references(steps))?;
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
                    crate::stream_proof::validate_stream_rank(witness, &inventory.spans).map_err(
                        |reason| format!("invalid proof step for {}: {reason}", obligation.id),
                    )?;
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
                            crate::stream_proof::TransitionEvidenceKind::CheckedNativeScalarTransition,
                        )
                {
                    let validated = crate::stream_proof::validate_native_transition(
                        program,
                        obligation.entry,
                        *lemma,
                        *case,
                        witness,
                    )
                    .map_err(|reason| {
                        format!("invalid proof step for {}: {reason}", obligation.id)
                    })?;
                    let callee_matches = if *lemma == crate::stream_proof::Lemma::StepBackedge {
                        let dependency = format!("{}.callee", obligation.id);
                        obligations
                            .iter()
                            .find(|item| item.id == dependency)
                            .is_some_and(|item| Some(item.offset) == validated.callee_offset)
                    } else {
                        validated.callee_offset.is_none()
                    };
                    validated.terminal_offset == obligation.offset && callee_matches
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
                    let validated = crate::stream_proof::validate_wasm_transition(
                        program,
                        obligation.entry,
                        *lemma,
                        *case,
                        witness,
                    )
                    .map_err(|reason| {
                        format!("invalid proof step for {}: {reason}", obligation.id)
                    })?;
                    let callee_matches = if *lemma == crate::stream_proof::Lemma::StepBackedge {
                        let dependency = format!("{}.callee", obligation.id);
                        obligations
                            .iter()
                            .find(|item| item.id == dependency)
                            .is_some_and(|item| Some(item.offset) == validated.callee_offset)
                    } else {
                        validated.callee_offset.is_none()
                    };
                    validated.terminal_offset == obligation.offset && callee_matches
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

pub fn counterexample(obligations: &[Obligation], id: &str, input: &Input) -> Answer<Diagnostic> {
    let condition = obligations
        .iter()
        .find(|item| item.id == id)
        .ok_or("unknown counterexample obligation")?;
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
    let values =
        match (condition.entry, &condition.claim, input) {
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
            _ => return Err(format!(
                "counterexample input has the wrong shape for {id}: obligation {:?}, input {:?}",
                condition.entry,
                input.entry_length()
            )
            .into()),
        };
    require(
        values.0 != values.1,
        "claimed counterexample does not violate the obligation",
    )?;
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
    use std::collections::BTreeMap;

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
            // Keeping this shell vector-shaped preserves a small explicitly
            // assumed-transition fixture for callee-composition tests now
            // that scalar native backedges themselves are machine-checked.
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

    fn scalar_wasm_stream_evidence() -> (Program, Vec<Obligation>, Vec<Bv>, Vec<Step>) {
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
            bitvectors, steps, ..
        } = produce_with_stream_hints(&obligations, &hints).unwrap()
        else {
            panic!("the scalar Wasm stream artifact produces evidence");
        };
        check(&program, &obligations, &bitvectors, &steps).unwrap();
        (program, obligations, bitvectors, steps)
    }

    fn scalar_native_stream_program() -> Program {
        let package = crate::source::parse(include_str!("../examples/up-stream.amber")).unwrap();
        let (bytes, spans, _) = crate::native::link(&package).unwrap();
        Program::Native(crate::native::inspect(&bytes, &spans, Stage::P1Stream).unwrap())
    }

    fn scalar_native_stream_evidence() -> (Program, Vec<Obligation>, Vec<Bv>, Vec<Step>) {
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
        assert_eq!(request.native_stream_witnesses.len(), 78);
        let (obligations, hints) = request.decode_with_witnesses().unwrap();
        let Decision::Evidence {
            bitvectors, steps, ..
        } = produce_with_stream_hints(&obligations, &hints).unwrap()
        else {
            panic!("the scalar native stream artifact produces evidence");
        };
        check(&program, &obligations, &bitvectors, &steps).unwrap();
        (program, obligations, bitvectors, steps)
    }

    fn checked_native_witness_mut<'a>(
        steps: &'a mut [Step],
        obligation: &str,
    ) -> &'a mut crate::stream_proof::NativeTransitionWitness {
        let step = steps
            .iter_mut()
            .find(|step| step.obligation == obligation)
            .unwrap();
        let Rule::CheckedNativeTransition { witness, .. } = &mut step.rule else {
            panic!("{obligation} uses a checked native transition witness");
        };
        witness
    }

    fn native_backedge_call_index(witness: &crate::stream_proof::NativeTransitionWitness) -> usize {
        witness
            .steps
            .iter()
            .position(|step| {
                matches!(
                    step.memory,
                    Some(crate::stream_proof::NativeMemoryWitness::ReadWrite {
                        displacement: 8,
                        size: 8,
                        ..
                    })
                )
            })
            .expect("scalar native backedge increments total after its call")
            - 1
    }

    fn native_call_step_mut<'a>(
        witness: &'a mut crate::stream_proof::NativeTransitionWitness,
    ) -> &'a mut crate::stream_proof::NativeStepWitness {
        let call = native_backedge_call_index(witness);
        &mut witness.steps[call]
    }

    fn native_pre_call_write_mut<'a>(
        witness: &'a mut crate::stream_proof::NativeTransitionWitness,
        register: crate::stream_proof::NativeRegister,
    ) -> &'a mut crate::stream_proof::NativeRegisterWriteWitness {
        let call = native_backedge_call_index(witness);
        witness.steps[..call]
            .iter_mut()
            .rev()
            .flat_map(|step| step.registers.iter_mut())
            .find(|write| write.register == register)
            .expect("scalar native backedge writes the requested call argument")
    }

    fn native_composition_mut<'a>(
        witness: &'a mut crate::stream_proof::NativeTransitionWitness,
    ) -> &'a mut crate::stream_proof::NativeCommitCompositionWitness {
        native_call_step_mut(witness)
            .callee
            .as_mut()
            .expect("scalar native backedge call carries inline composition evidence")
    }

    fn checked_witness_mut<'a>(
        steps: &'a mut [Step],
        obligation: &str,
    ) -> &'a mut crate::stream_proof::WasmTransitionWitness {
        let step = steps
            .iter_mut()
            .find(|step| step.obligation == obligation)
            .unwrap();
        let Rule::CheckedWasmTransition { witness, .. } = &mut step.rule else {
            panic!("{obligation} uses a checked Wasm transition witness");
        };
        witness
    }

    fn rank_step_mut<'a>(steps: &'a mut [Step]) -> &'a mut Step {
        steps
            .iter_mut()
            .find(|step| step.obligation == "up_step.StepRank.0")
            .unwrap()
    }

    fn checked_rank_witness_mut<'a>(
        steps: &'a mut [Step],
    ) -> &'a mut crate::stream_proof::StreamRankWitness {
        let Rule::CheckedStreamRank { witness, .. } = &mut rank_step_mut(steps).rule else {
            panic!("rank fact uses a checked stream rank witness");
        };
        witness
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
        check(&native_stream_shell(), &obligations, &[], &steps).unwrap();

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
                        "iovs_len": 1,
                        "nwritten": 8,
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
            assert!(error.contains("invalid proof step"), "{error}");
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
        wrong_schema.schema = "amber-machine-prover-request-v0".into();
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

    #[test]
    fn scalar_native_stream_witnesses_cover_transitions_and_rank() {
        let (_program, _obligations, _bitvectors, steps) = scalar_native_stream_evidence();
        let checked: Vec<_> = steps
            .iter()
            .filter(|step| matches!(step.rule, Rule::CheckedNativeTransition { .. }))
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
        assert!(
            steps
                .iter()
                .all(|step| !matches!(step.rule, Rule::AssumedTransition { .. }))
        );
        let rank: Vec<_> = steps
            .iter()
            .filter(|step| matches!(step.rule, Rule::CheckedStreamRank { .. }))
            .collect();
        assert_eq!(rank.len(), 1);
        let rank = rank[0];
        assert_eq!(rank.obligation, "up_step.StepRank.0");
        assert_eq!(
            rank.depends_on,
            [
                "up_step.StepEntry.0",
                "up_step.StepBackedge.0",
                "up_step.StepBackedge.2",
                "up_step.StepBackedge.4",
                "up_step.StepBackedge.6",
                "up_step.StepBackedge.32",
                "up_step.StepBackedge.34",
                "up_step.StepBackedge.36",
                "up_step.StepBackedge.38",
            ]
            .into_iter()
            .map(str::to_string)
            .collect::<Vec<_>>()
        );
        let Rule::CheckedStreamRank { witness, .. } = &rank.rule else {
            unreachable!("filtered rank rule")
        };
        assert_eq!(
            witness,
            &crate::stream_proof::scalar_stream_rank_certificate()
        );
    }

    #[test]
    fn scalar_native_stream_hints_are_linked_but_untrusted() {
        let program = scalar_native_stream_program();
        let derived = program.derive(FUEL).unwrap();
        let request = ProverRequest::encode_with_stream_hints(
            &derived.obligations,
            &derived.stream_witnesses,
        )
        .unwrap();
        let mut duplicate = request.clone();
        duplicate
            .native_stream_witnesses
            .push(duplicate.native_stream_witnesses[0].clone());
        assert!(duplicate.decode_with_witnesses().is_err());
        let mut wrong_case = request.clone();
        wrong_case.native_stream_witnesses[0].witness.case ^= 1;
        assert!(wrong_case.decode_with_witnesses().is_err());

        let mut backedge = request.clone();
        let mut hint = backedge
            .native_stream_witnesses
            .iter()
            .find(|hint| hint.witness.role == Role::UpStep)
            .unwrap()
            .clone();
        hint.obligation = "up_step.StepBackedge.0".into();
        hint.witness.lemma = crate::stream_proof::Lemma::StepBackedge;
        hint.witness.case = 0;
        backedge.native_stream_witnesses = vec![hint.clone()];
        // Backedges are now admitted generation hints, even though this
        // particular terminal-path witness is still useless and will fail if
        // copied into evidence.
        assert!(backedge.decode_with_witnesses().is_ok());

        let mut rank = request.clone();
        hint.obligation = "up_step.StepRank.0".into();
        hint.witness.lemma = crate::stream_proof::Lemma::StepRank;
        hint.witness.case = 0;
        rank.native_stream_witnesses = vec![hint];
        assert!(rank.decode_with_witnesses().is_err());

        let (obligations, hints) = request.decode_with_witnesses().unwrap();
        let target = hints.native[0].obligation.clone();
        let reduced = crate::stream_proof::StreamWitnessHints {
            wasm: Vec::new(),
            native: hints
                .native
                .iter()
                .filter(|hint| hint.obligation != target)
                .cloned()
                .collect(),
        };
        let Decision::Evidence { steps, .. } =
            produce_with_stream_hints(&obligations, &reduced).unwrap()
        else {
            panic!("missing native hint becomes an explicit assumption")
        };
        let step = steps.iter().find(|step| step.obligation == target).unwrap();
        assert!(matches!(step.rule, Rule::AssumedTransition { .. }));
        assert!(check(&program, &obligations, &[], &steps).is_err());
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
            assert_eq!(
                steps
                    .iter()
                    .filter(|step| matches!(step.rule, Rule::AssumedTransition { .. }))
                    .count(),
                78,
                "without generation hints the transitions are explicit assumptions, but rank availability is structural"
            );
        }

        // A mixed scalar/vector span inventory is structurally visible in the
        // regenerated obligations. It must not be classified as a checked
        // scalar rank merely because some span-1 backedges exist.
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
        assert!(!machine_checked_stream_rank_inventory(&inventory));
        let Decision::Evidence { steps, .. } = produce(&obligations).unwrap() else {
            panic!("synthetic mixed-span stream obligations produce explicit evidence")
        };
        let rank = steps
            .iter()
            .find(|step| step.obligation == "up_step.StepRank.0")
            .unwrap();
        assert!(matches!(
            rank.rule,
            Rule::AssumedTransition {
                lemma: crate::stream_proof::Lemma::StepRank,
                reason:
                    crate::stream_proof::LegacyTransitionReason::StepRankOutsideMachineCheckedSlice,
                ..
            }
        ));
    }

    #[test]
    fn scalar_wasm_stream_witnesses_cover_transitions_and_rank() {
        let (_program, _obligations, _bitvectors, steps) = scalar_wasm_stream_evidence();
        let checked: Vec<_> = steps
            .iter()
            .filter(|step| matches!(step.rule, Rule::CheckedWasmTransition { .. }))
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
        let assumed: Vec<_> = steps
            .iter()
            .filter_map(|step| match &step.rule {
                Rule::AssumedTransition { lemma, reason, .. } => Some((*lemma, *reason)),
                _ => None,
            })
            .collect();
        assert!(assumed.is_empty());
        assert_eq!(
            steps
                .iter()
                .filter(|step| matches!(step.rule, Rule::CheckedStreamRank { .. }))
                .count(),
            1
        );
    }

    #[test]
    fn scalar_native_stream_witness_tampering_is_rejected() {
        let (program, obligations, bitvectors, steps) = scalar_native_stream_evidence();
        let reject = |obligation: &str,
                      mutate: fn(&mut crate::stream_proof::NativeTransitionWitness),
                      expected: &str| {
            let mut forged = steps.clone();
            mutate(checked_native_witness_mut(&mut forged, obligation));
            let error = check(&program, &obligations, &bitvectors, &forged)
                .err()
                .unwrap_or_else(|| {
                    panic!("mutation unexpectedly accepted for {obligation}: {expected}")
                });
            assert!(error.contains(expected), "{expected}: {error}");
        };
        let init = "up_init.InitCases.0";
        let entry = "up_step.StepEntry.0";
        let exit = "up_step.StepExit.3";

        reject(
            init,
            |witness| witness.entry_pc += 1,
            "witness entry does not match",
        );
        reject(
            init,
            |witness| witness.entry_offset += 1,
            "witness entry does not match",
        );
        reject(
            init,
            |witness| witness.steps[0].pc += 1,
            "wrong program counter",
        );
        reject(
            init,
            |witness| witness.steps[0].offset += 1,
            "wrong artifact byte offset",
        );
        reject(
            init,
            |witness| {
                witness.steps[0].next_pc = witness.steps[0].next_pc.map(|pc| pc + 1);
            },
            "wrong successor program counter",
        );
        reject(
            init,
            |witness| {
                let branch = witness
                    .steps
                    .iter_mut()
                    .find_map(|step| step.branch.as_mut())
                    .unwrap();
                branch.taken = !branch.taken;
            },
            "wrong branch outcome",
        );
        reject(
            init,
            |witness| {
                let branch = witness
                    .steps
                    .iter_mut()
                    .find_map(|step| step.branch.as_mut())
                    .unwrap();
                branch.target_offset += 1;
            },
            "wrong branch outcome",
        );
        reject(
            init,
            |witness| {
                let branch = witness
                    .steps
                    .iter_mut()
                    .find_map(|step| step.branch.as_mut())
                    .unwrap();
                branch.target_pc += 1;
            },
            "wrong branch outcome",
        );
        reject(
            init,
            |witness| {
                let write = witness.steps[0]
                    .registers
                    .first_mut()
                    .expect("first init instruction writes eax");
                write.width = 64;
            },
            "wrong register writes",
        );
        reject(
            init,
            |witness| {
                let flags = witness
                    .steps
                    .iter_mut()
                    .find_map(|step| step.flags.as_mut())
                    .unwrap();
                match flags {
                    crate::stream_proof::NativeFlagsWitness::Compare { zf, .. } => {
                        *zf = match *zf {
                            crate::stream_proof::NativeFlagFact::True => {
                                crate::stream_proof::NativeFlagFact::False
                            }
                            _ => crate::stream_proof::NativeFlagFact::True,
                        };
                    }
                    crate::stream_proof::NativeFlagsWitness::Test { zf, .. } => {
                        *zf = crate::stream_proof::NativeFlagFact::Unknown;
                    }
                    crate::stream_proof::NativeFlagsWitness::Invalidated => {
                        *flags = crate::stream_proof::NativeFlagsWitness::Test {
                            width: 32,
                            value: crate::stream_proof::Term::N(0),
                            zf: crate::stream_proof::NativeFlagFact::True,
                            cf: crate::stream_proof::NativeFlagFact::False,
                        };
                    }
                }
            },
            "wrong flags provenance",
        );
        reject(
            init,
            |witness| {
                let step = witness
                    .steps
                    .iter_mut()
                    .find(|step| step.memory.is_some())
                    .unwrap();
                step.memory = None;
            },
            "wrong workspace memory access",
        );
        reject(
            entry,
            |witness| {
                let frame = witness
                    .steps
                    .iter_mut()
                    .find_map(|step| step.frame.as_mut())
                    .unwrap();
                match frame {
                    crate::stream_proof::NativeFrameWitness::Push { position, .. }
                    | crate::stream_proof::NativeFrameWitness::Write { position, .. } => {
                        *position += 1
                    }
                    crate::stream_proof::NativeFrameWitness::Adjust { sp_after, .. } => {
                        *sp_after += 8
                    }
                    crate::stream_proof::NativeFrameWitness::Pop { position, .. }
                    | crate::stream_proof::NativeFrameWitness::Read { position, .. } => {
                        *position += 1
                    }
                }
            },
            "wrong stack frame transition",
        );
        reject(
            exit,
            |witness| {
                let crate::stream_proof::NativeTerminalWitness::Returned { pc, .. } =
                    &mut witness.terminal
                else {
                    panic!("step-exit witness returns")
                };
                *pc += 1;
            },
            "return terminal does not match",
        );
        reject(
            exit,
            |witness| {
                let crate::stream_proof::NativeTerminalWitness::Returned { offset, .. } =
                    &mut witness.terminal
                else {
                    panic!("step-exit witness returns")
                };
                *offset += 1;
            },
            "return terminal does not match",
        );
        reject(
            exit,
            |witness| {
                let crate::stream_proof::NativeTerminalWitness::Returned { result, .. } =
                    &mut witness.terminal
                else {
                    panic!("step-exit witness returns")
                };
                let crate::stream_proof::Term::Reply(code) = result else {
                    panic!("step-exit result is a packed stream reply")
                };
                *result = crate::stream_proof::Term::Reply(*code + 1);
            },
            "terminal result packing",
        );
        reject(
            exit,
            |witness| {
                let crate::stream_proof::NativeTerminalWitness::Returned { frame, .. } =
                    &mut witness.terminal
                else {
                    panic!("step-exit witness returns")
                };
                frame.sp = -8;
            },
            "return terminal frame",
        );
        reject(
            exit,
            |witness| {
                let crate::stream_proof::NativeTerminalWitness::Returned { callee_saved, .. } =
                    &mut witness.terminal
                else {
                    panic!("step-exit witness returns")
                };
                callee_saved[0].value = crate::stream_proof::Term::N(0);
            },
            "callee-saved registers",
        );
        reject(
            init,
            |witness| {
                witness.writes.pop();
            },
            "final workspace writes",
        );
        reject(init, |witness| witness.case ^= 1, "role, lemma or case");
        reject(
            init,
            |witness| witness.role = Role::UpReset,
            "role, lemma or case",
        );

        reject(
            init,
            |witness| {
                witness.steps[0].registers[0].value = crate::stream_proof::Term::N(0);
            },
            "wrong register writes",
        );
        reject(
            init,
            |witness| {
                let step = witness
                    .steps
                    .iter_mut()
                    .find(|step| step.registers.len() > 1)
                    .unwrap();
                step.registers.reverse();
            },
            "not unique in canonical order",
        );
        reject(
            init,
            |witness| {
                let write = witness.steps[0].registers[0].clone();
                witness.steps[0].registers.push(write);
            },
            "not unique in canonical order",
        );
        reject(
            init,
            |witness| {
                let flags = witness
                    .steps
                    .iter_mut()
                    .find_map(|step| {
                        step.flags.as_mut().filter(|flags| {
                            matches!(
                                flags,
                                crate::stream_proof::NativeFlagsWitness::Compare { .. }
                            )
                        })
                    })
                    .unwrap();
                let crate::stream_proof::NativeFlagsWitness::Compare { width, .. } = flags else {
                    unreachable!()
                };
                *width = if *width == 64 { 32 } else { 64 };
            },
            "wrong flags provenance",
        );
        reject(
            init,
            |witness| {
                let access = witness
                    .steps
                    .iter_mut()
                    .find_map(|step| step.memory.as_mut())
                    .unwrap();
                match access {
                    crate::stream_proof::NativeMemoryWitness::Read { displacement, .. }
                    | crate::stream_proof::NativeMemoryWitness::Write { displacement, .. }
                    | crate::stream_proof::NativeMemoryWitness::ReadWrite {
                        displacement, ..
                    } => *displacement += 1,
                }
            },
            "wrong workspace memory access",
        );
        reject(
            exit,
            |witness| {
                let crate::stream_proof::NativeTerminalWitness::Returned {
                    pc,
                    offset,
                    frame,
                    callee_saved,
                    ..
                } = &witness.terminal
                else {
                    panic!("step-exit witness returns")
                };
                witness.terminal = crate::stream_proof::NativeTerminalWitness::LoopHeader {
                    pc: *pc,
                    offset: *offset,
                    frame: frame.clone(),
                    registers: callee_saved.clone(),
                };
            },
            "loop-header terminal follows an executed return",
        );
        reject(
            init,
            |witness| {
                witness.writes[0].value = crate::stream_proof::Term::N(0);
            },
            "final workspace writes",
        );
        reject(
            init,
            |witness| {
                witness.writes.reverse();
            },
            "canonical slot order",
        );

        // A native witness cannot be transplanted across roles or cases.
        let donor = steps.iter().find(|step| step.obligation == init).unwrap();
        let Rule::CheckedNativeTransition { witness, .. } = &donor.rule else {
            panic!("init donor")
        };
        let donor = witness.clone();
        let mut forged = steps.clone();
        *checked_native_witness_mut(&mut forged, "up_reset.ResetEstablishes.0") = donor;
        assert!(check(&program, &obligations, &bitvectors, &forged).is_err());

        // The checked native rule is target-specific and cannot be recycled as
        // a Wasm proof for the same structural fact.
        assert!(
            check(
                &scalar_wasm_stream_program(),
                &obligations,
                &bitvectors,
                &steps
            )
            .is_err()
        );
    }

    #[test]
    fn scalar_native_stream_backedge_composition_tampering_is_rejected() {
        let (program, obligations, bitvectors, steps) = scalar_native_stream_evidence();
        let backedge = "up_step.StepBackedge.0";
        let wrap = "up_step.StepBackedge.32";
        let reject = |obligation: &str,
                      mutate: fn(&mut crate::stream_proof::NativeTransitionWitness),
                      expected: &str| {
            let mut forged = steps.clone();
            mutate(checked_native_witness_mut(&mut forged, obligation));
            let error = check(&program, &obligations, &bitvectors, &forged)
                .err()
                .unwrap_or_else(|| {
                    panic!("mutation unexpectedly accepted for {obligation}: {expected}")
                });
            assert!(error.contains(expected), "{expected}: {error}");
        };

        // The direct caller relocation must resolve to the independently
        // decoded up_commit entry, not merely to some in-range instruction.
        let Program::Native(entries) = &program else {
            panic!("scalar native stream artifact")
        };
        let mut wrong_entries = entries.clone();
        let mut calls = 0;
        for (op, _) in wrong_entries.get_mut(&Role::UpStep).unwrap().values_mut() {
            if let crate::native::Op::Call(target) = op {
                *target += 1;
                calls += 1;
            }
        }
        assert_eq!(calls, 1);
        let wrong_program = Program::Native(wrong_entries);
        let error = check(&wrong_program, &obligations, &bitvectors, &steps).unwrap_err();
        assert!(error.contains("exact up_commit entry"), "{error}");

        // Call-site byte offset and the offset of the byte after the exact
        // five-byte call are part of the replayed transition.
        reject(
            backedge,
            |witness| native_call_step_mut(witness).offset += 1,
            "wrong artifact byte offset",
        );
        reject(
            backedge,
            |witness| {
                let step = native_call_step_mut(witness);
                step.next_pc = step.next_pc.map(|pc| pc + 1);
            },
            "wrong successor program counter",
        );

        // The four SysV argument words, including the scalar span in rcx,
        // are replayed exactly before composition is accepted.
        reject(
            backedge,
            |witness| {
                native_pre_call_write_mut(witness, crate::stream_proof::NativeRegister::Rdi)
                    .value = crate::stream_proof::Term::N(0);
            },
            "wrong register writes",
        );
        reject(
            backedge,
            |witness| {
                native_pre_call_write_mut(witness, crate::stream_proof::NativeRegister::Rsi)
                    .value = crate::stream_proof::Term::N(0);
            },
            "wrong register writes",
        );
        reject(
            backedge,
            |witness| {
                native_pre_call_write_mut(witness, crate::stream_proof::NativeRegister::Rdx)
                    .value = crate::stream_proof::Term::N(0);
            },
            "wrong register writes",
        );
        reject(
            backedge,
            |witness| {
                native_pre_call_write_mut(witness, crate::stream_proof::NativeRegister::Rcx)
                    .value = crate::stream_proof::Term::N(2);
            },
            "wrong register writes",
        );

        // A call step has no architectural register-write list in this
        // abstraction. Claiming that a volatile or callee-saved register kept
        // or changed a value across the call is therefore noncanonical.
        reject(
            backedge,
            |witness| {
                native_call_step_mut(witness).registers.push(
                    crate::stream_proof::NativeRegisterWriteWitness {
                        register: crate::stream_proof::NativeRegister::Rdi,
                        width: 64,
                        value: crate::stream_proof::Term::N(0),
                    },
                );
            },
            "wrong register writes",
        );
        reject(
            backedge,
            |witness| {
                native_call_step_mut(witness).registers.push(
                    crate::stream_proof::NativeRegisterWriteWitness {
                        register: crate::stream_proof::NativeRegister::Rbx,
                        width: 64,
                        value: crate::stream_proof::Term::N(0),
                    },
                );
            },
            "wrong register writes",
        );
        reject(
            backedge,
            |witness| {
                native_call_step_mut(witness).flags =
                    Some(crate::stream_proof::NativeFlagsWitness::Test {
                        width: 64,
                        value: crate::stream_proof::Term::N(0),
                        zf: crate::stream_proof::NativeFlagFact::True,
                        cf: crate::stream_proof::NativeFlagFact::False,
                    });
            },
            "wrong flags provenance",
        );

        // The exact recurrence memory effects are exposed once as workspace
        // effects; callee output/previous-row effects are not duplicated here.
        reject(
            backedge,
            |witness| {
                let write = witness
                    .steps
                    .iter_mut()
                    .find_map(|step| match step.memory.as_mut() {
                        Some(crate::stream_proof::NativeMemoryWitness::ReadWrite {
                            write, ..
                        }) => Some(write),
                        _ => None,
                    })
                    .expect("backedge total update is a read-write effect");
                *write = crate::stream_proof::Term::N(0);
            },
            "wrong workspace memory access",
        );
        reject(
            backedge,
            |witness| {
                let write = witness
                    .writes
                    .iter_mut()
                    .find(|write| write.offset == 8 && write.size == 8)
                    .unwrap();
                write.value = crate::stream_proof::Term::N(0);
            },
            "final workspace writes",
        );
        reject(
            backedge,
            |witness| {
                let write = witness
                    .writes
                    .iter_mut()
                    .find(|write| write.offset == 17 && write.size == 1)
                    .unwrap();
                write.value = crate::stream_proof::Term::N(0);
            },
            "final workspace writes",
        );
        reject(
            wrap,
            |witness| {
                let write = witness
                    .writes
                    .iter_mut()
                    .find(|write| write.offset == 17 && write.size == 1)
                    .unwrap();
                write.value = crate::stream_proof::Term::Plus(crate::stream_proof::Var::Col, 1);
            },
            "final workspace writes",
        );

        // The loop-header terminal is the exact induction state and canonical
        // private frame, not merely whatever state happened to survive.
        reject(
            backedge,
            |witness| {
                let crate::stream_proof::NativeTerminalWitness::LoopHeader { registers, .. } =
                    &mut witness.terminal
                else {
                    panic!("backedge terminal is the loop header")
                };
                registers[0].value = crate::stream_proof::Term::N(0);
            },
            "loop-header terminal registers differ",
        );
        reject(
            backedge,
            |witness| {
                let crate::stream_proof::NativeTerminalWitness::LoopHeader { frame, .. } =
                    &mut witness.terminal
                else {
                    panic!("backedge terminal is the loop header")
                };
                frame.sp = -48;
            },
            "loop-header terminal frame differs",
        );
        reject(
            backedge,
            |witness| {
                let branch = witness
                    .steps
                    .iter_mut()
                    .find_map(|step| step.branch.as_mut())
                    .unwrap();
                branch.taken = !branch.taken;
            },
            "wrong branch outcome",
        );

        // Witnesses cannot be transplanted between wrap and non-wrap column
        // cases, even after their metadata is adjusted to the target case.
        for (donor_id, target_id, target_case) in [(wrap, backedge, 0u16), (backedge, wrap, 32u16)]
        {
            let donor_step = steps
                .iter()
                .find(|step| step.obligation == donor_id)
                .unwrap();
            let Rule::CheckedNativeTransition { witness, .. } = &donor_step.rule else {
                panic!("backedge donor starts checked")
            };
            let mut donor = witness.clone();
            donor.case = target_case;
            let mut forged = steps.clone();
            *checked_native_witness_mut(&mut forged, target_id) = donor;
            assert!(check(&program, &obligations, &bitvectors, &forged).is_err());
        }

        // Nor can a backedge path be transplanted into an input-exit guard
        // case after only relabelling its metadata.
        let donor_step = steps
            .iter()
            .find(|step| step.obligation == backedge)
            .unwrap();
        let Rule::CheckedNativeTransition { witness, .. } = &donor_step.rule else {
            panic!("backedge donor starts checked")
        };
        let mut donor = witness.clone();
        donor.lemma = crate::stream_proof::Lemma::StepExit;
        donor.case = 1;
        let mut forged = steps.clone();
        *checked_native_witness_mut(&mut forged, "up_step.StepExit.1") = donor;
        assert!(check(&program, &obligations, &bitvectors, &forged).is_err());

        // Composition requires the exact callee dependency edge.
        let mut forged = steps.clone();
        let step = forged
            .iter_mut()
            .find(|step| step.obligation == backedge)
            .unwrap();
        assert_eq!(
            step.depends_on,
            ["up_step.StepBackedge.0.callee".to_string()]
        );
        step.depends_on.clear();
        assert!(check(&program, &obligations, &bitvectors, &forged).is_err());

        // Even consistently relabelling the regenerated callee obligation and
        // step cannot move the independently observed call-site byte offset.
        let mut wrong_obligations = obligations.clone();
        let mut forged = steps.clone();
        let callee_index = wrong_obligations
            .iter()
            .position(|item| item.id == "up_step.StepBackedge.0.callee")
            .unwrap();
        wrong_obligations[callee_index].offset += 1;
        forged[callee_index].offset += 1;
        assert!(check(&program, &wrong_obligations, &bitvectors, &forged).is_err());
    }

    #[test]
    fn scalar_native_commit_composition_witness_tampering_is_rejected() {
        let (program, obligations, bitvectors, steps) = scalar_native_stream_evidence();
        let backedge = "up_step.StepBackedge.0";
        let reject = |mutate: fn(&mut crate::stream_proof::NativeTransitionWitness), name: &str| {
            let mut forged = steps.clone();
            mutate(checked_native_witness_mut(&mut forged, backedge));
            let error = check(&program, &obligations, &bitvectors, &forged)
                .err()
                .unwrap_or_else(|| panic!("composition mutation unexpectedly accepted: {name}"));
            assert!(
                error.contains("wrong up_commit composition evidence"),
                "{name}: {error}"
            );
        };

        reject(
            |witness| native_call_step_mut(witness).callee = None,
            "composition removal",
        );
        reject(
            |witness| {
                native_composition_mut(witness).writes.pop();
            },
            "missing previous-row write",
        );
        reject(
            |witness| native_composition_mut(witness).writes.reverse(),
            "write order",
        );
        reject(
            |witness| {
                native_composition_mut(witness).writes[0].address = crate::stream_proof::Term::Ptr(
                    crate::stream_proof::Address::Input,
                    0,
                    Some(crate::stream_proof::Var::Processed),
                );
            },
            "output-write footprint",
        );
        reject(
            |witness| {
                native_composition_mut(witness).writes[0].value = crate::stream_proof::Term::N(0);
            },
            "restored-byte relation",
        );
        reject(
            |witness| native_composition_mut(witness).nested_calls.reverse(),
            "nested callee order",
        );
        reject(
            |witness| native_composition_mut(witness).nested_calls[0].return_offset += 1,
            "nested return offset",
        );
        reject(
            |witness| native_composition_mut(witness).stack.caller_sp = 0,
            "ABI frame",
        );
        reject(
            |witness| native_composition_mut(witness).stack.max_private_bytes = 24,
            "private frame footprint",
        );
        reject(
            |witness| native_composition_mut(witness).stack.final_private_bytes = 8,
            "stack balance",
        );
        reject(
            |witness| {
                native_composition_mut(witness).callee_saved[0].value =
                    crate::stream_proof::Term::N(0);
            },
            "callee-saved closure",
        );
    }

    #[test]
    fn scalar_native_commit_chain_artifact_mutations_are_rejected() {
        let (program, obligations, bitvectors, steps) = scalar_native_stream_evidence();
        let Program::Native(entries) = &program else {
            panic!("scalar native stream artifact")
        };
        let reject = |mutate: fn(&mut BTreeMap<Role, crate::native::Code>), expected: &str| {
            let mut wrong_entries = entries.clone();
            mutate(&mut wrong_entries);
            let error = check(
                &Program::Native(wrong_entries),
                &obligations,
                &bitvectors,
                &steps,
            )
            .err()
            .unwrap_or_else(|| panic!("artifact mutation unexpectedly accepted: {expected}"));
            assert!(error.contains(expected), "{expected}: {error}");
        };

        // ABI/contract instantiation: the scalar span register must be exactly one.
        reject(
            |entries| {
                for instruction in entries.get_mut(&Role::UpStep).unwrap().values_mut() {
                    if matches!(instruction.0, crate::native::Op::Stream("mov ecx, 1")) {
                        instruction.0 = crate::native::Op::Stream("mov ecx, 16");
                    }
                }
            },
            "mov ecx, 16",
        );

        reject(
            |entries| {
                let code = entries.get_mut(&Role::UpSpan).unwrap();
                let (at, next) = code
                    .iter()
                    .find_map(|(&at, (op, next))| {
                        matches!(op, crate::native::Op::Inc(crate::native::Reg::S))
                            .then_some((at, *next))
                    })
                    .unwrap();
                code.remove(&at);
                code.insert(at, (crate::native::Op::Jump(true, at + 2), at + 2));
                code.insert(at + 2, (crate::native::Op::Nop, next));
            },
            "branch uses unspecified flags",
        );

        // Footprint: removing up_span's only data store leaves fewer than the
        // exact two ordered writes rather than silently inheriting a contract.
        reject(
            |entries| {
                let store = entries[&Role::UpSpan]
                    .iter()
                    .find_map(|(&at, (op, _))| matches!(op, crate::native::Op::Store).then_some(at))
                    .unwrap();
                entries
                    .get_mut(&Role::UpSpan)
                    .unwrap()
                    .get_mut(&store)
                    .unwrap()
                    .0 = crate::native::Op::Load;
            },
            "initialized byte footprint",
        );

        // Nested ordering: a copy-first chain is not the admitted composition.
        reject(
            |entries| {
                let calls: Vec<_> = entries[&Role::UpCommit]
                    .iter()
                    .filter_map(|(&at, (op, _))| {
                        matches!(op, crate::native::Op::Call(_)).then_some(at)
                    })
                    .collect();
                assert_eq!(calls.len(), 2);
                let targets: Vec<_> = calls
                    .iter()
                    .map(|at| match entries[&Role::UpCommit][at].0 {
                        crate::native::Op::Call(target) => target,
                        _ => unreachable!(),
                    })
                    .collect();
                for (at, target) in calls.iter().zip(targets.iter().rev()) {
                    entries
                        .get_mut(&Role::UpCommit)
                        .unwrap()
                        .get_mut(at)
                        .unwrap()
                        .0 = crate::native::Op::Call(*target);
                }
            },
            "exact ordered callee",
        );

        // Frame balance: replacing the final restore pop with another push is
        // not erased by the outer callee-saved register rule.
        reject(
            |entries| {
                let pop = entries[&Role::UpCommit]
                    .iter()
                    .filter_map(|(&at, (op, _))| {
                        matches!(op, crate::native::Op::Pop(crate::native::Reg::S)).then_some(at)
                    })
                    .last()
                    .unwrap();
                entries
                    .get_mut(&Role::UpCommit)
                    .unwrap()
                    .get_mut(&pop)
                    .unwrap()
                    .0 = crate::native::Op::Push(crate::native::Reg::S);
            },
            "modified or unbalanced stack",
        );

        // Callee-saved closure is an explicit property of the admitted nested
        // instruction alphabet, not an accidental consequence of this fixture.
        reject(
            |entries| {
                let first = *entries[&Role::UpCommit].first_key_value().unwrap().0;
                entries
                    .get_mut(&Role::UpCommit)
                    .unwrap()
                    .get_mut(&first)
                    .unwrap()
                    .0 = crate::native::Op::Stream("push rbx");
            },
            "composition alphabet",
        );
    }

    #[test]
    fn scalar_native_stream_rank_certificate_dependency_and_inventory_tampering_is_rejected() {
        let (program, obligations, bitvectors, steps) = scalar_native_stream_evidence();
        check(&program, &obligations, &bitvectors, &steps).unwrap();

        // Scalar native uses the same target-independent arithmetic certificate
        // as scalar Wasm; only the machine-path witnesses are target-specific.
        let (_, wasm_obligations, wasm_bitvectors, wasm_steps) = scalar_wasm_stream_evidence();
        let rank_witness = |steps: &[Step]| {
            let step = steps
                .iter()
                .find(|step| step.obligation == "up_step.StepRank.0")
                .unwrap();
            let Rule::CheckedStreamRank { witness, .. } = &step.rule else {
                panic!("scalar rank starts checked")
            };
            witness.clone()
        };
        assert_eq!(rank_witness(&steps), rank_witness(&wasm_steps));

        // A missing, reordered or wrong structural dependency is rejected even
        // though every replacement edge is acyclic and names an earlier step.
        let mut forged = steps.clone();
        let removed = rank_step_mut(&mut forged).depends_on.remove(1);
        assert_eq!(removed, "up_step.StepBackedge.0");
        let error = check(&program, &obligations, &bitvectors, &forged).unwrap_err();
        assert!(error.contains("invalid proof step"), "{error}");

        let mut forged = steps.clone();
        rank_step_mut(&mut forged).depends_on.swap(0, 1);
        let error = check(&program, &obligations, &bitvectors, &forged).unwrap_err();
        assert!(error.contains("invalid proof step"), "{error}");

        let mut forged = steps.clone();
        rank_step_mut(&mut forged).depends_on[0] = "up_step.StepEntry.1".into();
        let error = check(&program, &obligations, &bitvectors, &forged).unwrap_err();
        assert!(error.contains("invalid proof step"), "{error}");

        // The rank fact is inside the scalar native machine-checked slice, so
        // downgrading it to the formerly correct explicit assumption is now a
        // proof mutation rather than an equivalent encoding.
        let mut forged = steps.clone();
        rank_step_mut(&mut forged).rule = Rule::AssumedTransition {
            lemma: crate::stream_proof::Lemma::StepRank,
            case: 0,
            reason: crate::stream_proof::LegacyTransitionReason::StepRankOutsideMachineCheckedSlice,
        };
        let error = check(&program, &obligations, &bitvectors, &forged).unwrap_err();
        assert!(error.contains("invalid proof step"), "{error}");

        // Every field of the arithmetic certificate is evidence, not a hint:
        // changing the capacity, span, measure, invariant, guards, recurrence
        // or frame must fail closed.
        for mutate in [
            (|witness: &mut crate::stream_proof::StreamRankWitness| witness.capacity = 0)
                as fn(&mut crate::stream_proof::StreamRankWitness),
            |witness| witness.span = 2,
            |witness| witness.measure_length = crate::stream_proof::Var::OutputLen,
            |witness| {
                witness.invariant.pop();
            },
            |witness| {
                witness.backedge_guard.pop();
            },
            |witness| {
                witness.recurrence.total = crate::stream_proof::RankUpdate::AddNoWrap {
                    value: crate::stream_proof::Var::Total,
                    amount: 16,
                };
            },
            |witness| {
                witness.frame.pop();
            },
        ] {
            let mut forged = steps.clone();
            mutate(checked_rank_witness_mut(&mut forged));
            let error = check(&program, &obligations, &bitvectors, &forged).unwrap_err();
            assert!(error.contains("invalid proof step"), "{error}");
        }

        // The artifact-specific application is the structural span inventory
        // regenerated with the obligations. A widened or unknown inventory is
        // rejected independently of the certificate's own span field.
        let mut widened = obligations.clone();
        let callee_index = widened
            .iter()
            .position(|item| item.id == "up_step.StepBackedge.0.callee")
            .unwrap();
        widened[callee_index].length = Some(16);
        assert!(stream_rank_inventory(&widened).is_err());
        assert!(
            crate::stream_proof::validate_stream_rank(
                &crate::stream_proof::scalar_stream_rank_certificate(),
                &[1, 16],
            )
            .is_err()
        );
        let mut forged = steps.clone();
        forged[callee_index].length = Some(16);
        assert!(check(&program, &widened, &bitvectors, &forged).is_err());

        let mut unknown = obligations.clone();
        unknown[callee_index].length = Some(2);
        assert!(stream_rank_inventory(&unknown).is_err());

        // Although the arithmetic certificate is target-independent, the whole
        // proof is not substitutable across artifacts: native path witnesses do
        // not prove the scalar Wasm artifact and vice versa.
        assert!(
            check(
                &scalar_wasm_stream_program(),
                &obligations,
                &bitvectors,
                &steps
            )
            .is_err()
        );
        assert!(check(&program, &wasm_obligations, &wasm_bitvectors, &wasm_steps).is_err());
    }

    #[test]
    fn scalar_wasm_stream_witness_tampering_is_rejected() {
        let (program, obligations, bitvectors, steps) = scalar_wasm_stream_evidence();
        let reject = |obligation: &str,
                      mutate: fn(&mut crate::stream_proof::WasmTransitionWitness),
                      expected: &str| {
            let mut forged = steps.clone();
            mutate(checked_witness_mut(&mut forged, obligation));
            let error = check(&program, &obligations, &bitvectors, &forged)
                .err()
                .unwrap_or_else(|| {
                    panic!("mutation unexpectedly accepted for {obligation}: {expected}")
                });
            assert!(error.contains(expected), "{expected}: {error}");
        };
        let init = "up_init.InitCases.0";
        let exit = "up_step.StepExit.3";

        reject(
            init,
            |witness| witness.steps[0].pc += 1,
            "wrong program counter",
        );
        reject(
            init,
            |witness| {
                let branch = witness
                    .steps
                    .iter_mut()
                    .find_map(|step| step.branch.as_mut())
                    .unwrap();
                match branch {
                    crate::stream_proof::WasmBranchWitness::If { taken }
                    | crate::stream_proof::WasmBranchWitness::BrIf { taken } => *taken = !*taken,
                }
            },
            "wrong branch outcome",
        );
        reject(
            init,
            |witness| {
                let step = witness
                    .steps
                    .iter_mut()
                    .find(|step| {
                        matches!(
                            step.memory,
                            Some(crate::stream_proof::WasmMemoryWitness::Write { .. })
                        )
                    })
                    .unwrap();
                step.memory = None;
            },
            "wrong workspace memory access",
        );
        reject(
            init,
            |witness| {
                witness.writes.pop();
            },
            "final workspace writes",
        );
        reject(
            init,
            |witness| {
                witness.steps[0]
                    .locals
                    .push(crate::stream_proof::Term::N(0))
            },
            "wrong operand stack or locals",
        );
        reject(
            exit,
            |witness| {
                let crate::stream_proof::WasmTerminalWitness::Returned { result, .. } =
                    &mut witness.terminal
                else {
                    panic!("step-exit witness returns")
                };
                let crate::stream_proof::Term::Reply(code) = result else {
                    panic!("step-exit result is a packed stream reply")
                };
                *result = crate::stream_proof::Term::Reply(*code + 1);
            },
            "terminal result packing",
        );
        reject(init, |witness| witness.case ^= 1, "role, lemma or case");
        reject(
            init,
            |witness| witness.role = Role::UpReset,
            "role, lemma or case",
        );

        // A legacy assumption is explicit, but it is not an acceptable rule for
        // a fact inside the machine-checked scalar Wasm slice.
        let mut forged = steps.clone();
        let step = forged
            .iter_mut()
            .find(|step| step.obligation == init)
            .unwrap();
        let Rule::CheckedWasmTransition { lemma, case, .. } = step.rule else {
            panic!("init fact starts checked")
        };
        step.rule = Rule::AssumedTransition {
            lemma,
            case,
            reason: crate::stream_proof::LegacyTransitionReason::TargetOutsideMachineCheckedSlice,
        };
        assert!(check(&program, &obligations, &bitvectors, &forged).is_err());

        // A witness cannot be transplanted across roles or cases, even when
        // both facts are machine-checked scalar Wasm transitions.
        let donor = steps.iter().find(|step| step.obligation == init).unwrap();
        let Rule::CheckedWasmTransition { witness, .. } = &donor.rule else {
            panic!("init donor")
        };
        let donor = witness.clone();
        let mut forged = steps.clone();
        let target = forged
            .iter_mut()
            .find(|step| step.obligation == "up_reset.ResetEstablishes.0")
            .unwrap();
        let Rule::CheckedWasmTransition {
            witness: target_witness,
            ..
        } = &mut target.rule
        else {
            panic!("reset target starts checked")
        };
        *target_witness = donor;
        assert!(check(&program, &obligations, &bitvectors, &forged).is_err());

        // A checked backedge composition must explicitly depend on the proof
        // of the up_commit contract instance used by that iteration.
        let mut forged = steps.clone();
        let step = forged
            .iter_mut()
            .find(|step| step.obligation == "up_step.StepBackedge.0")
            .unwrap();
        assert_eq!(
            step.depends_on,
            ["up_step.StepBackedge.0.callee".to_string()]
        );
        step.depends_on.clear();
        assert!(check(&program, &obligations, &bitvectors, &forged).is_err());

        // Even if a forged proof consistently rewrites both the regenerated
        // callee obligation and its step, the compositional offset must still
        // be the call offset independently observed while validating the
        // backedge witness.
        let mut wrong_obligations = obligations.clone();
        let mut forged = steps.clone();
        let callee_index = wrong_obligations
            .iter()
            .position(|item| item.id == "up_step.StepBackedge.0.callee")
            .unwrap();
        wrong_obligations[callee_index].offset += 1;
        forged[callee_index].offset += 1;
        assert!(check(&program, &wrong_obligations, &bitvectors, &forged).is_err());

        // The finite rank rule is bound to the model capacity and the exact
        // structural span inventory rather than being a label-only success.
        for mutate in [
            (|witness: &mut crate::stream_proof::StreamRankWitness| witness.capacity = 0)
                as fn(&mut crate::stream_proof::StreamRankWitness),
            (|witness: &mut crate::stream_proof::StreamRankWitness| witness.span = 2)
                as fn(&mut crate::stream_proof::StreamRankWitness),
            (|witness: &mut crate::stream_proof::StreamRankWitness| {
                witness.invariant.pop();
            }) as fn(&mut crate::stream_proof::StreamRankWitness),
        ] {
            let mut forged = steps.clone();
            let step = forged
                .iter_mut()
                .find(|step| step.obligation == "up_step.StepRank.0")
                .unwrap();
            let Rule::CheckedStreamRank { witness, .. } = &mut step.rule else {
                panic!("rank fact starts checked")
            };
            mutate(witness);
            assert!(check(&program, &obligations, &bitvectors, &forged).is_err());
        }

        // The arithmetic rank certificate is target-independent, but the Wasm
        // path witnesses are not evidence for the scalar native artifact.
        assert!(
            check(
                &scalar_native_stream_program(),
                &obligations,
                &bitvectors,
                &steps
            )
            .is_err()
        );
    }

    #[test]
    fn prover_request_stream_hints_are_linked_but_untrusted() {
        let program = scalar_wasm_stream_program();
        let derived = program.derive(FUEL).unwrap();
        let request = ProverRequest::encode_with_stream_hints(
            &derived.obligations,
            &derived.stream_witnesses,
        )
        .unwrap();
        let (obligations, hints) = request.decode_with_witnesses().unwrap();
        assert_eq!(hints.wasm.len(), 78);

        let mut duplicate = request.clone();
        duplicate
            .stream_witnesses
            .push(duplicate.stream_witnesses[0].clone());
        assert!(duplicate.decode_with_witnesses().is_err());

        let mut wrong_case = request.clone();
        wrong_case.stream_witnesses[0].witness.case ^= 1;
        assert!(wrong_case.decode_with_witnesses().is_err());

        // Dropping the hint does not make the hint authoritative or required
        // for generation; it only downgrades the generated step to an explicit
        // assumption, which artifact-aware evidence checking rejects for this
        // scalar Wasm terminal fact.
        let target = hints.wasm[0].obligation.clone();
        let reduced_wasm: Vec<_> = hints
            .wasm
            .iter()
            .filter(|hint| hint.obligation != target)
            .cloned()
            .collect();
        let reduced = crate::stream_proof::StreamWitnessHints {
            wasm: reduced_wasm,
            native: Vec::new(),
        };
        let Decision::Evidence { steps, .. } =
            produce_with_stream_hints(&obligations, &reduced).unwrap()
        else {
            panic!("hintless terminal fact becomes an explicit assumption")
        };
        let step = steps.iter().find(|step| step.obligation == target).unwrap();
        assert!(matches!(step.rule, Rule::AssumedTransition { .. }));
        assert!(check(&program, &obligations, &[], &steps).is_err());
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
        // The deterministic counterexample search is only a refutation aid.
        // It neither proves nor disproves semantic equality, so this fail-closed
        // incomplete case is a generator error rather than evidence.
        assert!(produce(&obligations).is_err());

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

        let (_, _, _, stream_steps) = scalar_wasm_stream_evidence();
        let checked = stream_steps
            .iter()
            .find(|step| matches!(step.rule, Rule::CheckedWasmTransition { .. }))
            .unwrap();
        let mut witness_rule = serde_json::to_value(&checked.rule).unwrap();
        witness_rule["witness"]
            .as_object_mut()
            .unwrap()
            .insert("extension".into(), json!(true));
        assert!(serde_json::from_value::<Rule>(witness_rule).is_err());
        let mut missing = serde_json::to_value(&checked.rule).unwrap();
        missing["witness"].as_object_mut().unwrap().remove("steps");
        assert!(serde_json::from_value::<Rule>(missing).is_err());

        assert!(check_format(EVIDENCE_FORMAT).is_ok());
        assert!(check_format("amber-machine-evidence-v11").is_err());
        assert!(check_format("amber-machine-evidence-v5").is_err());
    }
}
