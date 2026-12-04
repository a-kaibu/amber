use crate::{
    bits::{BitByte, Bv},
    common::*,
    machine::{Byte, Claim, Diagnostic, Obligation, Region, Status, Word},
    wasi::HostEvent,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

/// Version of the machine-checkable evidence representation. This is distinct
/// from the outer proof-document schema, which also binds the artifact and model.
pub const EVIDENCE_FORMAT: &str = "amber-machine-evidence-v8";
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
        bitvector: Bv,
    },
    CheckedDispatch {
        blocks: usize,
    },
    VerifiedCallee {
        role: Role,
        witness: CalleeWitness,
    },
    CheckedTransition {
        lemma: crate::stream_proof::Lemma,
        case: u16,
    },
    CheckedHostEvent {
        request: HostEvent,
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

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "input")]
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
    #[serde(rename = "crc32")]
    Crc32 {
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
    WasiStdout,
}

impl Input {
    pub fn entry_length(&self) -> (Role, Option<usize>) {
        match *self {
            Self::Add { .. } => (Role::Add, None),
            Self::Copy { len, .. } => (Role::Copy, Some(len)),
            Self::Sub { len, .. } => (Role::SubSpan, Some(len)),
            Self::Sub4 { len, .. } => (Role::Sub4Span, Some(len)),
            Self::Avg { len, .. } => (Role::AvgSpan, Some(len)),
            Self::Crc32 { len, .. } => (Role::Crc32Span, Some(len)),
            Self::Up { len, commit, .. } => (
                if commit { Role::UpCommit } else { Role::UpSpan },
                Some(len),
            ),
            Self::ProcessEntry => (Role::Start, None),
            Self::WasiStdout => (Role::WasiStart, None),
        }
    }
}

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "decision")]
pub enum Decision {
    Evidence { format: String, steps: Vec<Step> },
    Counterexample { obligation: String, input: Input },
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
fn bv_counterexample(actual: &Bv, expected: &Bv, len: usize) -> Answer<Input> {
    let atoms: BTreeSet<_> = actual.atoms().chain(expected.atoms()).collect();
    let zero = || -> [Vec<u8>; 3] { std::array::from_fn(|_| vec![0; CAP]) };
    let inputs = zero();
    if bv_differs(actual, expected, &inputs) {
        let [source, previous, prior_output] = inputs;
        return Ok(Input::Avg {
            len,
            source,
            previous,
            prior_output,
        });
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
                return Ok(Input::Avg {
                    len,
                    source,
                    previous,
                    prior_output,
                });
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
            return Ok(Input::Avg {
                len,
                source,
                previous,
                prior_output,
            });
        }
    }
    Err("could not construct nonlinear bitvector counterexample".into())
}

pub fn produce(obligations: &[Obligation]) -> Answer<Decision> {
    let mut steps = Vec::new();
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
                        Role::Crc32Span
                            if atoms.iter().all(|atom| atom.region == Region::Input)
                                && previous.iter().all(|byte| *byte == 0)
                                && prior_output.iter().all(|byte| *byte == 0) =>
                        {
                            Input::Crc32 {
                                len,
                                source,
                                prior_output,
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
                    if obligation.entry != Role::AvgSpan {
                        return Err("unexpected nonlinear bitvector contract".into());
                    }
                    return Ok(Decision::Counterexample {
                        obligation: obligation.id.clone(),
                        input: bv_counterexample(actual, expected, len)?,
                    });
                }
                Rule::SameBvByte {
                    width: 8,
                    bitvector: actual.clone(),
                }
            }
            Claim::HostEvent { actual, expected } => {
                if actual != expected {
                    return Ok(Decision::Counterexample {
                        obligation: obligation.id.clone(),
                        input: Input::WasiStdout,
                    });
                }
                Rule::CheckedHostEvent {
                    request: (*actual).clone(),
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
            Claim::Transition { lemma, case } => Rule::CheckedTransition {
                lemma: *lemma,
                case: *case,
            },
        };
        let depends_on = if index > 0 && matches!(obligation.claim, Claim::Transition { .. }) {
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
        steps,
    })
}

pub fn check(obligations: &[Obligation], steps: &[Step]) -> Answer<()> {
    require(
        obligations.len() == steps.len(),
        "proof step count differs from regenerated obligations",
    )?;
    validate_dependencies(steps)?;
    for (index, (obligation, step)) in obligations.iter().zip(steps).enumerate() {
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
                *width == 8 && actual == bitvector && expected == bitvector
            }
            (Claim::HostEvent { actual, expected }, Rule::CheckedHostEvent { request }) => {
                actual == request && expected == request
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
            (Claim::Transition { lemma, case }, Rule::CheckedTransition { lemma: l, case: c }) => {
                lemma == l && case == c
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
    if let (Role::WasiStart, Claim::HostEvent { actual, expected }, Input::WasiStdout) =
        (condition.entry, &condition.claim, input)
    {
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
                "observed {}, required {}",
                serde_json::to_string(actual).map_err(|e| e.to_string())?,
                serde_json::to_string(expected).map_err(|e| e.to_string())?
            ),
        });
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
        _ => return Err("counterexample input has the wrong shape".into()),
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
        check(&obligations, &steps).unwrap();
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
        let error = check(&obligations, &forged).unwrap_err();
        assert!(error.contains("invalid proof step"), "{error}");
        let forged = vec![Step {
            obligation: obligations[0].id.clone(),
            entry: Role::UpSpan,
            offset: 0,
            length: Some(4),
            depends_on: Vec::new(),
            rule: Rule::SameByte { atom: expected },
        }];
        assert!(check(&obligations, &forged).is_err());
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
        let Decision::Evidence { format, steps } = produce(&equal).unwrap() else {
            panic!("equal GF(2) bytes produce evidence");
        };
        assert_eq!(format, "amber-machine-evidence-v8");
        check(&equal, &steps).unwrap();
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
            assert!(check(&obligations, &forged).is_err());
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
        let Decision::Evidence { format, steps } = produce(&obligations).unwrap() else {
            panic!("byte obligations are constructed to be valid");
        };
        assert_eq!(format, EVIDENCE_FORMAT);
        (obligations, steps)
    }

    #[test]
    fn produced_callee_witnesses_audit_and_cover_stream_facts() {
        let stream_callee = "up_step.StepExit.3.callee";
        let stream_transition = "up_step.StepExit.3";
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
                    lemma: crate::stream_proof::Lemma::StepExit,
                    case: 3,
                },
            },
        ];
        let Decision::Evidence { format, steps } = produce(&obligations).unwrap() else {
            panic!("synthetic contract obligations are valid");
        };
        assert_eq!(format, EVIDENCE_FORMAT);
        check(&obligations, &steps).unwrap();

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
        let error = check(&obligations, &steps).unwrap_err();
        assert!(error.contains("duplicate dependency"), "{error}");

        let (_, mut steps) = word_steps();
        steps[1].depends_on = vec!["missing".into()];
        let error = check(&obligations, &steps).unwrap_err();
        assert!(error.contains("unknown dependency"), "{error}");

        let (_, mut steps) = word_steps();
        steps[0].depends_on = vec!["a".into()];
        let error = check(&obligations, &steps).unwrap_err();
        assert!(error.contains("depends on itself"), "{error}");

        let (_, mut steps) = word_steps();
        steps[0].depends_on = vec!["b".into()];
        steps[1].depends_on = vec!["a".into()];
        let error = check(&obligations, &steps).unwrap_err();
        assert!(error.contains("cycle"), "{error}");

        let (_, mut steps) = word_steps();
        steps[1].depends_on = vec!["a".into()];
        steps.swap(0, 1);
        let error = check(&obligations, &steps).unwrap_err();
        assert!(error.contains("does not precede"), "{error}");
    }

    #[test]
    fn callee_witness_tampering_is_rejected() {
        let (obligations, steps) = contract_and_caller();
        check(&obligations, &steps).unwrap();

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
            let error = check(&obligations, &steps).unwrap_err();
            assert!(error.contains("callee-contract witness"), "{error}");
        }
    }

    #[test]
    fn host_event_evidence_is_exact_and_mismatches_are_replayed() {
        let expected = HostEvent::fixed_stdout_request();
        let obligation = |actual| Obligation {
            id: "wasi_start.stdout-fixed-request".into(),
            entry: Role::WasiStart,
            offset: 103,
            length: None,
            claim: Claim::HostEvent {
                actual,
                expected: expected.clone(),
            },
        };

        let obligations = vec![obligation(expected.clone())];
        let Decision::Evidence { steps, .. } = produce(&obligations).unwrap() else {
            panic!("the exact host event produces evidence");
        };
        check(&obligations, &steps).unwrap();
        assert_eq!(
            serde_json::to_value(&steps[0].rule).unwrap(),
            json!({
                "rule": "checked_host_event",
                "request": {
                    "event": "wasi_fd_write",
                    "fd": 1,
                    "iovs": 0,
                    "iovs_len": 1,
                    "nwritten": 8,
                }
            })
        );

        let wrong = HostEvent::WasiFdWrite {
            fd: 2,
            iovs: 0,
            iovs_len: 1,
            nwritten: 8,
        };
        let obligations = vec![obligation(wrong)];
        let Decision::Counterexample { obligation, input } = produce(&obligations).unwrap() else {
            panic!("a changed host event scalar must be refuted");
        };
        assert_eq!(obligation, "wasi_start.stdout-fixed-request");
        assert_eq!(input, Input::WasiStdout);
        let diagnostic = counterexample(&obligations, &obligation, &input).unwrap();
        assert_eq!(diagnostic.status, Status::Refuted);
        assert!(diagnostic.message.contains("\"fd\":2"), "{diagnostic:?}");

        let mut forged = steps;
        forged[0].entry = Role::WasiStart;
        let error = check(&obligations, &forged).unwrap_err();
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

        assert!(check_format(EVIDENCE_FORMAT).is_ok());
        assert!(check_format("amber-machine-evidence-v5").is_err());
    }
}
