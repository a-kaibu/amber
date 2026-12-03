use crate::{
    common::*,
    machine::{Byte, Claim, Diagnostic, Obligation, Status, Word},
};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet, VecDeque};

/// Version of the machine-checkable evidence representation. This is distinct
/// from the outer proof-document schema, which also binds the artifact and model.
pub const EVIDENCE_FORMAT: &str = "amber-machine-evidence-v4";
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
        difference: [u64; 3],
    },
    SameByte {
        atom: Byte,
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
    Up {
        len: usize,
        filtered: Vec<u8>,
        previous: Vec<u8>,
        prior_output: Vec<u8>,
        commit: bool,
    },
    ProcessEntry,
}

impl Input {
    pub fn entry_length(&self) -> (Role, Option<usize>) {
        match *self {
            Self::Add { .. } => (Role::Add, None),
            Self::Copy { len, .. } => (Role::Copy, Some(len)),
            Self::Up { len, commit, .. } => (
                if commit { Role::UpCommit } else { Role::UpSpan },
                Some(len),
            ),
            Self::ProcessEntry => (Role::Start, None),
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

pub fn produce(obligations: &[Obligation]) -> Answer<Decision> {
    let mut steps = Vec::new();
    for (index, obligation) in obligations.iter().enumerate() {
        let rule = match obligation.claim {
            Claim::Word { actual, expected } => {
                let difference = actual.combine(expected, true, u64::MAX).0;
                if difference != [0; 3] {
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
                    let mut inputs: [Vec<u8>; 3] = std::array::from_fn(|_| vec![0; CAP]);
                    // For affine bytes, zero and the basis vectors distinguish any two terms.
                    for point in 0..=3 * CAP {
                        if point > 0 {
                            let i = point - 1;
                            inputs[i / CAP][i % CAP] = 1;
                        }
                        let [source, previous, prior_output] = &inputs;
                        let different = actual.eval(source, previous, prior_output)
                            != expected.eval(source, previous, prior_output);
                        if different {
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
                        if point > 0 {
                            let i = point - 1;
                            inputs[i / CAP][i % CAP] = 0;
                        }
                    }
                    return Err("could not construct byte counterexample".into());
                }
                Rule::SameByte { atom: actual }
            }
            Claim::Callee { role } => {
                let length = obligation
                    .length
                    .ok_or("callee obligation length missing")?;
                Rule::VerifiedCallee {
                    role,
                    witness: callee_witness(obligations, role, length, index)?,
                }
            }
            Claim::VectorDispatch { blocks } => Rule::CheckedDispatch { blocks },
            Claim::Transition { lemma, case } => Rule::CheckedTransition { lemma, case },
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
        let matches = match (obligation.claim, &step.rule) {
            (
                Claim::Word {
                    actual: Word(a),
                    expected: Word(b),
                },
                Rule::AffineZero { difference },
            ) => {
                *difference == [0; 3]
                    && a.iter()
                        .zip(b)
                        .zip(difference)
                        .all(|((a, b), d)| b.wrapping_add(*d) == *a)
            }
            (Claim::Byte { actual, expected }, Rule::SameByte { atom }) => {
                actual == *atom && expected == *atom
            }
            (
                Claim::Callee { role },
                Rule::VerifiedCallee {
                    role: checked,
                    witness,
                },
            ) => {
                if role == *checked {
                    check_callee_witness(obligations, index, role, step.length, witness)?;
                    true
                } else {
                    false
                }
            }
            (Claim::Transition { lemma, case }, Rule::CheckedTransition { lemma: l, case: c }) => {
                lemma == *l && case == *c
            }
            (Claim::VectorDispatch { blocks }, Rule::CheckedDispatch { blocks: checked }) => {
                blocks == *checked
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
    let values = match (condition.entry, condition.claim, input) {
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
    actual: Byte,
    expected: Byte,
    source: &[u8],
    previous: &[u8],
    output: &[u8],
) -> Answer<(u64, u64)> {
    let evaluate = |term: Byte| {
        term.eval(source, previous, output)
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
        serde_json::from_value(json!({"constant":0,"terms":[null,null]})).unwrap()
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
                actual: Word::SUM,
                expected: Word::SUM,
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
        assert!(check_format("amber-machine-evidence-v3").is_err());
    }
}
