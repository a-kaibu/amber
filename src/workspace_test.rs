use crate::{
    common::{Answer, CAP, COPY, COPY64, FUEL, UP_STEP, parse_json, require},
    evidence::Input,
    machine::Program,
    up,
    workspace::TestPlan,
};
use serde::Deserialize;
use serde_json::Value;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CopyCorpus {
    schema: String,
    cases: Vec<CopyCase>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CopyCase {
    len: usize,
    source: Vec<u8>,
    output: Vec<u8>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct StreamCorpus {
    schema: String,
    operations: Vec<up::Operation>,
}

/// One case of a custom-entry corpus: the input bytes and length, plus the
/// expectations the entry's contract shape supports.  `result` is the
/// integer register result of an input-len entry; `output` is the output
/// region contents at capacity for a memory-writing entry.  A case must
/// carry at least one expectation, and every expectation is checked — a
/// case that expects nothing tests nothing.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CustomCase {
    len: usize,
    input: Vec<u8>,
    #[serde(default)]
    result: Option<u32>,
    #[serde(default)]
    output: Option<Vec<u8>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CustomCorpus {
    schema: String,
    cases: Vec<CustomCase>,
}

pub enum TestData {
    Copy(Vec<CopyCase>),
    Stream(Vec<up::Operation>),
    Custom(Vec<CustomCase>),
}

pub fn parse(test: &TestPlan, bytes: &[u8]) -> Answer<TestData> {
    match test.id.as_str() {
        COPY | COPY64 => {
            let corpus: CopyCorpus = parse_json(bytes)?;
            let capacity = if test.id == COPY { 8 } else { CAP };
            require(
                corpus.schema == "amber-copy-test-v1"
                    && !corpus.cases.is_empty()
                    && corpus.cases.iter().all(|case| {
                        case.len <= capacity
                            && case.source.len() == capacity
                            && case.output.len() == capacity
                    }),
                "invalid copy test corpus",
            )?;
            Ok(TestData::Copy(corpus.cases))
        }
        UP_STEP => {
            let corpus: StreamCorpus = parse_json(bytes)?;
            require(
                corpus.schema == "amber-up-test-v1" && !corpus.operations.is_empty(),
                "invalid stream test corpus",
            )?;
            Ok(TestData::Stream(corpus.operations))
        }
        _ => {
            // User-declared spec contracts test through the custom corpus
            // shape; the entry's specification decides which expectations
            // are meaningful, validated against the registered spec.
            let corpus: CustomCorpus = parse_json(bytes)?;
            require(
                corpus.schema == "amber-custom-test-v1" && !corpus.cases.is_empty(),
                "invalid custom test corpus",
            )?;
            let entry_name = test
                .entry
                .as_deref()
                .ok_or_else(|| format!("custom test {} names no entry", test.name))?;
            let entry = crate::registry::entry(entry_name)
                .ok_or_else(|| format!("custom test entry {entry_name} is not registered"))?;
            // The arena is CAP bytes for every composite program - the
            // buffers are exactly that size - but a case is only meaningful
            // up to the entry's own contract bound: longer cases would
            // exercise behavior verification never covered.
            let capacity = crate::common::CAP;
            let bound = entry.spec.max_len;
            // The corpus shape carries one input buffer only: entries
            // reading a previous buffer would test against silent zeros,
            // passing or failing for reasons the author cannot see.  They
            // are refused precisely until the corpus shape grows previous
            // data - testing must never be vacuous.
            require(
                entry.spec.abi != crate::spec::Abi::OutputInputPreviousLen,
                format!(
                    "{}: entry reads a previous buffer, which the custom corpus shape cannot supply",
                    test.name
                ),
            )?;
            let has_result = entry.spec.result_expr().is_some();
            let writes_output = entry.spec.abi != crate::spec::Abi::InputLen;
            for case in &corpus.cases {
                require(
                    case.len <= bound
                        && case.input.len() == case.len
                        && (case.result.is_some() || case.output.is_some()),
                    format!("{}: invalid custom test case", test.name),
                )?;
                require(
                    case.result.is_none() || has_result,
                    format!(
                        "{}: case expects a result the contract does not declare",
                        test.name
                    ),
                )?;
                require(
                    case.output.is_none() || writes_output,
                    format!(
                        "{}: case expects output the contract does not write",
                        test.name
                    ),
                )?;
                if let Some(output) = &case.output {
                    require(
                        output.len() == capacity,
                        format!("{}: output expectation must cover the capacity", test.name),
                    )?;
                }
            }
            Ok(TestData::Custom(corpus.cases))
        }
    }
}

pub fn run(program: &Program, test: &TestPlan, bytes: &[u8]) -> Answer<usize> {
    match parse(test, bytes)? {
        TestData::Copy(cases) => {
            for case in &cases {
                let mut expected = case.output.clone();
                expected[..case.len].copy_from_slice(&case.source[..case.len]);
                let output = program
                    .model_copy(case.len, &case.source, &case.output)
                    .map_err(|failure| failure.message)?;
                require(
                    output == expected,
                    format!("{}: copy model output differs", test.name),
                )?;
            }
            Ok(cases.len())
        }
        TestData::Stream(operations) => {
            let total = operations.len();
            let reference =
                serde_json::to_value(up::trace(operations.clone())?).map_err(|e| e.to_string())?;
            let mut actual = program.model_stream(operations)?;
            let rows = actual
                .get_mut("observations")
                .and_then(Value::as_array_mut)
                .ok_or("stream model returned no observations")?;
            for row in rows {
                if row["state"].is_null() {
                    continue;
                }
                let bytes: Vec<u8> =
                    serde_json::from_value(row["state"].take()).map_err(|e| e.to_string())?;
                let bytes = bytes
                    .try_into()
                    .map_err(|_| "unexpected physical workspace size")?;
                let state = up::State::from_workspace(&bytes)?;
                row["state"] = serde_json::to_value(state.view()).map_err(|e| e.to_string())?;
            }
            require(
                actual == reference,
                format!("{}: stream model differs from reference", test.name),
            )?;
            Ok(total)
        }
        TestData::Custom(cases) => {
            let entry_name = test
                .entry
                .as_deref()
                .ok_or_else(|| format!("custom test {} names no entry", test.name))?;
            let role = crate::common::Role::Custom(crate::common::intern(entry_name));
            let capacity = 64;
            let total = cases.len();
            for case in &cases {
                let mut source = case.input.clone();
                source.resize(capacity, 0);
                let input = Input::Custom {
                    entry: role,
                    len: case.len,
                    source,
                    previous: Vec::new(),
                    prior_output: vec![0; capacity],
                };
                let run = program
                    .model_input(&input, FUEL)?
                    .map_err(|failure| format!("{}: {}", test.name, failure.message))?;
                if let Some(expected) = case.result {
                    let actual = run.get("result").and_then(Value::as_u64).ok_or_else(|| {
                        format!("{}: model produced no register result", test.name)
                    })?;
                    require(
                        actual == u64::from(expected),
                        format!(
                            "{}: result {actual} differs from expected {expected}",
                            test.name
                        ),
                    )?;
                }
                if let Some(expected) = &case.output {
                    let actual: Vec<u8> =
                        serde_json::from_value(run.get("output").cloned().unwrap_or(Value::Null))
                            .map_err(|e| e.to_string())?;
                    require(
                        &actual == expected,
                        format!("{}: output memory differs from expectation", test.name),
                    )?;
                }
            }
            Ok(total)
        }
    }
}
