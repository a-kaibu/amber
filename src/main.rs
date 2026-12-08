use amber_machine_poc::{
    attestation::{
        self, Attestation, AttestationRole, SecretKeyFile, TrustStore, VerificationKeyFile,
    },
    bits::Bv,
    common::*,
    elf_component::{self, Format},
    elf_object,
    evidence::{self, Decision, Input, Step},
    machine::{self, CodeRange, Diagnostic, DirectCall, Obligation, Program, Status},
    metrics::{BuildTiming, Sample, Span},
    native, stream_proof, up, wasi, wasm, workspace, workspace_test,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::{Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::mpsc,
    thread,
    time::{Duration, Instant},
};

const LAYOUT_SCHEMA: &str = "amber-machine-layout-v1";
const PROOF_SCHEMA: &str = "amber-machine-proof-v19";
const REPLAY_SCHEMA: &str = "amber-machine-replay-v6";

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Layout {
    schema: String,
    target: Target,
    entries: BTreeMap<Role, (usize, usize)>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    format: Option<Format>,
    #[serde(default, skip_serializing_if = "Stage::is_p0")]
    stage: Stage,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    workspace: Option<String>,
}

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Profile {
    machine: String,
    abi: String,
    loader: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    cpu_features: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Expect {
    schema: String,
    package: String,
    #[serde(default)]
    add: Option<String>,
    #[serde(default)]
    copy: Option<String>,
    #[serde(default)]
    copy_max: Option<usize>,
    #[serde(default)]
    stage: Stage,
    #[serde(default)]
    up_span: Option<String>,
    #[serde(default)]
    up_commit: Option<String>,
    #[serde(default)]
    sub_span: Option<String>,
    #[serde(default)]
    sub4_span: Option<String>,
    #[serde(default)]
    avg_span: Option<String>,
    #[serde(default)]
    paeth_span: Option<String>,
    #[serde(default)]
    avg4_span: Option<String>,
    #[serde(default)]
    paeth4_span: Option<String>,
    #[serde(default)]
    png2_span: Option<String>,
    #[serde(default)]
    crc32_span: Option<String>,
    #[serde(default)]
    crc32_chunk_span: Option<String>,
    #[serde(default)]
    crc32_chunk4_type_bytes: Option<usize>,
    #[serde(default)]
    zlib_stored_span: Option<String>,
    #[serde(default)]
    zlib2_span: Option<String>,
    #[serde(default)]
    zlib_stored_min_len: Option<usize>,
    #[serde(default)]
    zlib_stored_max_len: Option<usize>,
    #[serde(default)]
    zlib2_min_len: Option<usize>,
    #[serde(default)]
    zlib2_max_len: Option<usize>,
    #[serde(default)]
    png_idat_span: Option<String>,
    #[serde(default)]
    png_idat_min_len: Option<usize>,
    #[serde(default)]
    png_idat_max_len: Option<usize>,
    #[serde(default)]
    png_zlib_span: Option<String>,
    #[serde(default)]
    png_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_zlib_max_len: Option<usize>,
    #[serde(default)]
    png_zlib2_span: Option<String>,
    #[serde(default)]
    png_zlib2_min_len: Option<usize>,
    #[serde(default)]
    png_zlib2_max_len: Option<usize>,
    #[serde(default)]
    png_zlib_split_span: Option<String>,
    #[serde(default)]
    png_zlib_split_min_len: Option<usize>,
    #[serde(default)]
    png_zlib_split_max_len: Option<usize>,
    #[serde(default)]
    png_zlib3_span: Option<String>,
    #[serde(default)]
    png_zlib3_min_len: Option<usize>,
    #[serde(default)]
    png_zlib3_max_len: Option<usize>,
    #[serde(default)]
    png_zlib4_span: Option<String>,
    #[serde(default)]
    png_zlib4_min_len: Option<usize>,
    #[serde(default)]
    png_zlib4_max_len: Option<usize>,
    #[serde(default)]
    png_image_zlib_span: Option<String>,
    #[serde(default)]
    png_image_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_zlib_max_len: Option<usize>,
    #[serde(default)]
    png_image_filter1_zlib_span: Option<String>,
    #[serde(default)]
    png_image_filter1_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_filter1_zlib_max_len: Option<usize>,
    #[serde(default)]
    png_image_filter3_zlib_span: Option<String>,
    #[serde(default)]
    png_image_filter3_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_filter3_zlib_max_len: Option<usize>,
    #[serde(default)]
    png_image_filter2_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_filter2_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_filter2_rows2_zlib_max_len: Option<usize>,
    #[serde(default)]
    png_image_sub_up_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_sub_up_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_sub_up_rows2_zlib_max_len: Option<usize>,
    #[serde(default)]
    png_image_sub_avg_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_sub_avg_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_sub_avg_rows2_zlib_max_len: Option<usize>,
    #[serde(default)]
    png_image_up_paeth_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_up_paeth_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_up_paeth_rows2_zlib_max_len: Option<usize>,
    #[serde(default)]
    png_image_sub_paeth_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_sub_paeth_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_sub_paeth_rows2_zlib_max_len: Option<usize>,
    #[serde(default)]
    png_image_up_avg_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_up_avg_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_up_avg_rows2_zlib_max_len: Option<usize>,
    #[serde(default)]
    png_image_avg_paeth_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_avg_paeth_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_avg_paeth_rows2_zlib_max_len: Option<usize>,
    #[serde(default)]
    png_image_sub_sub_rows2_zlib_span: Option<String>,
    png_image_avg_avg_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_sub_sub_rows2_zlib_min_len: Option<usize>,
    png_image_avg_avg_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_sub_sub_rows2_zlib_max_len: Option<usize>,
    png_image_avg_avg_rows2_zlib_max_len: Option<usize>,
    #[serde(default)]
    png_image_paeth_paeth_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_paeth_paeth_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_paeth_paeth_rows2_zlib_max_len: Option<usize>,
    #[serde(default)]
    png_image_up_sub_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_up_sub_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_up_sub_rows2_zlib_max_len: Option<usize>,
    png_image_avg_sub_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_avg_sub_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_avg_sub_rows2_zlib_max_len: Option<usize>,
    png_image_avg_up_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_avg_up_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_avg_up_rows2_zlib_max_len: Option<usize>,
    png_image_paeth_sub_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_paeth_sub_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_paeth_sub_rows2_zlib_max_len: Option<usize>,
    png_image_paeth_up_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_paeth_up_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_paeth_up_rows2_zlib_max_len: Option<usize>,
    png_image_paeth_avg_rows2_zlib_span: Option<String>,
    #[serde(default)]
    png_image_paeth_avg_rows2_zlib_min_len: Option<usize>,
    #[serde(default)]
    png_image_paeth_avg_rows2_zlib_max_len: Option<usize>,
    #[serde(default)]
    sub4_len_multiple: Option<usize>,
    #[serde(default)]
    avg4_len_multiple: Option<usize>,
    #[serde(default)]
    paeth4_len_multiple: Option<usize>,
    #[serde(default)]
    png2_len: Option<usize>,
    #[serde(default)]
    stream: Option<StreamPolicy>,
    #[serde(default)]
    wasi_stdout: Option<String>,
    #[serde(default)]
    startup_status: Option<u64>,
    #[serde(default)]
    test_corpus: Option<String>,
    targets: BTreeMap<Target, Profile>,
    #[serde(default)]
    component_loaders: BTreeMap<Format, String>,
    #[serde(default)]
    release: Option<ReleasePolicy>,
    #[serde(default)]
    workspace: Option<String>,
    #[serde(default)]
    workspace_tests: Option<String>,
    #[serde(default)]
    require_attestation: bool,
    #[serde(default)]
    custom_entries: BTreeMap<String, CustomEntryPolicy>,
    /// The approved C export set for component libraries: role to symbol.
    /// Verification of a component layout reproduces the artifact bytes
    /// against exactly these exports, so the symbols a C client links
    /// against are release policy, not artifact claims.
    #[serde(default)]
    c_exports: BTreeMap<Role, String>,
}

/// Contract-set policy for one user-defined entry.  The specification text
/// travels in the approved contract set so verification reconstructs the
/// exact obligations from trusted policy rather than from the artifact or
/// any untrusted input; the digest pins the specification bytes, and the
/// instruction forms bound what the artifact may contain.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct CustomEntryPolicy {
    contract: String,
    spec: String,
    #[serde(default)]
    native_forms: Vec<String>,
    #[serde(default)]
    wasm_forms: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct StreamPolicy {
    requirements: String,
    init: String,
    step: String,
    reset: String,
    representation: String,
    operations: String,
    #[serde(default)]
    ffi_trace: Option<String>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ReleasePolicy {
    engines: BTreeMap<Target, String>,
    ffi_runners: BTreeMap<Format, BTreeSet<String>>,
}

fn engine_runner(stage: Stage, target: Target) -> &'static str {
    match (stage, target) {
        (Stage::WasiStdout, Target::Wasm) => "node-wasi-stdout-errno-guard",
        (_, Target::Native) => "linux-x86-64",
        (_, Target::Wasm) => "node-webassembly",
    }
}

fn supported_ffi_runners(format: Format) -> &'static [&'static str] {
    match format {
        Format::Shared => &["guarded-native", "cpp", "go", "python"],
        Format::Static => &[],
        Format::LinkedStatic => &["static-link"],
    }
}

impl Expect {
    fn release_policy(&self) -> ReleasePolicy {
        self.release.clone().unwrap_or_else(|| ReleasePolicy {
            engines: self
                .targets
                .keys()
                .map(|&target| (target, engine_runner(self.stage, target).into()))
                .collect(),
            ffi_runners: self
                .component_loaders
                .keys()
                .map(|&format| {
                    (
                        format,
                        supported_ffi_runners(format)
                            .iter()
                            .map(|&id| id.into())
                            .collect(),
                    )
                })
                .collect(),
        })
    }
}

fn expect(bytes: &[u8]) -> Answer<Expect> {
    let lock: Expect = parse_json(bytes)?;
    let has_up = lock.stage.has_up();
    let release = lock.release_policy();
    let has_ffi_tests = release
        .ffi_runners
        .values()
        .any(|runners| !runners.is_empty());
    let stream_valid = match (&lock.stream, lock.stage) {
        (Some(stream), Stage::P1Stream | Stage::P2Stream) => {
            stream.requirements == UP_REQUIREMENTS
                && stream.init == UP_INIT
                && stream.step == UP_STEP
                && stream.reset == UP_RESET
                && stream.representation == "up-le88-v1"
                && stream.operations.len() == 64
                && stream.operations.bytes().all(|b| b.is_ascii_hexdigit())
                && if has_ffi_tests {
                    stream.ffi_trace.as_ref().is_some_and(|digest| {
                        digest.len() == 64 && digest.bytes().all(|b| b.is_ascii_hexdigit())
                    })
                } else {
                    stream.ffi_trace.is_none()
                }
        }
        (
            None,
            Stage::P0
            | Stage::P1
            | Stage::P2Parts
            | Stage::P3Sub
            | Stage::ZlibStored
            | Stage::PngIdat
            | Stage::PngZlib
            | Stage::WasiStdout,
        ) => true,
        (None, Stage::Custom(_)) => true,
        _ => false,
    };
    let is_wasi = lock.stage == Stage::WasiStdout;
    let is_custom = matches!(lock.stage, Stage::Custom(_));
    let contract_fields_valid = if is_custom {
        // Custom packages carry no built-in entry policy at all: every entry
        // arrives through custom_entries, and the built-in fields must stay
        // absent so a custom contract set cannot silently widen into the
        // built-in vocabulary.
        lock.add.is_none()
            && lock.copy.is_none()
            && lock.copy_max.is_none()
            && lock.up_span.is_none()
            && lock.up_commit.is_none()
            && lock.sub_span.is_none()
            && lock.startup_status.is_none()
            && lock.wasi_stdout.is_none()
            && lock.zlib_stored_span.is_none()
            && lock.png_idat_span.is_none()
            && lock.png_zlib_span.is_none()
            && !lock.custom_entries.is_empty()
    } else if is_wasi {
        lock.add.is_none()
            && lock.copy.is_none()
            && lock.copy_max.is_none()
            && lock.startup_status.is_none()
            && lock.wasi_stdout.as_deref() == Some(WASI_STDOUT)
    } else {
        lock.add.as_deref() == Some(ADD)
            && lock.copy.as_deref() == Some(lock.stage.copy_contract())
            && lock.copy_max == Some(lock.stage.capacity())
            && lock.startup_status == Some(1)
            && lock.wasi_stdout.is_none()
    };
    let declared_targets_valid = if matches!(lock.stage, Stage::Custom(_)) {
        // Custom package targets are registered from this very contract set,
        // so the built-in profile comparison cannot apply: the policy itself
        // defines the target set, bounded below by non-emptiness and above by
        // the two supported target kinds.
        !lock.targets.is_empty() && lock.targets.len() <= 2
    } else if lock.workspace.is_some() {
        !lock.targets.is_empty()
            && lock
                .targets
                .keys()
                .all(|target| lock.stage.targets().contains(target))
    } else {
        lock.targets.len() == lock.stage.targets().len()
            && lock
                .targets
                .keys()
                .all(|target| lock.stage.targets().contains(target))
    };
    require(
        lock.schema == "amber-machine-contract-set-v1"
            && lock.package == lock.stage.package()
            && contract_fields_valid
            && lock.up_span.as_deref() == has_up.then_some(SPAN)
            && lock.up_commit.as_deref() == has_up.then_some(COMMIT)
            && lock.sub_span.as_deref() == (lock.stage == Stage::P3Sub).then_some(SUB_SPAN)
            && lock.sub4_span.as_deref() == (lock.stage == Stage::P3Sub).then_some(SUB4_SPAN)
            && lock.avg_span.as_deref() == (lock.stage == Stage::P3Sub).then_some(AVG_SPAN)
            && lock.paeth_span.as_deref() == (lock.stage == Stage::P3Sub).then_some(PAETH_SPAN)
            && lock.avg4_span.as_deref() == (lock.stage == Stage::P3Sub).then_some(AVG4_SPAN)
            && lock.paeth4_span.as_deref() == (lock.stage == Stage::P3Sub).then_some(PAETH4_SPAN)
            && lock.png2_span.as_deref() == (lock.stage == Stage::P3Sub).then_some(PNG2_SPAN)
            && lock.crc32_span.as_deref() == (lock.stage == Stage::P3Sub).then_some(CRC32_SPAN)
            && lock.crc32_chunk_span.as_deref()
                == (lock.stage == Stage::P3Sub).then_some(CRC32_CHUNK_SPAN)
            && lock.crc32_chunk4_type_bytes
                == (lock.stage == Stage::P3Sub).then_some(CRC32_CHUNK_TYPE_BYTES)
            && lock.sub4_len_multiple == (lock.stage == Stage::P3Sub).then_some(SUB4_BPP)
            && lock.avg4_len_multiple == (lock.stage == Stage::P3Sub).then_some(SUB4_BPP)
            && lock.paeth4_len_multiple == (lock.stage == Stage::P3Sub).then_some(SUB4_BPP)
            && lock.png2_len == (lock.stage == Stage::P3Sub).then_some(PNG2_ROW_WIDTH)
            && lock.zlib_stored_span.as_deref()
                == (lock.stage == Stage::ZlibStored).then_some(ZLIB_STORED_SPAN)
            && lock.zlib_stored_min_len
                == (lock.stage == Stage::ZlibStored).then_some(ZLIB_STORED_MIN_LEN)
            && lock.zlib_stored_max_len
                == (lock.stage == Stage::ZlibStored).then_some(ZLIB_STORED_MAX_LEN)
            && lock.zlib2_span.as_deref()
                == (lock.stage == Stage::ZlibStored).then_some(ZLIB2_SPAN)
            && lock.zlib2_min_len == (lock.stage == Stage::ZlibStored).then_some(ZLIB2_MIN_LEN)
            && lock.zlib2_max_len == (lock.stage == Stage::ZlibStored).then_some(ZLIB2_MAX_LEN)
            && lock.png_idat_span.as_deref()
                == (lock.stage == Stage::PngIdat).then_some(PNG_IDAT_SPAN)
            && lock.png_idat_min_len == (lock.stage == Stage::PngIdat).then_some(PNG_IDAT_MIN_LEN)
            && lock.png_idat_max_len == (lock.stage == Stage::PngIdat).then_some(PNG_IDAT_MAX_LEN)
            && lock.png_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB_SPAN)
            && lock.png_zlib_min_len == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB_MIN_LEN)
            && lock.png_zlib_max_len == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB_MAX_LEN)
            && lock.png_zlib2_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB2_SPAN)
            && lock.png_zlib2_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB2_MIN_LEN)
            && lock.png_zlib2_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB2_MAX_LEN)
            && lock.png_zlib_split_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB_SPLIT_SPAN)
            && lock.png_zlib_split_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB_SPLIT_MIN_LEN)
            && lock.png_zlib_split_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB_SPLIT_MAX_LEN)
            && lock.png_zlib3_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB3_SPAN)
            && lock.png_zlib3_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB3_MIN_LEN)
            && lock.png_zlib3_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB3_MAX_LEN)
            && lock.png_zlib4_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB4_SPAN)
            && lock.png_zlib4_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB4_MIN_LEN)
            && lock.png_zlib4_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_ZLIB4_MAX_LEN)
            && lock.png_image_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_ZLIB_SPAN)
            && lock.png_image_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_ZLIB_MIN_LEN)
            && lock.png_image_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_ZLIB_MAX_LEN)
            && lock.png_image_filter1_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_FILTER1_ZLIB_SPAN)
            && lock.png_image_filter1_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_FILTER1_ZLIB_MIN_LEN)
            && lock.png_image_filter1_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_FILTER1_ZLIB_MAX_LEN)
            && lock.png_image_filter3_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_FILTER3_ZLIB_SPAN)
            && lock.png_image_filter3_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_FILTER3_ZLIB_MIN_LEN)
            && lock.png_image_filter3_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_FILTER3_ZLIB_MAX_LEN)
            && lock.png_image_filter2_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_FILTER2_ROWS2_ZLIB_SPAN)
            && lock.png_image_filter2_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_FILTER2_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_filter2_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_FILTER2_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_sub_up_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_SUB_UP_ROWS2_ZLIB_SPAN)
            && lock.png_image_sub_up_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_SUB_UP_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_sub_up_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_SUB_UP_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_sub_avg_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_SPAN)
            && lock.png_image_sub_avg_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_sub_avg_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_up_paeth_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_SPAN)
            && lock.png_image_up_paeth_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_up_paeth_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_sub_paeth_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_SPAN)
            && lock.png_image_sub_paeth_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_sub_paeth_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_up_avg_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_UP_AVG_ROWS2_ZLIB_SPAN)
            && lock.png_image_up_avg_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_UP_AVG_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_up_avg_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_UP_AVG_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_avg_paeth_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_SPAN)
            && lock.png_image_avg_paeth_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_avg_paeth_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_sub_sub_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_SPAN)
            && lock.png_image_sub_sub_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_sub_sub_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_avg_avg_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_SPAN)
            && lock.png_image_avg_avg_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_avg_avg_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_paeth_paeth_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_SPAN)
            && lock.png_image_paeth_paeth_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib)
                    .then_some(PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_paeth_paeth_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib)
                    .then_some(PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_up_sub_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_UP_SUB_ROWS2_ZLIB_SPAN)
            && lock.png_image_up_sub_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_UP_SUB_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_up_sub_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_UP_SUB_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_avg_sub_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_SPAN)
            && lock.png_image_avg_sub_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_avg_sub_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_avg_up_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_AVG_UP_ROWS2_ZLIB_SPAN)
            && lock.png_image_avg_up_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_AVG_UP_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_avg_up_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_AVG_UP_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_paeth_sub_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_SPAN)
            && lock.png_image_paeth_sub_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_paeth_sub_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_paeth_up_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_SPAN)
            && lock.png_image_paeth_up_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_paeth_up_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_MAX_LEN)
            && lock.png_image_paeth_avg_rows2_zlib_span.as_deref()
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_SPAN)
            && lock.png_image_paeth_avg_rows2_zlib_min_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_MIN_LEN)
            && lock.png_image_paeth_avg_rows2_zlib_max_len
                == (lock.stage == Stage::PngZlib).then_some(PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_MAX_LEN)
            && stream_valid
            && match (&lock.workspace, &lock.workspace_tests) {
                (Some(workspace), Some(plan)) => [workspace, plan].into_iter().all(|digest| {
                    digest.len() == 64 && digest.bytes().all(|b| b.is_ascii_hexdigit())
                }),
                (None, None) => true,
                _ => false,
            }
            && lock
                .test_corpus
                .as_ref()
                .is_none_or(|corpus| {
                    corpus.len() == 64 && corpus.bytes().all(|b| b.is_ascii_hexdigit())
                })
            && (!is_wasi || lock.workspace.is_none())
            && declared_targets_valid,
        "expected contract IDs, bounds, package or target set differ from the supported policy",
    )?;
    require(
        lock.c_exports.keys().all(|role| {
            if matches!(lock.stage, Stage::Custom(_)) {
                matches!(role, Role::Custom(name) if lock.custom_entries.contains_key(*name))
            } else {
                elf_component::EXPORTS.iter().any(|(approved, _)| approved == role)
            }
        }),
        "C export policy names entries outside the approved contract set",
    )?;
    require(
        lock.c_exports
            .values()
            .collect::<std::collections::BTreeSet<_>>()
            .len()
            == lock.c_exports.len(),
        "C export policy assigns one symbol to two entries",
    )?;
    require(
        (lock.component_loaders.is_empty()
            || ((lock.stage == Stage::P2Stream || matches!(lock.stage, Stage::Custom(_)))
                && lock.targets.contains_key(&Target::Native)))
            && lock
                .component_loaders
                .iter()
                .all(|(format, loader)| loader == format.loader()),
        "component loader policy mismatch",
    )?;
    require(
        release.engines.keys().eq(lock.targets.keys())
            && release
                .engines
                .iter()
                .all(|(&target, runner)| runner == engine_runner(lock.stage, target))
            && release.ffi_runners.keys().eq(lock.component_loaders.keys())
            && release.ffi_runners.iter().all(|(&format, runners)| {
                runners
                    .iter()
                    .all(|runner| supported_ffi_runners(format).contains(&runner.as_str()))
            }),
        "release runner policy does not match the declared targets or component formats",
    )?;
    let profiles = machine_profiles(lock.stage);
    for (target, model, abi, loader) in profiles {
        let Some(profile) = lock.targets.get(&target) else {
            continue;
        };
        let features: &[&str] = if lock.stage.has_sse2() && target == Target::Native {
            &["sse2"]
        } else {
            &[]
        };
        require(
            profile.machine == model
                && profile.abi == abi
                && profile.loader == loader
                && profile.cpu_features == features,
            format!("unsupported or changed model, ABI, loader or CPU features for {target:?}"),
        )?;
    }
    if let Stage::Custom(name) = lock.stage {
        // Verification reconstructs custom entry structure exclusively from
        // the approved contract set: specification texts are parsed here and
        // registered so decoding, obligation derivation and expected-output
        // construction all read trusted policy.  Conflicting structure for an
        // already-registered name is rejected by the registry itself.
        let mut entries = Vec::new();
        for (entry_name, policy) in &lock.custom_entries {
            require(
                Role::parse(entry_name).is_err(),
                format!("custom entry {entry_name} collides with a built-in entry name"),
            )?;
            custom_identifier(entry_name)?;
            let spec = amber_machine_poc::spec::parse_spec(&policy.spec)
                .map_err(|error| format!("custom entry {entry_name}: {error}"))?;
            require(
                spec.min_len <= spec.max_len,
                format!("custom entry {entry_name} has an empty length range"),
            )?;
            entries.push(amber_machine_poc::registry::CustomEntry {
                name: intern(entry_name),
                contract: intern(&policy.contract),
                spec,
                spec_text: policy.spec.clone(),
                native_forms: policy.native_forms.clone(),
                wasm_forms: policy.wasm_forms.clone(),
            });
        }
        amber_machine_poc::registry::register_package(amber_machine_poc::registry::CustomPackage {
            name,
            entries,
            targets: lock.targets.keys().copied().collect(),
        })?;
        // Every entry resolution in this verification flow is scoped to the
        // approved package: same-named entries in unrelated packages can
        // never be picked up while decoding, executing or deriving
        // obligations for this artifact.
        amber_machine_poc::registry::set_context(Some(name));
    }
    Ok(lock)
}

#[derive(Debug, Clone, Copy, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Scope {
    WholeProgram,
    Component,
}

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Guarantees {
    scope: Scope,
    entries: BTreeMap<Role, CodeRange>,
    calls: Vec<DirectCall>,
    contracts: BTreeMap<Role, String>,
    representation: Option<String>,
    max_buffer: usize,
    external: Vec<String>,
    premises: Vec<String>,
}

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Binding {
    artifact: String,
    layout: String,
    expected_contract_set: String,
    model_release: String,
    #[serde(default, skip_serializing_if = "Stage::is_p0")]
    stage: Stage,
    target: Target,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    format: Option<Format>,
    profile: Profile,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    workspace: Option<String>,
    guarantees: Guarantees,
}

struct Candidate {
    layout: Layout,
    binding: Binding,
    program: Program,
    require_attestation: bool,
}

fn candidate(artifact: &Path, layout_path: &Path, expected: &Path) -> Answer<Candidate> {
    let expected_bytes = read(expected)?;
    let lock = expect(&expected_bytes)?;
    let contents = read(artifact)?;
    let layout_bytes = read(layout_path)?;
    let layout: Layout = parse_json(&layout_bytes)?;
    require(
        layout.schema == LAYOUT_SCHEMA && layout.stage == lock.stage,
        "layout schema or stage differs from expected contract set",
    )?;
    require(
        layout.workspace == lock.workspace,
        "workspace lock differs from approved contract set",
    )?;
    let mut profile = lock
        .targets
        .get(&layout.target)
        .ok_or("target missing from expected lock")?
        .clone();
    let program = match (layout.target, layout.format) {
        (Target::Native, Some(format)) => {
            profile.loader = lock
                .component_loaders
                .get(&format)
                .ok_or("component format missing in trusted policy")?
                .clone();
            let exports: Vec<(Role, &str)> = if lock.stage == Stage::P2Stream {
                elf_component::EXPORTS.to_vec()
            } else {
                require(
                    !lock.c_exports.is_empty(),
                    "component layout has no approved C exports in the contract set",
                )?;
                lock.c_exports
                    .iter()
                    .map(|(role, symbol)| (*role, symbol.as_str()))
                    .collect()
            };
            Program::Native(elf_component::inspect(
                &contents,
                &layout.entries,
                lock.stage,
                format,
                &exports,
            )?)
        }
        (Target::Native, None) => {
            Program::Native(native::inspect(&contents, &layout.entries, lock.stage)?)
        }
        (Target::Wasm, Some(_)) => {
            return Err("ELF component layout cannot be used for Wasm".into());
        }
        (Target::Wasm, None) => {
            require(
                layout.entries.is_empty(),
                "Wasm entry selection comes from its actual exports",
            )?;
            Program::Wasm(wasm::inspect(&contents, lock.stage)?)
        }
    };
    let model_release = digest(
        &[
            include_bytes!("common.rs").as_slice(),
            include_bytes!("bits.rs").as_slice(),
            include_bytes!("spec.rs").as_slice(),
            include_bytes!("registry.rs").as_slice(),
            include_bytes!("workspace.rs").as_slice(),
            include_bytes!("source.rs").as_slice(),
            include_bytes!("workspace_test.rs").as_slice(),
            include_bytes!("machine.rs").as_slice(),
            include_bytes!("native.rs").as_slice(),
            include_bytes!("elf_component.rs").as_slice(),
            include_bytes!("elf_object.rs").as_slice(),
            include_bytes!("native_stream.rs").as_slice(),
            include_bytes!("stream_proof.rs").as_slice(),
            include_bytes!("up.rs").as_slice(),
            include_bytes!("wasi.rs").as_slice(),
            include_bytes!("wasm.rs").as_slice(),
            include_bytes!("evidence.rs").as_slice(),
            include_bytes!("main.rs").as_slice(),
        ]
        .concat(),
    );
    let (entries, calls) = machine::region_map(&program);
    let wasi_command = lock.stage == Stage::WasiStdout
        && layout.target == Target::Wasm
        && entries.contains_key(&Role::WasiStart);
    let whole =
        (lock.stage == Stage::P0 && layout.target == Target::Native && layout.format.is_none())
            || wasi_command;
    let mut premises = if wasi_command {
        wasi::PREMISES.map(str::to_owned).to_vec()
    } else if lock.stage.has_stream() {
        vec![
            "valid-exclusive-disjoint-workspace-and-buffers".into(),
            "initialized-input".into(),
            "initialized-opaque-workspace-after-init".into(),
        ]
    } else {
        vec!["valid-disjoint-buffers".into(), "initialized-input".into()]
    };
    if layout.target == Target::Native {
        if entries.contains_key(&Role::Start) {
            premises.push("linux-entry-stack-and-exit-syscall".into());
        }
        if lock.stage.has_stream() {
            premises.push("sysv-amd64-aligned-entry-and-136-writable-stack-bytes".into());
        } else if entries.contains_key(&Role::UpCommit) {
            premises.push("sysv-amd64-aligned-entry-and-72-writable-stack-bytes".into());
        } else if entries.contains_key(&Role::Png2Span) {
            premises.push("sysv-amd64-aligned-entry-and-32-writable-stack-bytes".into());
        }
    } else if !wasi_command {
        premises.push("linear-memory-offsets-and-disjoint-regions".into());
    }
    if lock.stage == Stage::P3Sub {
        premises.push("bpp4-length-multiple-of-4".into());
        premises.push("png2-length-exactly-16".into());
        premises.push("crc32-chunk4-fixed-type-prefix-total-length-4-to-64".into());
    }
    if layout.format == Some(Format::LinkedStatic) {
        premises.push("host-honors-calling-contract-and-component-mappings".into());
    }
    let guarantees = Guarantees {
        scope: if whole {
            Scope::WholeProgram
        } else {
            Scope::Component
        },
        contracts: entries
            .keys()
            .filter_map(|&role| role.contract(lock.stage).map(|id| (role, id.to_string())))
            .collect(),
        external: if entries.contains_key(&Role::Start) {
            vec!["linux.exit".into()]
        } else if entries.contains_key(&Role::WasiStart) {
            vec![wasi::HOST_EFFECT.into()]
        } else {
            vec![]
        },
        representation: lock
            .stream
            .as_ref()
            .map(|stream| stream.representation.clone()),
        max_buffer: lock.copy_max.unwrap_or(0),
        premises,
        entries,
        calls,
    };
    let binding = Binding {
        artifact: digest(&contents),
        layout: digest(&layout_bytes),
        expected_contract_set: digest(&expected_bytes),
        model_release,
        stage: layout.stage,
        target: layout.target,
        format: layout.format,
        profile,
        workspace: layout.workspace.clone(),
        guarantees,
    };
    Ok(Candidate {
        layout,
        program,
        binding,
        require_attestation: lock.require_attestation,
    })
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    schema: String,
    evidence_format: String,
    binding: Binding,
    generator: String,
    bitvectors: Vec<Bv>,
    stream_terms: Vec<stream_proof::Term>,
    stream_witnesses: Vec<stream_proof::StreamWitnessBody>,
    obligations: Vec<Step>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    attestation: Option<Attestation>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Replay {
    schema: String,
    binding: Binding,
    diagnostic: Diagnostic,
    input: Input,
    fuel: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[allow(dead_code)]
    attestation: Option<Attestation>,
}

#[derive(Debug, Serialize)]
struct Report {
    proof: Status,
    test: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    detail: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    diagnostic: Option<Diagnostic>,
}

impl Report {
    fn success(proof: Status, test: &'static str, detail: Value) -> Self {
        Self {
            proof,
            test,
            detail: Some(detail),
            diagnostic: None,
        }
    }
    fn failure(diagnostic: Diagnostic) -> Self {
        Self {
            proof: diagnostic.status,
            test: "not_run",
            detail: None,
            diagnostic: Some(diagnostic),
        }
    }
}

fn build(input: &workspace::Loaded, target: Target) -> Answer<(Vec<u8>, Layout, BuildTiming)> {
    let package = &input.package;
    require(
        package.targets().any(|declared| declared == target),
        "build target was not declared by this workspace",
    )?;
    let (bytes, entries, timing) = match target {
        Target::Native => native::link(package)?,
        Target::Wasm => {
            let (bytes, timing) = wasm::link(package)?;
            (bytes, BTreeMap::new(), timing)
        }
    };
    Ok((
        bytes,
        Layout {
            schema: LAYOUT_SCHEMA.into(),
            target,
            entries,
            format: None,
            stage: package.stage,
            workspace: input.seal.clone(),
        },
        timing,
    ))
}

fn external_proof(
    generator: &Path,
    problems: &[Obligation],
    stream_witnesses: &stream_proof::StreamWitnessHints,
    limit: Duration,
) -> Result<(evidence::ProverResponse, usize, usize), Diagnostic> {
    if limit.is_zero() {
        return Err(Diagnostic::error(
            Status::Unknown,
            "generator-timeout",
            "proof generator has no time budget",
        ));
    }
    let failure = |error| Diagnostic::error(Status::Error, "external-generator", error);
    let request = evidence::ProverRequest::encode_with_stream_hints(problems, stream_witnesses)
        .map_err(|e| failure(e.to_string()))?;
    let input = serde_json::to_vec(&request).map_err(|e| failure(e.to_string()))?;
    if input.len() > MAX_WIRE {
        return Err(failure("proof request exceeds bound".into()));
    }
    let mut child = Command::new(generator)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| failure(format!("cannot start generator: {e}")))?;
    let start = Instant::now();
    let request_bytes = input.len();
    let mut writer = child.stdin.take().expect("piped stdin");
    let reader = child.stdout.take().expect("piped stdout");
    let stderr_capture = std::sync::Arc::new(std::sync::Mutex::new(String::new()));
    let stderr_target = stderr_capture.clone();
    if let Some(stderr_reader) = child.stderr.take() {
        thread::spawn(move || {
            let mut buffer = Vec::new();
            if stderr_reader
                .take(4096)
                .read_to_end(&mut buffer)
                .is_ok()
            {
                *stderr_target.lock().expect("stderr capture") =
                    String::from_utf8_lossy(&buffer).trim().to_string();
            }
        });
    }
    let generator_error = |context: &str| {
        let detail = stderr_capture.lock().expect("stderr capture").clone();
        if detail.is_empty() {
            failure(context.to_string())
        } else {
            failure(format!("{context}: {detail}"))
        }
    };
    let (send, receive) = mpsc::sync_channel(1);
    thread::spawn(move || {
        let _ = writer.write_all(&input);
    });
    thread::spawn(move || {
        let mut output = Vec::new();
        let result = reader
            .take(MAX_WIRE as u64 + 1)
            .read_to_end(&mut output)
            .map(|_| output);
        let _ = send.send(result);
    });
    loop {
        match child.try_wait() {
            Ok(Some(status)) if status.success() => break,
            Ok(Some(status)) => {
                return Err(generator_error(&format!("generator exited with {status}")))
            }
            Ok(None) if start.elapsed() < limit => thread::sleep(Duration::from_millis(5)),
            Ok(None) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(Diagnostic::error(
                    Status::Unknown,
                    "generator-timeout",
                    "proof generator timed out",
                ));
            }
            Err(error) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(failure(error.to_string()));
            }
        }
    }
    let bytes = receive
        .recv_timeout(limit.saturating_sub(start.elapsed()))
        .map_err(|_| {
            Diagnostic::error(
                Status::Unknown,
                "generator-timeout",
                "proof output did not close in time",
            )
        })?
        .map_err(|e| failure(e.to_string()))?;
    if bytes.len() > MAX_WIRE {
        return Err(failure("proof output exceeds bound".into()));
    }
    let response_bytes = bytes.len();
    parse_json(&bytes)
        .map(|response| (response, request_bytes, response_bytes))
        .map_err(failure)
}

fn suffix(path: &Path, extension: &str) -> PathBuf {
    let mut text = path.as_os_str().to_os_string();
    text.push(extension);
    PathBuf::from(text)
}

fn check_attestation(
    bytes: &[u8],
    trust: Option<&TrustStore>,
    required: bool,
    what: &str,
    role: AttestationRole,
) -> Answer<()> {
    if let Some(trust) = trust {
        attestation::verify_document(bytes, trust, role)
            .map_err(|error| format!("{what} attestation: {error}"))?;
    } else {
        require(
            attestation::embedded_attestation(bytes)?.is_none(),
            format!("{what} has an attestation but no trust store was supplied"),
        )?;
        require(!required, format!("{what} requires a trusted attestation"))?;
    }
    Ok(())
}

fn sign_file(path: &Path, secret: Option<&SecretKeyFile>) -> Answer<()> {
    if let Some(secret) = secret {
        let signed = attestation::sign_document(&read(path)?, secret)?;
        fs::write(path, signed).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(())
}

fn load_secret(path: &Path) -> Answer<SecretKeyFile> {
    parse_json(&read(path)?)
}

fn load_trust(path: &Path) -> Answer<TrustStore> {
    let trust: TrustStore = parse_json(&read(path)?)?;
    attestation::validate_trust(&trust)?;
    Ok(trust)
}

fn record(
    c: &Candidate,
    output: &Path,
    diagnostic: Diagnostic,
    input: Input,
    fuel: usize,
    signer: Option<&SecretKeyFile>,
) -> Answer<Report> {
    let report = Replay {
        schema: REPLAY_SCHEMA.into(),
        binding: c.binding.clone(),
        diagnostic: diagnostic.clone(),
        input,
        fuel,
        attestation: None,
    };
    let path = suffix(output, ".replay.json");
    write_json(&path, &report)?;
    sign_file(&path, signer)?;
    let mut result = Report::failure(diagnostic);
    result.detail = Some(json!({"replay":path}));
    Ok(result)
}

fn verify(
    c: &Candidate,
    generator: &Path,
    output: &Path,
    fuel: usize,
    timeout: Duration,
    decode: Sample,
    signer: Option<&SecretKeyFile>,
) -> Answer<Report> {
    let generating = Span::start();
    let derived = match c.program.derive(fuel) {
        Ok(p) => p,
        Err(d) => {
            if d.status == Status::Refuted {
                let input = match d.entry {
                    Some(Role::Add) => Some(Input::Add { a: 0, b: 0 }),
                    Some(Role::Copy) => d.length.map(|len| Input::Copy {
                        len,
                        source: vec![0; c.program.capacity()],
                        prior_output: vec![0; c.program.capacity()],
                    }),
                    Some(Role::SubSpan) => d.length.map(|len| Input::Sub {
                        len,
                        source: vec![0; CAP],
                        prior_output: vec![0; CAP],
                    }),
                    Some(Role::Sub4Span) => d.length.map(|len| Input::Sub4 {
                        len,
                        source: vec![0; CAP],
                        prior_output: vec![0; CAP],
                    }),
                    Some(Role::AvgSpan) => d.length.map(|len| Input::Avg {
                        len,
                        source: vec![0; CAP],
                        previous: vec![0; CAP],
                        prior_output: vec![0; CAP],
                    }),
                    Some(Role::PaethSpan) => d.length.map(|len| Input::Paeth {
                        len,
                        source: vec![0; CAP],
                        previous: vec![0; CAP],
                        prior_output: vec![0; CAP],
                    }),
                    Some(Role::Avg4Span) => d.length.map(|len| Input::Avg4 {
                        len,
                        source: vec![0; CAP],
                        previous: vec![0; CAP],
                        prior_output: vec![0; CAP],
                    }),
                    Some(Role::Paeth4Span) => d.length.map(|len| Input::Paeth4 {
                        len,
                        source: vec![0; CAP],
                        previous: vec![0; CAP],
                        prior_output: vec![0; CAP],
                    }),
                    Some(Role::Png2Span) => d.length.map(|len| Input::Png2 {
                        len,
                        source: vec![0; CAP],
                        prior_output: vec![0; CAP],
                    }),
                    Some(Role::Crc32Span) => d.length.map(|len| Input::Crc32 {
                        len,
                        source: vec![0; CAP],
                        prior_output: vec![0; CAP],
                    }),
                    Some(Role::Crc32ChunkSpan) => d.length.map(|len| Input::Crc32Chunk {
                        len,
                        source: vec![0; CAP],
                        prior_output: vec![0; CAP],
                    }),
                    Some(Role::ZlibStoredSpan) => d.length.map(|len| Input::ZlibStored {
                        len,
                        source: vec![0; CAP],
                        prior_output: vec![0; CAP],
                    }),
                    Some(Role::Zlib2Span) => d.length.map(|len| Input::Zlib2 {
                        len,
                        source: vec![0; CAP],
                        prior_output: vec![0; CAP],
                    }),
                    Some(Role::PngIdatSpan) => d.length.map(|len| Input::PngIdat {
                        len,
                        source: vec![0; CAP],
                        prior_output: vec![0; CAP],
                    }),
                    Some(role @ (Role::UpSpan | Role::UpCommit)) => d.length.map(|len| Input::Up {
                        len,
                        filtered: vec![0; CAP],
                        previous: vec![0; CAP],
                        prior_output: vec![0; CAP],
                        commit: role == Role::UpCommit,
                    }),
                    Some(Role::Start) => Some(Input::ProcessEntry),
                    Some(Role::WasiStart) => None,
                    _ => None,
                };
                let inputs: Vec<Input> = if d.entry == Some(Role::WasiStart) {
                    wasi::Errno::all()
                        .map(|errno| Input::WasiStdout { errno })
                        .collect()
                } else {
                    input.into_iter().collect()
                };
                for input in inputs {
                    if matches!(c.program.model_input(&input, fuel), Ok(Err(ref actual)) if *actual == d)
                    {
                        return record(c, output, d, input, fuel, signer);
                    }
                }
            }
            return Ok(Report::failure(d));
        }
    };
    let problems = &derived.obligations;
    let vc = generating.finish();
    let generator =
        fs::canonicalize(generator).map_err(|e| format!("invalid proof generator: {e}"))?;
    let generator_hash = digest(&fs::read(&generator).map_err(|e| e.to_string())?);
    let proving = Span::start();
    let (response, proof_request_bytes, proof_response_bytes) =
        match external_proof(&generator, problems, &derived.stream_witnesses, timeout) {
            Ok(exchange) => exchange,
            Err(diagnostic) => return Ok(Report::failure(diagnostic)),
        };
    let proof_exchange = proving.finish();
    match response.decision {
        Decision::Evidence {
            format,
            bitvectors,
            stream_terms,
            stream_witnesses,
            steps,
        } => {
            evidence::check_format(&format)?;
            let checking = Span::start();
            evidence::check_with_stream_tables(
                &c.program,
                problems,
                &bitvectors,
                &stream_terms,
                &stream_witnesses,
                &steps,
            )?;
            let proof_check = checking.finish();
            // Bitwise and shared nonlinear evidence can contain hundreds of
            // thousands of canonical atoms or DAG nodes. Keep proof files
            // compact so the fixed audit wire bound measures semantic content
            // rather than pretty-printing whitespace; attestation
            // canonicalization is whitespace independent.
            let evidence = Evidence {
                schema: PROOF_SCHEMA.into(),
                evidence_format: format,
                binding: c.binding.clone(),
                generator: generator_hash,
                bitvectors,
                stream_terms,
                stream_witnesses,
                obligations: steps,
                attestation: None,
            };
            let mut encoded = serde_json::to_vec(&evidence).map_err(|e| e.to_string())?;
            encoded.push(b'\n');
            fs::write(output, encoded).map_err(|e| format!("{}: {e}", output.display()))?;
            sign_file(output, signer)?;
            Ok(Report::success(
                Status::Verified,
                "not_run",
                json!({"obligations":problems.len(),"binding":c.binding,"vc_ms":vc.milliseconds,
                "proof_ms":proof_exchange.milliseconds, "proof_request_bytes":proof_request_bytes,
                "proof_response_bytes":proof_response_bytes, "cache_hit":false, "phases":{
                    "decode":decode, "vc":vc, "proof_exchange":proof_exchange,
                    "proof_generator":response.generator, "proof_check":proof_check
                }}),
            ))
        }
        Decision::Counterexample { obligation, input } => {
            let error = evidence::counterexample(problems, &obligation, &input)?;
            c.program
                .model_input(&input, fuel)?
                .map_err(|d| d.message)?;
            record(c, output, error, input, fuel, signer)
        }
    }
}

fn audit(c: &Candidate, proof: &Path, trust: Option<&TrustStore>) -> Answer<usize> {
    let bytes = read(proof)?;
    check_attestation(
        &bytes,
        trust,
        c.require_attestation,
        "proof",
        AttestationRole::Proof,
    )?;
    let proof: Evidence = parse_json(&bytes)?;
    evidence::check_format(&proof.evidence_format)?;
    require(
        proof.schema == PROOF_SCHEMA && proof.binding == c.binding,
        "proof binding does not match the artifact, layout, contract set or model",
    )?;
    require(
        proof.generator.len() == 64 && proof.generator.bytes().all(|b| b.is_ascii_hexdigit()),
        "invalid generator provenance",
    )?;
    let derived = c.program.derive(FUEL).map_err(|d| d.message)?;
    evidence::check_with_stream_tables(
        &c.program,
        &derived.obligations,
        &proof.bitvectors,
        &proof.stream_terms,
        &proof.stream_witnesses,
        &proof.obligations,
    )?;
    Ok(derived.obligations.len())
}

fn replay(c: &Candidate, record: &Path, trust: Option<&TrustStore>) -> Answer<Report> {
    let bytes = read(record)?;
    check_attestation(
        &bytes,
        trust,
        c.require_attestation,
        "counterexample record",
        AttestationRole::Proof,
    )?;
    let record: Replay = parse_json(&bytes)?;
    require(
        record.schema == REPLAY_SCHEMA
            && record.binding == c.binding
            && record.fuel <= FUEL
            && record.diagnostic.status == Status::Refuted,
        "invalid or stale counterexample binding",
    )?;
    let (entry, length) = record.input.entry_length();
    require(
        record.diagnostic.entry == Some(entry) && record.diagnostic.length == length,
        "counterexample input does not match the recorded entry or length",
    )?;
    let observed = c.program.model_input(&record.input, record.fuel)?;
    let reproduced = match (c.program.derive(record.fuel), observed) {
        (Ok(generated), Ok(ref observed)) => {
            let problems = &generated.obligations;
            if let Input::WasiStdout { .. } = record.input {
                let outcome: wasi::WasiOutcome = serde_json::from_value(json!({
                    "host_events": observed
                        .get("host_events")
                        .cloned()
                        .ok_or("WASI model outcome lacks host events")?,
                    "termination": observed
                        .get("termination")
                        .cloned()
                        .ok_or("WASI model outcome lacks termination")?,
                }))
                .map_err(|error| format!("invalid WASI model outcome: {error}"))?;
                let obligation = problems
                    .iter()
                    .find(|item| item.id == record.diagnostic.obligation)
                    .ok_or("unknown counterexample obligation")?;
                let machine::Claim::WasiErrnoCase { actual, .. } = &obligation.claim else {
                    return Err("WASI counterexample obligation is not an errno case".into());
                };
                require(
                    &outcome == actual,
                    "WASI model outcome differs from the regenerated counterexample outcome",
                )?;
            }
            {
                let diagnostic = evidence::counterexample(
                    problems,
                    &record.diagnostic.obligation,
                    &record.input,
                )?;
                let obligation = problems
                    .iter()
                    .find(|item| item.id == record.diagnostic.obligation)
                    .ok_or("unknown counterexample obligation")?;
                if matches!(
                    obligation.claim,
                    machine::Claim::Byte { .. }
                        | machine::Claim::BitByte { .. }
                        | machine::Claim::BvByte { .. }
                ) {
                    let values = evidence::counterexample_value_pair(
                        problems,
                        &record.diagnostic.obligation,
                        &record.input,
                    )?;
                    let at = record
                        .diagnostic
                        .obligation
                        .rsplit_once('-')
                        .and_then(|(_, value)| value.parse::<usize>().ok())
                        .ok_or("byte counterexample obligation lacks an output index")?;
                    let concrete = observed
                        .get("output")
                        .and_then(|output| output.get(at))
                        .and_then(|byte| byte.as_u64())
                        .ok_or("counterexample model lacks the concrete output byte")?;
                    require(
                        concrete == values.0 && concrete != values.1,
                        "concrete counterexample output does not reproduce the obligation",
                    )?;
                }
                diagnostic
            }
        }
        (Err(derived), Err(observed)) if derived == observed => observed,
        _ => return Err("counterexample did not reproduce in the model".into()),
    };
    require(
        reproduced == record.diagnostic,
        "counterexample did not reproduce",
    )?;
    Ok(Report {
        proof: Status::Refuted,
        test: "not_run",
        detail: Some(json!({"model_replayed":true, "input":record.input})),
        diagnostic: None,
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    schema: String,
    artifact: String,
    layout: String,
    expected_contract_set: String,
    model_release: String,
    target: Target,
    runner: String,
    environment: String,
    corpus: String,
    test: String,
    cases: usize,
    #[serde(default)]
    stream: Option<StreamReceipt>,
    #[serde(default)]
    #[allow(dead_code)]
    attestation: Option<Attestation>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct StreamReceipt {
    model_release: String,
    operations: String,
    trace: String,
    entries: Vec<Role>,
}

fn stream_receipt(
    file: &Path,
    tag: &str,
    receipt: &Receipt,
    model_release: &str,
    operations: &str,
) -> Answer<String> {
    let stream = receipt
        .stream
        .as_ref()
        .ok_or("missing stream receipt metadata")?;
    let trace = read(&suffix(file, &format!(".{tag}.trace.json")))?;
    let trace_digest = digest(&trace);
    let rows: Value = parse_json(&trace)?;
    require(
        stream.model_release == model_release
            && stream.operations == operations
            && stream.trace == trace_digest
            && stream.entries
                == [
                    Role::UpRequirements,
                    Role::UpInit,
                    Role::UpStep,
                    Role::UpReset,
                ]
            && rows
                .get("observations")
                .and_then(Value::as_array)
                .is_some_and(|list| list.len() == receipt.cases),
        format!("stream receipt or trace mismatch for {tag}"),
    )?;
    Ok(trace_digest)
}

fn artifact_filename(stage: Stage, target: Target) -> &'static str {
    match (stage, target) {
        (Stage::P1Stream | Stage::P2Stream, Target::Native) => "up-stream.elf",
        (Stage::P1Stream | Stage::P2Stream, Target::Wasm) => "up-stream.wasm",
        (Stage::WasiStdout, Target::Wasm) => "wasi-stdout.wasm",
        (Stage::ZlibStored, Target::Native) => "zlib-stored.elf",
        (Stage::ZlibStored, Target::Wasm) => "zlib-stored.wasm",
        (Stage::PngIdat, Target::Native) => "png-idat.elf",
        (Stage::PngIdat, Target::Wasm) => "png-idat.wasm",
        (Stage::PngZlib, Target::Native) => "png-zlib.elf",
        (Stage::PngZlib, Target::Wasm) => "png-zlib.wasm",
        // Custom packages name their artifacts after the package itself;
        // the interned package name is already static, and the concatenated
        // filename is leaked once per package exactly as stably.
        (Stage::Custom(name), Target::Native) => {
            Box::leak(format!("{}.elf", name.trim_start_matches("amber-")).into_boxed_str())
        }
        (Stage::Custom(name), Target::Wasm) => {
            Box::leak(format!("{}.wasm", name.trim_start_matches("amber-")).into_boxed_str())
        }
        _ => target.filename(),
    }
}

fn gate(
    directory: &Path,
    expected: &Path,
    corpus: &Path,
    trust: Option<&TrustStore>,
) -> Answer<Report> {
    let policy = expect(&read(expected)?)?;
    require(
        !policy.require_attestation || trust.is_some(),
        "release policy requires a trusted attestation store",
    )?;
    let release = policy.release_policy();
    require(
        matches!(
            policy.stage,
            Stage::P0
                | Stage::P1Stream
                | Stage::P2Stream
                | Stage::ZlibStored
                | Stage::PngIdat
                | Stage::PngZlib
                | Stage::WasiStdout
                | Stage::Custom(_)
        ),
        "release requires verified entry points and execution receipts",
    )?;
    let corpus_bytes = read(corpus)?;
    let corpus_digest = digest(&corpus_bytes);
    require(
        Some(&corpus_digest) == policy.test_corpus.as_ref(),
        "test corpus differs from the independently approved contract set",
    )?;
    let corpus_json: Value = parse_json(&corpus_bytes)?;
    let explicit_cases = match corpus_json.get("cases") {
        Some(cases) => Some(
            cases
                .as_array()
                .ok_or("test corpus cases field is not an array")?
                .len(),
        ),
        None => None,
    };
    let declared_cases = match corpus_json.get("case_count") {
        Some(count) => Some(
            usize::try_from(
                count
                    .as_u64()
                    .ok_or("test corpus case_count field is not an unsigned integer")?,
            )
            .map_err(|_| "test corpus case_count field exceeds this platform")?,
        ),
        None => None,
    };
    if let (Some(explicit), Some(declared)) = (explicit_cases, declared_cases) {
        require(
            explicit == declared,
            "test corpus case_count differs from its explicit case list",
        )?;
    }
    let corpus_cases = explicit_cases.or(declared_cases);
    let operations = if let Some(policy) = &policy.stream {
        let bytes = read(&directory.join("oracle-operations.json"))?;
        require(
            digest(&bytes) == policy.operations,
            "stream operation sequence differs from approved lock",
        )?;
        let rows: Vec<up::Operation> = parse_json(&bytes)?;
        require(!rows.is_empty(), "empty stream operation corpus")?;
        Some((rows.len(), policy.operations.as_str()))
    } else {
        None
    };
    let mut targets = BTreeMap::new();
    for (&target, engine) in &release.engines {
        let file = directory.join(artifact_filename(policy.stage, target));
        let c = candidate(&file, &suffix(&file, ".layout.json"), expected)?;
        require(
            c.layout.target == target && c.layout.format.is_none(),
            "artifact target or format does not match release entry",
        )?;
        let count = audit(&c, &suffix(&file, ".proof.json"), trust)?;
        let mut model_trace = None;
        for (tag, runner, role) in [
            ("model", "amber-model", AttestationRole::ModelTest),
            ("engine", engine.as_str(), AttestationRole::EngineTest),
        ] {
            let receipt_bytes = read(&suffix(&file, &format!(".{tag}.json")))?;
            check_attestation(
                &receipt_bytes,
                trust,
                policy.require_attestation,
                &format!("{runner} receipt"),
                role,
            )?;
            let receipt: Receipt = parse_json(&receipt_bytes)?;
            require(
                receipt.schema == "amber-machine-test-v3"
                    && receipt.artifact == c.binding.artifact
                    && receipt.layout == c.binding.layout
                    && receipt.expected_contract_set == c.binding.expected_contract_set
                    && receipt.model_release == c.binding.model_release
                    && receipt.target == target
                    && receipt.runner == runner
                    && receipt.corpus == corpus_digest
                    && receipt.test == "passed"
                    && operations.map_or(
                        corpus_cases.map_or(receipt.cases >= 23, |count| receipt.cases == count)
                            && receipt.stream.is_none(),
                        |(count, _)| receipt.cases == count,
                    )
                    && !receipt.environment.is_empty(),
                format!("missing, mismatched or unsuccessful {runner} receipt"),
            )?;
            if let Some((_, operations)) = operations {
                let trace =
                    stream_receipt(&file, tag, &receipt, &c.binding.model_release, operations)?;
                if tag == "model" {
                    model_trace = Some(trace);
                } else {
                    require(
                        model_trace.as_deref() == Some(&trace),
                        "model and engine traces differ",
                    )?;
                }
            }
        }
        targets.insert(target, json!({"binding":c.binding,"obligations":count}));
    }
    if let (Some(seal), Some(plan)) = (&policy.workspace, &policy.workspace_tests) {
        gate_workspace_tests(
            directory,
            expected,
            policy.stage,
            &release.engines,
            seal,
            plan,
            trust,
            policy.require_attestation,
        )?;
    }
    if !release.ffi_runners.is_empty() {
        let (cases, operations) = operations.ok_or("FFI release requires approved operations")?;
        let digest = policy
            .stream
            .as_ref()
            .and_then(|stream| stream.ffi_trace.as_deref());
        let info = gate_ffi(
            directory,
            expected,
            &release.ffi_runners,
            cases,
            operations,
            digest,
            trust,
            policy.require_attestation,
        )?;
        return Ok(Report::success(
            Status::Verified,
            "passed",
            json!({"targets": targets, "ffi": info}),
        ));
    }
    Ok(Report::success(Status::Verified, "passed", json!(targets)))
}

fn gate_workspace_tests(
    directory: &Path,
    lock: &Path,
    stage: Stage,
    engines: &BTreeMap<Target, String>,
    workspace: &str,
    plan: &str,
    trust: Option<&TrustStore>,
    require_attestation: bool,
) -> Answer<()> {
    let expected = digest(&read(lock)?);
    let mut model = None;
    for kind in ["model", "engine"] {
        let path = directory.join(format!("workspace-tests.{kind}.json"));
        let bytes = read(&path)?;
        check_attestation(
            &bytes,
            trust,
            require_attestation,
            &format!("workspace {kind} test receipt"),
            if kind == "model" {
                AttestationRole::ModelTest
            } else {
                AttestationRole::EngineTest
            },
        )?;
        let result: WorkspaceTests = parse_json(&bytes)?;
        require(
            result.schema == format!("amber-workspace-{kind}-tests-v2")
                && result.workspace == workspace
                && result.plan == plan
                && result.expected_contract_set == expected
                && result.targets.len() == engines.len(),
            format!("missing or stale workspace {kind} receipts"),
        )?;
        for (&target, engine) in engines {
            let row = result
                .targets
                .get(&target)
                .ok_or("missing workspace test target")?;
            let file = directory.join(artifact_filename(stage, target));
            let proof = suffix(&file, ".proof.json");
            require(
                row.artifact == digest(&read(&file)?)
                    && row.proof == digest(&read(&proof)?)
                    && !row.cases.is_empty()
                    && row.cases.values().all(|count| *count > 0)
                    && !row.environment.is_empty()
                    && row.runner
                        == if kind == "model" {
                            "amber-model"
                        } else {
                            engine
                        },
                format!("missing or mismatched workspace {kind} test record"),
            )?;
        }
        if let Some(model) = &model {
            require(
                model
                    == &result
                        .targets
                        .iter()
                        .map(|(target, row)| (*target, row.cases.clone()))
                        .collect::<BTreeMap<_, _>>(),
                "workspace execution cases differ from the model test plan",
            )?;
        } else {
            model = Some(
                result
                    .targets
                    .into_iter()
                    .map(|(target, row)| (target, row.cases))
                    .collect::<BTreeMap<_, _>>(),
            );
        }
    }
    Ok(())
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct FfiReceipt {
    schema: String,
    artifact: String,
    proof: String,
    expected_contract_set: String,
    operations: String,
    trace: String,
    runner: String,
    environment: String,
    cases: usize,
    test: String,
    runner_ns: u64,
    #[serde(default)]
    #[allow(dead_code)]
    attestation: Option<Attestation>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct NativeComponentReceipt {
    schema: String,
    artifact: String,
    proof: String,
    trace: String,
    operations: String,
    runner: String,
    environment: String,
    cases: usize,
    test: String,
    #[serde(default)]
    #[allow(dead_code)]
    attestation: Option<Attestation>,
}

fn check_native_component(
    file: &Path,
    c: &Candidate,
    proof: &str,
    cases: usize,
    operations: &str,
    public_trace: &str,
    trust: Option<&TrustStore>,
    require_attestation: bool,
) -> Answer<()> {
    let bytes = read(&suffix(file, ".native.json"))?;
    check_attestation(
        &bytes,
        trust,
        require_attestation,
        "native component receipt",
        AttestationRole::FfiTest,
    )?;
    let result: NativeComponentReceipt = parse_json(&bytes)?;
    let bytes = read(&suffix(file, ".native.trace.json"))?;
    let trace: Value = parse_json(&bytes)?;
    let rows = trace
        .get("observations")
        .and_then(Value::as_array)
        .ok_or("missing component traces")?;
    require(
        result.schema == "amber-native-component-receipt-v2"
            && result.artifact == c.binding.artifact
            && result.proof == proof
            && result.trace == digest(&bytes)
            && result.operations == operations
            && result.runner == "linux-x86-64"
            && !result.environment.is_empty()
            && result.test == "passed"
            && result.cases == cases
            && rows.len() == cases,
        "missing or mismatched native shared component receipt",
    )?;
    let layout = ((up::WORKSPACE_ALIGNMENT as u32) << 16) | up::WORKSPACE_SIZE as u32;
    require(
        trace["workspace_size"] == up::WORKSPACE_SIZE
            && trace["workspace_alignment"] == up::WORKSPACE_ALIGNMENT,
        "native shared component reported a different workspace ABI",
    )?;
    let mut wire = layout.to_le_bytes().to_vec();
    for row in rows {
        let statuses = ["ok", "need_input", "need_output", "done", "error"];
        let errors = [
            "invalid_state",
            "invalid_argument",
            "truncated_row",
            "limit_reached",
        ];
        let status = statuses
            .iter()
            .position(|&value| row["status"] == value)
            .ok_or("invalid component status")?;
        let error = if row["error"].is_null() {
            0
        } else {
            errors
                .iter()
                .position(|&value| row["error"] == value)
                .ok_or("invalid component error")?
                + 1
        };
        let consumed = row["consumed"]
            .as_u64()
            .filter(|n| *n <= CAP as u64)
            .ok_or("invalid component consumed")?;
        let written = row["written"]
            .as_u64()
            .filter(|n| *n <= CAP as u64)
            .ok_or("invalid component written")?;
        wire.extend(
            (status as u32 | (error as u32) << 4 | (consumed as u32) << 8 | (written as u32) << 16)
                .to_le_bytes(),
        );
        if let Some(output) = row.get("output") {
            let output: Vec<u8> =
                serde_json::from_value(output.clone()).map_err(|e| e.to_string())?;
            wire.extend(output);
        }
    }
    require(
        digest(&wire) == public_trace,
        "native shared component disagrees with the approved public FFI trace",
    )
}

fn gate_ffi(
    directory: &Path,
    lock: &Path,
    formats: &BTreeMap<Format, BTreeSet<String>>,
    cases: usize,
    operations: &str,
    trace: Option<&str>,
    trust: Option<&TrustStore>,
    require_attestation: bool,
) -> Answer<Value> {
    let mut verified = BTreeMap::new();
    for (&format, runners) in formats {
        let basename = match format {
            Format::Shared => "libamber_up.so",
            Format::Static => "libamber_up.a",
            Format::LinkedStatic => "static-client",
        };
        let file = directory.join(basename);
        let proof = suffix(&file, ".proof.json");
        let c = candidate(&file, &suffix(&file, ".layout.json"), lock)?;
        require(
            c.layout.format == Some(format),
            "incorrect FFI release artifact format",
        )?;
        let count = audit(&c, &proof, trust)?;
        let proof_digest = digest(&read(&proof)?);
        for runner in runners {
            let trace = trace.ok_or("FFI runners require an approved C ABI trace")?;
            if runner == "guarded-native" {
                check_native_component(
                    &file,
                    &c,
                    &proof_digest,
                    cases,
                    operations,
                    trace,
                    trust,
                    require_attestation,
                )?;
                continue;
            }
            let receipt_bytes = read(&suffix(&file, &format!(".{runner}.json")))?;
            check_attestation(
                &receipt_bytes,
                trust,
                require_attestation,
                &format!("{runner} FFI receipt"),
                AttestationRole::FfiTest,
            )?;
            let result: FfiReceipt = parse_json(&receipt_bytes)?;
            let actual_trace = read(&suffix(&file, &format!(".{runner}.trace")))?;
            require(
                result.schema == "amber-ffi-receipt-v2"
                    && result.artifact == c.binding.artifact
                    && result.proof == proof_digest
                    && result.expected_contract_set == c.binding.expected_contract_set
                    && result.operations == operations
                    && result.trace == trace
                    && digest(&actual_trace) == trace
                    && result.runner == runner.as_str()
                    && result.cases == cases
                    && result.test == "passed"
                    && !result.environment.is_empty()
                    && result.runner_ns > 0,
                format!("missing, mismatched or unsuccessful {runner} FFI receipt"),
            )?;
        }
        verified.insert(
            basename,
            json!({"binding":c.binding, "obligations":count, "runners":runners}),
        );
    }
    Ok(json!(verified))
}

fn model(c: &Candidate, path: &Path) -> Answer<Report> {
    let case: Input = parse_json(&read(path)?)?;
    match c.program.model_input(&case, FUEL)? {
        Ok(value) => Ok(Report::success(Status::Unknown, "not_run", value)),
        Err(failure) => Ok(Report::failure(failure)),
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WorkspaceTests {
    schema: String,
    workspace: String,
    plan: String,
    expected_contract_set: String,
    targets: BTreeMap<Target, WorkspaceTargetTests>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    attestation: Option<Attestation>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WorkspaceTargetTests {
    artifact: String,
    proof: String,
    runner: String,
    environment: String,
    cases: BTreeMap<String, usize>,
}

fn model_workspace_tests(
    manifest: &Path,
    directory: &Path,
    lock: &Path,
    trust: Option<&TrustStore>,
    signer: Option<&SecretKeyFile>,
) -> Answer<Report> {
    let loaded = workspace::load(manifest)?;
    let seal = loaded
        .seal
        .as_ref()
        .ok_or("test requires a local workspace")?;
    require(
        !loaded.tests.is_empty(),
        "workspace has no test declarations",
    )?;
    let expected_lock = digest(&read(lock)?);
    let policy = expect(&read(lock)?)?;
    require(
        policy.targets.keys().copied().eq(loaded.package.targets()),
        "approved release targets differ from the workspace targets",
    )?;
    if !policy.component_loaders.is_empty() {
        loaded.require_c_exports()?;
    }
    let custom = matches!(loaded.package.stage, Stage::Custom(_));
    let mut targets = BTreeMap::new();
    for target in loaded.package.targets() {
        let artifact = directory.join(artifact_filename(loaded.package.stage, target));
        let proof = suffix(&artifact, ".proof.json");
        let c = candidate(&artifact, &suffix(&artifact, ".layout.json"), lock)?;
        require(
            c.layout.workspace.as_ref() == Some(seal)
                && c.layout.target == target
                && c.layout.format.is_none(),
            "test artifact was not built from this workspace lock and target",
        )?;
        let evidence_digest = if custom {
            // Custom workspaces verify through composition certificates,
            // not prover proofs: the certificate validates the whole
            // artifact text instruction by instruction, including every
            // callee composition, with the same audit the checker runs.
            // The certificate file and its contract travel next to the
            // artifact exactly as prover proofs do for built-in workspaces.
            let certificate = suffix(&artifact, ".certificate.json");
            let contract = suffix(&artifact, ".cert-contract.json");
            let bytes = read(&artifact)?;
            let start = c
                .layout
                .entries
                .values()
                .map(|(start, _)| *start)
                .min()
                .ok_or("workspace artifact has no entries")?;
            let end = c
                .layout
                .entries
                .values()
                .map(|(_, end)| *end)
                .max()
                .ok_or("workspace artifact has no entries")?;
            let report = amber_machine_poc::cert::audit_certificate(
                &bytes[start..end],
                &read(&contract)?,
                &read(&certificate)?,
            );
            require(
                report.verdict == amber_machine_poc::proof::Verdict::Verified,
                format!("custom workspace certificate does not verify: {}", report.detail),
            )?;
            digest(&read(&certificate)?)
        } else {
            audit(&c, &proof, trust)?;
            digest(&read(&proof)?)
        };
        let mut cases = BTreeMap::new();
        for test in &loaded.tests {
            let count = workspace_test::run(&c.program, test, &loaded.corpus(test)?)?;
            cases.insert(test.name.clone(), count);
        }
        targets.insert(
            target,
            WorkspaceTargetTests {
                artifact: c.binding.artifact,
                proof: evidence_digest,
                runner: "amber-model".into(),
                environment: format!("{} {}", env::consts::OS, env::consts::ARCH),
                cases,
            },
        );
    }
    let plan = digest(&serde_json::to_vec(&loaded.tests).map_err(|e| e.to_string())?);
    require(
        policy.workspace_tests.as_deref() == Some(&plan),
        "workspace test plan is not approved in the contract set",
    )?;
    let receipt = WorkspaceTests {
        schema: "amber-workspace-model-tests-v2".into(),
        workspace: seal.clone(),
        plan,
        expected_contract_set: expected_lock,
        targets,
        attestation: None,
    };
    let receipt_path = directory.join("workspace-tests.model.json");
    write_json(&receipt_path, &receipt)?;
    sign_file(&receipt_path, signer)?;
    let report = serde_json::to_value(receipt).map_err(|e| e.to_string())?;
    Ok(Report::success(Status::Verified, "passed", report))
}

/// Emit the C header for a workspace's declared exports: one prototype per
/// export, derived from the entry's contract ABI exactly as the machine
/// derives it - never annotated.  An input-len entry with a u32 result is
/// `uint32_t symbol(const uint8_t *input, size_t len)`; memory-writing
/// entries take their output region first.  The header is what the C
/// client compiles against, so deriving it from the same specification
/// the verification proves keeps the FFI surface honest by construction.
fn workspace_header(manifest: &Path, output: &Path) -> Answer<Report> {
    let loaded = workspace::load(manifest)?;
    let exports = loaded
        .exports
        .as_ref()
        .filter(|exports| !exports.is_empty())
        .ok_or("workspace declares no C exports")?;
    let Stage::Custom(package_name) = loaded.package.stage else {
        return Err("header generation applies to custom workspaces".into());
    };
    let mut text = String::new();
    text.push_str("/* Generated by amber-machine header - do not edit.
");
    text.push_str("   Prototypes derive from the verified contract specifications. */
");
    text.push_str("#ifndef AMBER_EXPORTS_H
#define AMBER_EXPORTS_H

");
    text.push_str("#include <stddef.h>
#include <stdint.h>

");
    text.push_str("#ifdef __cplusplus
extern \"C\" {
#endif

");
    let mut names: Vec<_> = exports.iter().collect();
    names.sort_by_key(|(_, symbol)| symbol.clone());
    for (role, symbol) in names {
        let Role::Custom(entry) = role else {
            return Err("built-in role exports use their own hand-written headers".into());
        };
        let registered = amber_machine_poc::registry::entry(entry)
            .ok_or_else(|| format!("export {entry} is not a registered entry"))?;
        let prototype = match registered.spec.abi {
            amber_machine_poc::spec::Abi::InputLen => {
                require(
                    registered.spec.result_expr().is_some(),
                    format!("export {entry} returns no result - nothing a C caller can observe"),
                )?;
                format!("uint32_t {symbol}(const uint8_t *input, size_t len)")
            }
            amber_machine_poc::spec::Abi::OutputInputLen => {
                format!("void {symbol}(uint8_t *output, const uint8_t *input, size_t len)")
            }
            amber_machine_poc::spec::Abi::OutputInputPreviousLen => format!(
                "void {symbol}(uint8_t *output, const uint8_t *input, const uint8_t *previous, size_t len)"
            ),
        };
        text.push_str(&prototype);
        text.push_str(";
");
    }
    text.push_str("
#ifdef __cplusplus
}
#endif

#endif
");
    fs::write(output, text).map_err(|e| e.to_string())?;
    Ok(Report::success(
        Status::Unknown,
        "not_run",
        json!({"file": output, "package": package_name}),
    ))
}

/// Emit the verification contract set for a custom workspace: every entry
/// the target recipes select, with its contract id, exact specification
/// text and per-target instruction forms, bound to the workspace seal.
/// Verification reconstructs obligations from this trusted policy alone —
/// never from the artifact or the source tree — so the generated file is
/// the object release review approves.
fn workspace_contract_set(manifest: &Path, output: &Path) -> Answer<Report> {
    let loaded = workspace::load(manifest)?;
    let seal = loaded
        .seal
        .as_ref()
        .ok_or("contract-set requires a local workspace")?;
    let Stage::Custom(package_name) = loaded.package.stage else {
        return Err("contract-set generation applies to custom workspaces".into());
    };
    let registered = amber_machine_poc::registry::package(package_name)
        .ok_or("custom workspace did not register its entries")?;
    let mut entries = serde_json::Map::new();
    for entry in &registered.entries {
        entries.insert(
            entry.name.to_owned(),
            json!({
                "contract": entry.contract,
                "spec": entry.spec_text,
                "native_forms": entry.native_forms,
                "wasm_forms": entry.wasm_forms,
            }),
        );
    }
    let mut targets = serde_json::Map::new();
    for target in loaded.package.targets() {
        let target_name = match target {
            Target::Native => "x86-64-linux",
            Target::Wasm => "wasm32-core",
        };
        let Some((model, abi, loader)) = machine_profiles(loaded.package.stage)
            .into_iter()
            .find(|(profile_target, _, _, _)| *profile_target == target)
            .map(|(_, model, abi, loader)| (model, abi, loader))
        else {
            return Err(format!("no machine profile for {target_name}"));
        };
        targets.insert(
            target_name.to_owned(),
            json!({"machine": model, "abi": abi, "loader": loader}),
        );
    }
    let mut set = serde_json::Map::new();
    set.insert("schema".into(), json!("amber-machine-contract-set-v1"));
    set.insert("package".into(), json!(package_name));
    set.insert("targets".into(), serde_json::Value::Object(targets));
    set.insert("stage".into(), json!(package_name));
    set.insert("custom_entries".into(), serde_json::Value::Object(entries));
    if let Some(exports) = &loaded.exports {
        if !exports.is_empty() {
            let mut map = serde_json::Map::new();
            for (role, symbol) in exports {
                let Role::Custom(entry) = role else {
                    return Err("built-in roles cannot be custom workspace exports".into());
                };
                map.insert((*entry).to_owned(), json!(symbol));
            }
            set.insert("c_exports".into(), serde_json::Value::Object(map));
            set.insert(
                "component_loaders".into(),
                json!({"shared": "elf64-dyn-pic-v1", "static": "elf64-ar-pic-v1"}),
            );
        }
    }
    set.insert("workspace".into(), json!(seal));
    // The test-plan binding travels with the workspace binding even when the
    // workspace declares no tests: the empty plan digest is the honest
    // statement that no tests are approved, and the contract-set validator
    // requires the pair to be present or absent together.
    let plan = digest(&serde_json::to_vec(&loaded.tests).map_err(|e| e.to_string())?);
    set.insert("workspace_tests".into(), json!(plan));
    write_json(output, &serde_json::Value::Object(set))?;
    Ok(Report::success(
        Status::Unknown,
        "not_run",
        json!({"file": output, "workspace": seal}),
    ))
}

fn run(args: &[String]) -> Answer<Report> {
    let path = |s: &str| PathBuf::from(s);
    match args {
        [mode, secret, public, options @ ..] if mode == "keygen" => {
            let mut roles = AttestationRole::all();
            for option in options.chunks(2) {
                match option {
                    [flag, value] if flag == "--roles" => {
                        roles = value
                            .split(',')
                            .map(AttestationRole::parse)
                            .collect::<Answer<Vec<_>>>()?;
                    }
                    _ => return Err("unknown keygen option".into()),
                }
            }
            let (secret_key, verification_key) = attestation::generate(roles)?;
            write_secret_json(&path(secret), &secret_key)?;
            write_json(&path(public), &verification_key)?;
            Ok(Report::success(Status::Unknown, "not_run", json!({
                "key_id": verification_key.key_id,
                "public_key": verification_key.public_key,
                "algorithm": verification_key.algorithm
            })))
        }
        [mode, input, secret, output] if mode == "sign" => {
            let secret = load_secret(&path(secret))?;
            let input_path = path(input);
            let signed = attestation::sign_document(&read(&input_path)?, &secret)?;
            fs::write(&path(output), signed).map_err(|e| e.to_string())?;
            Ok(Report::success(Status::Unknown, "not_run", json!({"signed":true})))
        }
        [mode, output, keys @ ..] if mode == "trust" && !keys.is_empty() => {
            let keys: Answer<Vec<VerificationKeyFile>> = keys
                .iter()
                .map(|key| parse_json(&read(&path(key))?))
                .collect();
            let store = TrustStore {
                schema: attestation::TRUST_SCHEMA.into(),
                keys: keys?,
            };
            attestation::validate_trust(&store)?;
            write_json(&path(output), &store)?;
            Ok(Report::success(Status::Unknown, "not_run", json!({"keys":store.keys.len()})))
        }
        [mode, file] if mode == "oracle-up" => {
            let operations = parse_json(&read(Path::new(file))?)?;
            let trace = serde_json::to_value(up::trace(operations)?).map_err(|error| error.to_string())?;
            Ok(Report::success(Status::Unknown, "not_run", trace))
        }
        [mode, file] if mode == "lock" => {
            let manifest = path(file);
            let seal = workspace::lock(&manifest)?;
            Ok(Report::success(Status::Unknown, "not_run",
                json!({"workspace": seal, "file": workspace::lock_path(&manifest)})))
        }
        [mode, file, output] if mode == "contract-set" => {
            workspace_contract_set(&path(file), &path(output))
        }
        [mode, file, output] if mode == "header" => {
            workspace_header(&path(file), &path(output))
        }
        [mode, file] if mode == "test-plan" => {
            let input = workspace::load(&path(file))?;
            require(input.seal.is_some(), "test-plan requires a local workspace")?;
            Ok(Report::success(Status::Unknown, "not_run", json!({"workspace": input.seal, "tests": input.tests})))
        }
        [mode, file, directory, lock, options @ ..] if mode == "test" => {
            let mut trust_path = None;
            let mut signer_path = None;
            for option in options.chunks(2) {
                match option {
                    [flag, value] if flag == "--trust" => trust_path = Some(path(value)),
                    [flag, value] if flag == "--sign-key" => signer_path = Some(path(value)),
                    _ => return Err("unknown test option".into()),
                }
            }
            let trust = trust_path.as_deref().map(load_trust).transpose()?;
            let signer = signer_path.as_deref().map(load_secret).transpose()?;
            model_workspace_tests(
                &path(file),
                &path(directory),
                &path(lock),
                trust.as_ref(),
                signer.as_ref(),
            )
        }
        [mode, ..] if mode == "get" => Ok(Report::failure(Diagnostic::error(Status::Unsupported,
            "network-package", "network package retrieval is outside the local workspace profile"))),
        [mode, file] if mode == "check" => {
            let parsing = Span::start();
            let package = workspace::load(Path::new(file))?;
            let parse = parsing.finish();
            let mut targets = BTreeMap::new();
            for target in package.package.targets() {
                let (bytes, layout, build) = build(&package, target)?;
                let checking = Span::start();
                match target {
                    Target::Native => { native::inspect(&bytes, &layout.entries, layout.stage)?; }
                    Target::Wasm => { wasm::inspect(&bytes, layout.stage)?; }
                }
                targets.insert(target, json!({"build":build,"check":checking.finish()}));
            }
            Ok(Report::success(Status::Unknown, "not_run", json!({"checked":true, "workspace":package.seal, "tests":package.tests,
                "phases":{"parse":parse,"targets":targets}})))
        }
        [mode, file, target, output] if mode == "build" => {
            let parsing = Span::start();
            let package = workspace::load(Path::new(file))?;
            let target = Target::parse(target)?;
            let parse = parsing.finish();
            let (bytes, layout, timing) = build(&package, target)?;
            let output = path(output);
            fs::write(&output, &bytes).map_err(|e| e.to_string())?;
            #[cfg(unix)]
            if target == Target::Native {
                use std::os::unix::fs::PermissionsExt;
                fs::set_permissions(&output, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
            }
            write_json(&suffix(&output, ".layout.json"), &layout)?;
            Ok(Report::success(Status::Unknown, "not_run", json!({
                "size":bytes.len(),"artifact":digest(&bytes), "parse_ms":parse.milliseconds,
                "encode_link_ms":timing.encode.milliseconds+timing.link.milliseconds,
                "phases":{"parse":parse,"encode":timing.encode,"link":timing.link}})))
        }
        [mode, source_path, role_list, output] if mode == "build-object" => {
            let parsing = Span::start();
            let input = workspace::load(&path(source_path))?;
            require(
                input.package.targets().any(|target| target == Target::Native),
                "object build requires a declared native target",
            )?;
            let profile = elf_object::ObjectProfile::for_stage(input.package.stage)?;
            let roles = elf_object::parse_role_list_for_profile(role_list, profile)?;
            let parse = parsing.finish();
            let encoding = Span::start();
            let bytes = elf_object::encode(&input.package, &roles)?;
            let encode = encoding.finish();
            fs::write(&path(output), &bytes).map_err(|e| e.to_string())?;
            Ok(Report::success(Status::Unknown, "not_run", json!({
                "artifact": digest(&bytes), "size": bytes.len(), "format": profile.loader(),
                "roles": roles, "workspace": input.seal,
                "phases":{"parse":parse,"encode":encode}
            })))
        }
        [mode, plan, output] if mode == "compose-objects" => {
            let composing = Span::start();
            let composed = elf_object::compose(&path(plan))?;
            let compose = composing.finish();
            let output = path(output);
            fs::write(&output, &composed.bytes).map_err(|e| e.to_string())?;
            #[cfg(unix)]
            if composed.format.is_none() {
                use std::os::unix::fs::PermissionsExt;
                fs::set_permissions(&output, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
            }
            write_json(&suffix(&output, ".layout.json"), &Layout {
                schema: LAYOUT_SCHEMA.into(), target: Target::Native, stage: composed.stage,
                entries: composed.spans, format: composed.format, workspace: composed.workspace.clone(),
            })?;
            Ok(Report::success(Status::Unknown, "not_run", json!({
                "artifact": digest(&composed.bytes), "size": composed.bytes.len(), "format": composed.output_format,
                "stage": composed.stage, "object_loader": composed.object_loader,
                "objects": composed.objects, "workspace": composed.workspace,
                "phases":{"compose":compose}
            })))
        }
        [mode, source_path, kind, output] if mode == "build-lib" => {
            let parsing = Span::start();
            let format = Format::parse(kind)?;
            let input = workspace::load(&path(source_path))?;
            input.require_c_exports()?;
            require(input.package.targets().any(|target| target == Target::Native), "C library requires a declared native target")?;
            let exports: Vec<(Role, &str)> = input
                .exports
                .as_ref()
                .map(|exports| {
                    exports
                        .iter()
                        .map(|(role, symbol)| (*role, symbol.as_str()))
                        .collect()
                })
                .unwrap_or_else(|| elf_component::EXPORTS.to_vec());
            let package = input.package;
            let parse = parsing.finish();
            let (bytes, entries, timing) = elf_component::link(&package, format, &exports)?;
            let output = path(output);
            let layout = Layout {
                schema: LAYOUT_SCHEMA.into(), target: Target::Native, stage: package.stage,
                entries, format: Some(format), workspace: input.seal,
            };
            fs::write(&output, &bytes).map_err(|e| e.to_string())?;
            write_json(&suffix(&output, ".layout.json"), &layout)?;
            Ok(Report::success(Status::Unknown, "not_run", json!({
                "artifact": digest(&bytes), "size": bytes.len(), "format": format,
                "phases":{"parse":parse,"encode":timing.encode,"link":timing.link}
            })))
        }
        [mode, host, archive, archive_layout, lock, output] if mode == "attach-static" => {
            let archive = candidate(&path(archive), &path(archive_layout), &path(lock))?;
            require(archive.layout.format == Some(Format::Static), "attach-static requires a static archive layout")?;
            let bytes = read(&path(host))?;
            let entries = elf_component::attach_static(&bytes, &archive.layout.entries, archive.layout.stage)?;
            write_json(&path(output), &Layout {
                schema: LAYOUT_SCHEMA.into(), target: Target::Native, stage: archive.layout.stage,
                entries, format: Some(Format::LinkedStatic), workspace: archive.layout.workspace,
            })?;
            Ok(Report::success(Status::Unknown, "not_run", json!({"artifact": digest(&bytes), "format":"linked_static"})))
        }
        [mode, file, layout, lock, generator, proof, options @ ..] if mode == "verify" => {
            let mut fuel = FUEL;
            let mut millis = 10_000;
            let mut reuse = false;
            let mut trust_path = None;
            let mut signer_path = None;
            for option in options.chunks(2) {
                match option {
                    [flag, value] if flag == "--fuel" => fuel = value.parse::<usize>().map_err(|_| "invalid fuel")?,
                    [flag, value] if flag == "--timeout-ms" => millis = value.parse::<u64>().map_err(|_| "invalid timeout")?,
                    [flag, value] if flag == "--reuse" => reuse = value.parse::<bool>().map_err(|_| "invalid reuse option")?,
                    [flag, value] if flag == "--trust" => trust_path = Some(path(value)),
                    [flag, value] if flag == "--sign-key" => signer_path = Some(path(value)),
                    _ => return Err("unknown verify option".into()),
                }
            }
            let trust = trust_path.as_deref().map(load_trust).transpose()?;
            let signer = signer_path.as_deref().map(load_secret).transpose()?;
            require(fuel <= FUEL && millis <= 60_000, "verification resource limit exceeds the supported maximum")?;
            let decoding = Span::start();
            let c = match candidate(&path(file), &path(layout), &path(lock)) {
                Ok(c) => c,
                Err(error) => return Ok(Report::failure(Diagnostic::error(Status::Unsupported, "artifact-profile", error))),
            };
            let decode = decoding.finish();
            if reuse {
                require(fuel == FUEL, "proof reuse requires the full verification profile")?;
                let checking = Span::start();
                if let Ok(obligations) = audit(&c, &path(proof), trust.as_ref()) {
                    return Ok(Report::success(Status::Verified, "not_run", json!({
                        "obligations": obligations, "binding": c.binding, "cache_hit": true,
                        "phases": {"decode":decode, "audit":checking.finish()}
                    })));
                }
            }
            verify(
                &c,
                &path(generator),
                &path(proof),
                fuel,
                Duration::from_millis(millis),
                decode,
                signer.as_ref(),
            )
        }
        [mode, file, layout, lock, proof, options @ ..] if mode == "audit" => {
            let mut trust_path = None;
            for option in options.chunks(2) {
                match option {
                    [flag, value] if flag == "--trust" => trust_path = Some(path(value)),
                    _ => return Err("unknown audit option".into()),
                }
            }
            let trust = trust_path.as_deref().map(load_trust).transpose()?;
            let decoding = Span::start();
            let c = candidate(&path(file), &path(layout), &path(lock))?;
            let decode = decoding.finish();
            let checking = Span::start();
            let obligations = audit(&c, &path(proof), trust.as_ref())?;
            let audit = checking.finish();
            Ok(Report::success(Status::Verified, "not_run", json!({"obligations":obligations,
                "binding":c.binding,"audit_ms":decode.milliseconds+audit.milliseconds,
                "phases":{"decode":decode,"audit":audit}})))
        }
        [mode, file, layout, lock, input] if mode == "model-up" => {
            let c = candidate(&path(file), &path(layout), &path(lock))?;
            require(c.layout.stage.has_stream(), "model-up requires a stream artifact")?;
            let operations = parse_json(&read(&path(input))?)?;
            Ok(Report::success(Status::Unknown, "not_run", c.program.model_stream(operations)?))
        }
        [mode, body, input] if mode == "exec-body" => {
            // Concrete execution of the instruction model over region-checked
            // memory — the dynamic comparison leg, independent of the bounded
            // engine's fixed-capacity arrays.
            let input: Value = parse_json(&read(&path(input))?)?;
            let len = input["len"].as_u64().ok_or("exec-body input needs len")?;
            let byte_list = |key: &str| -> Answer<Vec<u8>> {
                input[key]
                    .as_array()
                    .ok_or_else(|| format!("exec-body input needs {key}"))?
                    .iter()
                    .map(|v| {
                        v.as_u64()
                            .filter(|b| *b <= 0xff)
                            .map(|b| b as u8)
                            .ok_or_else(|| format!("exec-body {key} has a non-byte"))
                    })
                    .collect()
            };
            let source = byte_list("source")?;
            let prior_output = byte_list("prior_output")?;
            let src = input["src"].as_u64().unwrap_or(65536);
            let dst = input["dst"].as_u64().unwrap_or(0);
            let regions = vec![
                amber_machine_poc::concrete::ConcreteRegion {
                    base: dst,
                    writable: true,
                    bytes: prior_output,
                },
                amber_machine_poc::concrete::ConcreteRegion {
                    base: src,
                    writable: false,
                    bytes: source,
                },
            ];
            // Disjointness is the caller precondition of the contract; an
            // overlapping layout is a precondition violation, not a run.
            {
                let spans_overlap = |a: &amber_machine_poc::concrete::ConcreteRegion,
                                     b: &amber_machine_poc::concrete::ConcreteRegion| {
                    a.base < b.base + b.bytes.len() as u64 && b.base < a.base + a.bytes.len() as u64
                };
                if spans_overlap(&regions[0], &regions[1]) {
                    return Err("exec-body regions overlap — the disjointness precondition is violated".into());
                }
            }
            let mut machine = amber_machine_poc::concrete::Concrete::entry(dst, src, len, regions);
            let body_bytes = read(&path(body))?;
            let outcome = machine.run(&body_bytes, 100_000_000);
            match outcome {
                amber_machine_poc::concrete::Outcome::Returned { steps } => {
                    let output: Vec<u64> = machine.regions[0].bytes.iter().map(|b| u64::from(*b)).collect();
                    Ok(Report::success(Status::Unknown, "not_run", json!({
                        "output": output,
                        "steps": steps,
                    })))
                }
                amber_machine_poc::concrete::Outcome::Fault(reason) => {
                    Err(format!("concrete execution fault: {reason}"))
                }
                amber_machine_poc::concrete::Outcome::BudgetExhausted => {
                    Err("concrete execution did not terminate within the step budget".into())
                }
            }
        }
        [mode, body, contract, certificate] if mode == "audit-cert" => {
            let report = amber_machine_poc::cert::audit_certificate(
                &read(&path(body))?,
                &read(&path(contract))?,
                &read(&path(certificate))?,
            );
            let status = match report.verdict {
                amber_machine_poc::proof::Verdict::Verified => Status::Verified,
                amber_machine_poc::proof::Verdict::Refuted => Status::Refuted,
                amber_machine_poc::proof::Verdict::Unsupported => Status::Unsupported,
                _ => Status::Unknown,
            };
            Ok(Report::success(status, "not_run", json!({
                "verdict": format!("{:?}", report.verdict),
                "detail": report.detail,
            })))
        }
        [mode, file, layout, lock, input] if mode == "model" => {
            model(&candidate(&path(file), &path(layout), &path(lock))?, &path(input))
        }
        [mode, file, layout, lock, input, options @ ..] if mode == "replay" => {
            let mut trust_path = None;
            for option in options.chunks(2) {
                match option {
                    [flag, value] if flag == "--trust" => trust_path = Some(path(value)),
                    _ => return Err("unknown replay option".into()),
                }
            }
            let trust = trust_path.as_deref().map(load_trust).transpose()?;
            replay(
                &candidate(&path(file), &path(layout), &path(lock))?,
                &path(input),
                trust.as_ref(),
            )
        }
        [mode, directory, lock, corpus, options @ ..] if mode == "gate" => {
            let mut trust_path = None;
            for option in options.chunks(2) {
                match option {
                    [flag, value] if flag == "--trust" => trust_path = Some(path(value)),
                    _ => return Err("unknown gate option".into()),
                }
            }
            let trust = trust_path.as_deref().map(load_trust).transpose()?;
            gate(&path(directory), &path(lock), &path(corpus), trust.as_ref())
        }
        _ => Err("usage: keygen SECRET_KEY PUBLIC_KEY [--roles ROLES] | sign INPUT SECRET_KEY OUTPUT | trust OUTPUT PUBLIC_KEY... | lock WORKSPACE | test-plan WORKSPACE | test WORKSPACE ARTIFACT_DIR LOCK [--trust TRUST] [--sign-key SECRET_KEY] | oracle-up OPERATIONS | check SOURCE | build SOURCE TARGET OUTPUT | build-object SOURCE ROLE[,ROLE...] OUTPUT.o | compose-objects PLAN OUTPUT | build-lib SOURCE shared|static OUTPUT | attach-static HOST ARCHIVE ARCHIVE_LAYOUT LOCK OUTPUT_LAYOUT | verify ARTIFACT LAYOUT LOCK GENERATOR PROOF [--fuel N] [--timeout-ms N] [--reuse true|false] [--trust TRUST] [--sign-key SECRET_KEY] | audit ARTIFACT LAYOUT LOCK PROOF [--trust TRUST] | audit-cert BODY CONTRACT CERTIFICATE | exec-body BODY INPUT | model ARTIFACT LAYOUT LOCK INPUT | model-up ARTIFACT LAYOUT LOCK OPERATIONS | replay ARTIFACT LAYOUT LOCK RECORD [--trust TRUST] | gate ARTIFACT_DIR LOCK CORPUS [--trust TRUST]".into()),
    }
}

fn main() {
    let options: Vec<String> = env::args().skip(1).collect();
    let report = run(&options).unwrap_or_else(|error| {
        Report::failure(Diagnostic::error(Status::Error, "command", error))
    });
    println!(
        "{}",
        serde_json::to_string(&report).expect("serializable report")
    );
    if report.diagnostic.is_some() {
        std::process::exit(1);
    }
}
