use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{fs, path::Path};

pub type Answer<T> = Result<T, String>;

/// Intern a user-declared identifier as a `'static` string.  Custom package
/// and entry identities are part of the verifier's data, not its code; each
/// distinct name is leaked exactly once so identities can remain `Copy`.
/// The number of distinct names in any verification run is bounded by the
/// size of the package data that declared them.
/// Process-lifetime interning for entry/role names - same ownership
/// contract as `cert::intern` (see there): bounded by distinct consumed
/// input, never shrinking, service-deployment remediation is the
/// migration of the Role enums to owned names.
pub fn intern(name: &str) -> &'static str {
    use std::collections::BTreeSet;
    use std::sync::{Mutex, OnceLock};
    static INTERNED: OnceLock<Mutex<BTreeSet<&'static str>>> = OnceLock::new();
    let set = INTERNED.get_or_init(|| Mutex::new(BTreeSet::new()));
    let mut guard = set.lock().expect("interner lock");
    if let Some(found) = guard.get(name) {
        return found;
    }
    let leaked: &'static str = Box::leak(name.to_string().into_boxed_str());
    guard.insert(leaked);
    leaked
}

/// Validate a user-declared identifier.  Names must be lowercase snake case
/// so they can never collide with the built-in entry and package spellings
/// reserved by the manual `Serialize`/`Deserialize` implementations below.
pub fn custom_identifier(name: &str) -> Answer<&str> {
    require(
        !name.is_empty()
            && name.len() <= 64
            && name
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
            && name.bytes().next().is_some_and(|b| b.is_ascii_lowercase()),
        format!("invalid custom identifier {name:?}"),
    )?;
    Ok(name)
}
pub const ADD: &str = "add.u64.v1";
pub const COPY: &str = "copy.bytes.v1";
pub const COPY64: &str = "copy.bytes64.v1";
pub const SPAN: &str = "up.span.v1";
pub const SUB_SPAN: &str = "sub.span.v1";
pub const SUB4_SPAN: &str = "sub4.span.v1";
pub const AVG_SPAN: &str = "avg.span.v1";
pub const PAETH_SPAN: &str = "paeth.span.v1";
pub const AVG4_SPAN: &str = "avg4.span.v1";
pub const PAETH4_SPAN: &str = "paeth4.span.v1";
pub const PNG2_SPAN: &str = "png2.sub-paeth-width16.v1";
pub const CRC32_SPAN: &str = "crc32.span.v1";
pub const CRC32_CHUNK_SPAN: &str = "crc32.chunk4.span.v1";
pub const ZLIB_STORED_SPAN: &str = "zlib.stored-final16.v1";
pub const ZLIB2_SPAN: &str = "zlib.stored2-final8.v1";
pub const PNG_IDAT_SPAN: &str = "png.idat-chunk16.v1";
pub const PNG_ZLIB_SPAN: &str = "png.zlib-idat-stored16.v1";
pub const PNG_ZLIB2_SPAN: &str = "png.zlib2-idat-stored16.v1";
pub const PNG_ZLIB_SPLIT_SPAN: &str = "png.zlib-split-idat-stored16.v1";
pub const PNG_ZLIB3_SPAN: &str = "png.zlib3-idat-stored16.v1";
pub const PNG_ZLIB4_SPAN: &str = "png.zlib4-idat-stored16.v1";
pub const PNG_IMAGE_ZLIB_SPAN: &str = "png.image-gray8-row-zlib-stored8.v1";
pub const PNG_IMAGE_FILTER1_ZLIB_SPAN: &str = "png.image-gray8-sub-row-zlib-stored8.v1";
pub const PNG_IMAGE_FILTER3_ZLIB_SPAN: &str = "png.image-gray8-avg-row-zlib-stored8.v1";
pub const PNG_IMAGE_FILTER2_ROWS2_ZLIB_SPAN: &str = "png.image-gray8-up-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_SUB_UP_ROWS2_ZLIB_SPAN: &str = "png.image-gray8-sub-up-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_SPAN: &str = "png.image-gray8-sub-avg-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_SPAN: &str =
    "png.image-gray8-up-paeth-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_SPAN: &str =
    "png.image-gray8-sub-paeth-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_UP_AVG_ROWS2_ZLIB_SPAN: &str = "png.image-gray8-up-avg-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_SPAN: &str =
    "png.image-gray8-avg-paeth-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_SPAN: &str = "png.image-gray8-avg-avg-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_SPAN: &str = "png.image-gray8-sub-sub-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_SPAN: &str =
    "png.image-gray8-paeth-paeth-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_UP_SUB_ROWS2_ZLIB_SPAN: &str = "png.image-gray8-up-sub-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_SPAN: &str = "png.image-gray8-avg-sub-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_AVG_UP_ROWS2_ZLIB_SPAN: &str = "png.image-gray8-avg-up-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_SPAN: &str =
    "png.image-gray8-paeth-sub-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_SPAN: &str =
    "png.image-gray8-paeth-up-rows2-zlib-stored8.v1";
pub const PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_SPAN: &str =
    "png.image-gray8-paeth-avg-rows2-zlib-stored8.v1";
pub const CRC32_OUTPUT_BYTES: usize = 4;
pub const CRC32_CHUNK_TYPE_BYTES: usize = 4;
pub const SUB4_BPP: usize = 4;
pub const PNG2_ROW_WIDTH: usize = 16;
pub const PNG2_OUTPUT_BYTES: usize = 2 * PNG2_ROW_WIDTH;
pub const ZLIB_STORED_OUTPUT_BYTES: usize = 17;
pub const ZLIB_STORED_MIN_LEN: usize = 11;
pub const ZLIB_STORED_MAX_LEN: usize = 27;
pub const ZLIB2_OUTPUT_BYTES: usize = 17;
pub const ZLIB2_FIRST_PAYLOAD_BYTES: usize = 8;
pub const ZLIB2_MIN_LEN: usize = 24;
pub const ZLIB2_MAX_LEN: usize = 32;
pub const PNG_IDAT_OUTPUT_BYTES: usize = 17;
pub const PNG_IDAT_MIN_LEN: usize = 12;
pub const PNG_IDAT_MAX_LEN: usize = 28;
pub const PNG_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_ZLIB_MIN_LEN: usize = 23;
pub const PNG_ZLIB_MAX_LEN: usize = 39;
pub const PNG_ZLIB2_OUTPUT_BYTES: usize = 17;
pub const PNG_ZLIB2_MIN_LEN: usize = 36;
pub const PNG_ZLIB2_MAX_LEN: usize = 44;
pub const PNG_ZLIB_SPLIT_OUTPUT_BYTES: usize = 17;
pub const PNG_ZLIB_SPLIT_MIN_LEN: usize = 36;
pub const PNG_ZLIB_SPLIT_MAX_LEN: usize = 51;
pub const PNG_ZLIB3_OUTPUT_BYTES: usize = 17;
pub const PNG_ZLIB3_MIN_LEN: usize = 47;
pub const PNG_ZLIB3_MAX_LEN: usize = 63;
pub const PNG_ZLIB4_OUTPUT_BYTES: usize = 17;
pub const PNG_ZLIB4_MIN_LEN: usize = 60;
pub const PNG_ZLIB4_MAX_LEN: usize = 64;
pub const PNG_IMAGE_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_ZLIB_MIN_LEN: usize = 58;
pub const PNG_IMAGE_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_FILTER1_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_FILTER1_ZLIB_MIN_LEN: usize = 58;
pub const PNG_IMAGE_FILTER1_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_FILTER3_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_FILTER3_ZLIB_MIN_LEN: usize = 58;
pub const PNG_IMAGE_FILTER3_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_FILTER2_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_FILTER2_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_FILTER2_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_SUB_UP_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_SUB_UP_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_SUB_UP_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_UP_AVG_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_UP_AVG_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_UP_AVG_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_UP_SUB_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_UP_SUB_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_UP_SUB_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_AVG_UP_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_AVG_UP_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_AVG_UP_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_OUTPUT_BYTES: usize = 17;
pub const PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_MIN_LEN: usize = 60;
pub const PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_MAX_LEN: usize = 64;
pub const UP_REQUIREMENTS: &str = "up.requirements.v1";
pub const UP_INIT: &str = "up.init.v1";
pub const UP_STEP: &str = "up.step.v1";
pub const UP_RESET: &str = "up.reset.v1";
pub const COMMIT: &str = "up.commit.v1";
pub const WASI_STDOUT: &str = "wasi.stdout-fd-write-2iov-errno-guard.v1";
pub const CAP: usize = 64;
pub const MAX_WIRE: usize = 32 * 1024 * 1024;
pub const FUEL: usize = 8192;

#[derive(Debug, Default, Copy, Clone, Eq, PartialEq)]
pub enum Stage {
    #[default]
    P0,
    P1,
    P1Stream,
    P2Parts,
    P2Stream,
    P3Sub,
    ZlibStored,
    PngIdat,
    PngZlib,
    WasiStdout,
    /// A user-declared package profile.  The interned name is the declared
    /// package identifier (for example `amber-byte-sum`); unlike the built-in
    /// stages, custom profiles carry all of their structure in package data
    /// rather than in the verifier.
    Custom(&'static str),
}

impl Serialize for Stage {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let name = match self {
            Self::P0 => "p0",
            Self::P1 => "p1",
            Self::P1Stream => "p1_stream",
            Self::P2Parts => "p2_parts",
            Self::P2Stream => "p2_stream",
            Self::P3Sub => "p3_sub",
            Self::ZlibStored => "zlib_stored",
            Self::PngIdat => "png_idat",
            Self::PngZlib => "png_zlib",
            Self::WasiStdout => "wasi_stdout",
            Self::Custom(name) => name,
        };
        serializer.serialize_str(name)
    }
}

impl<'de> Deserialize<'de> for Stage {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let name = String::deserialize(deserializer)?;
        Ok(match name.as_str() {
            "p0" => Self::P0,
            "p1" => Self::P1,
            "p1_stream" => Self::P1Stream,
            "p2_parts" => Self::P2Parts,
            "p2_stream" => Self::P2Stream,
            "p3_sub" => Self::P3Sub,
            "zlib_stored" => Self::ZlibStored,
            "png_idat" => Self::PngIdat,
            "png_zlib" => Self::PngZlib,
            "wasi_stdout" => Self::WasiStdout,
            _ => {
                // Unknown stage names in data files are user-declared package
                // profiles.  They carry their declared package name verbatim.
                require_package_name(&name).map_err(serde::de::Error::custom)?;
                Self::Custom(intern(&name))
            }
        })
    }
}

/// Validate a user-declared package identifier.  Package names follow the
/// built-in convention: lowercase ASCII words joined by hyphens.
pub fn require_package_name(name: &str) -> Answer<&str> {
    require(
        !name.is_empty()
            && name.len() <= 96
            && name
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
            && name.bytes().next().is_some_and(|b| b.is_ascii_lowercase()),
        format!("invalid custom package name {name:?}"),
    )?;
    Ok(name)
}

impl Stage {
    pub fn parse(name: &str) -> Answer<Self> {
        match name {
            "amber-p0" => Ok(Self::P0),
            "amber-p1" => Ok(Self::P1),
            "amber-p1-stream" => Ok(Self::P1Stream),
            "amber-p2-parts" => Ok(Self::P2Parts),
            "amber-p2-stream" => Ok(Self::P2Stream),
            "amber-p3-sub" => Ok(Self::P3Sub),
            "amber-zlib-stored" => Ok(Self::ZlibStored),
            "amber-png-idat" => Ok(Self::PngIdat),
            "amber-png-zlib" => Ok(Self::PngZlib),
            "amber-wasi-stdout" => Ok(Self::WasiStdout),
            _ => Err("unsupported package profile".into()),
        }
    }
    pub fn is_p0(&self) -> bool {
        *self == Self::P0
    }
    pub fn package(self) -> &'static str {
        match self {
            Self::P0 => "amber-p0",
            Self::P1 => "amber-p1",
            Self::P1Stream => "amber-p1-stream",
            Self::P2Parts => "amber-p2-parts",
            Self::P2Stream => "amber-p2-stream",
            Self::P3Sub => "amber-p3-sub",
            Self::ZlibStored => "amber-zlib-stored",
            Self::PngIdat => "amber-png-idat",
            Self::PngZlib => "amber-png-zlib",
            Self::WasiStdout => "amber-wasi-stdout",
            Self::Custom(name) => name,
        }
    }
    pub fn targets(self) -> &'static [Target] {
        match self {
            Self::WasiStdout => &[Target::Wasm],
            // Custom package targets are package data: the registered
            // declaration order is canonical.  Before registration the
            // package identity alone cannot answer, which is why parsing
            // validates its own declarations instead.
            Self::Custom(name) => crate::registry::package(name)
                .map(|package| {
                    let leaked: &'static [Target] = Box::leak(package.targets.into_boxed_slice());
                    leaked
                })
                .unwrap_or(&[]),
            _ => &[Target::Native, Target::Wasm],
        }
    }
    pub fn copy_contract(self) -> &'static str {
        match self {
            Self::P0 => COPY,
            Self::P1
            | Self::P1Stream
            | Self::P2Parts
            | Self::P2Stream
            | Self::P3Sub
            | Self::ZlibStored
            | Self::PngIdat
            | Self::PngZlib
            | Self::WasiStdout => COPY64,
            // Custom packages declare their own contract identifiers as data;
            // the built-in copy contracts are not part of their vocabulary.
            Self::Custom(_) => COPY64,
        }
    }
    pub fn capacity(self) -> usize {
        match self {
            Self::P0 => 8,
            Self::WasiStdout => 0,
            Self::P1
            | Self::P1Stream
            | Self::P2Parts
            | Self::P2Stream
            | Self::P3Sub
            | Self::ZlibStored
            | Self::PngIdat
            | Self::PngZlib => CAP,
            Self::Custom(_) => CAP,
        }
    }
    pub fn has_sse2(self) -> bool {
        matches!(self, Self::P2Parts | Self::P2Stream)
    }
    pub fn has_stream(self) -> bool {
        matches!(self, Self::P1Stream | Self::P2Stream)
    }
    pub fn has_up(self) -> bool {
        matches!(
            self,
            Self::P1 | Self::P1Stream | Self::P2Parts | Self::P2Stream
        )
    }
    pub fn roles(self, target: Target) -> Vec<Role> {
        if let Self::Custom(name) = self {
            // Custom package entries come entirely from registered package
            // data, in declaration order; there are no built-in
            // infrastructure entries unless a future migration stage
            // composes them explicitly.
            return match crate::registry::package(name) {
                Some(package) => package.roles(),
                None => Vec::new(),
            };
        }
        if self == Self::WasiStdout {
            return match target {
                Target::Wasm => vec![Role::WasiStart],
                Target::Native => Vec::new(),
            };
        }
        let mut roles = Vec::new();
        if target == Target::Native {
            roles.push(Role::Start);
        }
        roles.extend([Role::Add, Role::Copy]);
        if self.has_up() {
            roles.extend([Role::UpSpan, Role::UpCommit]);
        }
        if self == Self::ZlibStored {
            roles.extend([Role::ZlibStoredSpan, Role::Zlib2Span]);
        }
        if self == Self::PngIdat {
            roles.push(Role::PngIdatSpan);
        }
        if self == Self::PngZlib {
            roles.push(Role::PngZlibSpan);
            roles.push(Role::PngZlib2Span);
            roles.push(Role::PngZlibSplitSpan);
            roles.push(Role::PngZlib3Span);
            roles.push(Role::PngZlib4Span);
            roles.push(Role::PngImageZlibSpan);
            roles.push(Role::PngImageFilter1ZlibSpan);
            roles.push(Role::PngImageFilter3ZlibSpan);
            roles.push(Role::PngImageFilter2Rows2ZlibSpan);
            roles.push(Role::PngImageSubUpRows2ZlibSpan);
            roles.push(Role::PngImageSubAvgRows2ZlibSpan);
            roles.push(Role::PngImageUpPaethRows2ZlibSpan);
            roles.push(Role::PngImageSubPaethRows2ZlibSpan);
            roles.push(Role::PngImageUpAvgRows2ZlibSpan);
            roles.push(Role::PngImageAvgPaethRows2ZlibSpan);
            roles.push(Role::PngImageAvgAvgRows2ZlibSpan);
            roles.push(Role::PngImageSubSubRows2ZlibSpan);
            roles.push(Role::PngImagePaethPaethRows2ZlibSpan);
            roles.push(Role::PngImageUpSubRows2ZlibSpan);
            roles.push(Role::PngImageAvgSubRows2ZlibSpan);
            roles.push(Role::PngImageAvgUpRows2ZlibSpan);
            roles.push(Role::PngImagePaethSubRows2ZlibSpan);
            roles.push(Role::PngImagePaethUpRows2ZlibSpan);
            roles.push(Role::PngImagePaethAvgRows2ZlibSpan);
        }
        if self == Self::P3Sub {
            roles.extend([
                Role::SubSpan,
                Role::Sub4Span,
                Role::AvgSpan,
                Role::PaethSpan,
                Role::Crc32Span,
                Role::Avg4Span,
                Role::Paeth4Span,
                Role::Png2Span,
                Role::Crc32ChunkSpan,
            ]);
        }
        if self.has_stream() {
            roles.extend([
                Role::UpRequirements,
                Role::UpInit,
                Role::UpStep,
                Role::UpReset,
            ]);
        }
        roles
    }
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
pub enum Target {
    #[serde(rename = "x86-64-linux")]
    Native,
    #[serde(rename = "wasm32-core")]
    Wasm,
}

impl Target {
    pub const ALL: [Self; 2] = [Self::Native, Self::Wasm];
    pub fn parse(s: &str) -> Answer<Self> {
        match s {
            "x86-64-linux" => Ok(Self::Native),
            "wasm32-core" => Ok(Self::Wasm),
            _ => Err(format!("unsupported target {s}")),
        }
    }
    pub fn filename(self) -> &'static str {
        match self {
            Self::Native => "p0.elf",
            Self::Wasm => "p0.wasm",
        }
    }
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Ord, PartialOrd)]
pub enum Role {
    Start,
    Add,
    Copy,
    SubSpan,
    Sub4Span,
    AvgSpan,
    PaethSpan,
    Crc32Span,
    Avg4Span,
    Paeth4Span,
    Png2Span,
    Crc32ChunkSpan,
    ZlibStoredSpan,
    Zlib2Span,
    PngIdatSpan,
    PngZlibSpan,
    PngZlib2Span,
    PngZlibSplitSpan,
    PngZlib3Span,
    PngZlib4Span,
    PngImageZlibSpan,
    PngImageFilter1ZlibSpan,
    PngImageFilter3ZlibSpan,
    PngImageFilter2Rows2ZlibSpan,
    PngImageSubUpRows2ZlibSpan,
    PngImageSubAvgRows2ZlibSpan,
    PngImageUpPaethRows2ZlibSpan,
    PngImageSubPaethRows2ZlibSpan,
    PngImageUpAvgRows2ZlibSpan,
    PngImageAvgPaethRows2ZlibSpan,
    PngImageAvgAvgRows2ZlibSpan,
    PngImageSubSubRows2ZlibSpan,
    PngImagePaethPaethRows2ZlibSpan,
    PngImageUpSubRows2ZlibSpan,
    PngImageAvgSubRows2ZlibSpan,
    PngImageAvgUpRows2ZlibSpan,
    PngImagePaethSubRows2ZlibSpan,
    PngImagePaethUpRows2ZlibSpan,
    PngImagePaethAvgRows2ZlibSpan,
    UpSpan,
    UpCommit,
    UpRequirements,
    UpInit,
    UpStep,
    UpReset,
    WasiStart,
    /// A user-declared entry identity, interned from package data.  The name
    /// is the identity: serialization writes it verbatim and deserialization
    /// interns unknown names, so custom entries round-trip exactly like the
    /// built-in roles without any registry lookup at the format layer.
    Custom(&'static str),
}

impl Serialize for Role {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.name())
    }
}

impl<'de> Deserialize<'de> for Role {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let name = String::deserialize(deserializer)?;
        if let Ok(role) = Self::parse(&name) {
            return Ok(role);
        }
        // Unknown entry names in data files are user-declared custom entries.
        // Invalid identifier shapes are rejected so a malformed file cannot
        // smuggle confusing identities into diagnostics or artifact names.
        custom_identifier(&name).map_err(serde::de::Error::custom)?;
        Ok(Self::Custom(intern(&name)))
    }
}

impl Role {
    pub fn parse(s: &str) -> Answer<Self> {
        match s {
            "start" => Ok(Self::Start),
            "add" => Ok(Self::Add),
            "copy" => Ok(Self::Copy),
            "sub_span" => Ok(Self::SubSpan),
            "sub4_span" => Ok(Self::Sub4Span),
            "avg_span" => Ok(Self::AvgSpan),
            "paeth_span" => Ok(Self::PaethSpan),
            "avg4_span" => Ok(Self::Avg4Span),
            "paeth4_span" => Ok(Self::Paeth4Span),
            "png2_span" => Ok(Self::Png2Span),
            "crc32_span" => Ok(Self::Crc32Span),
            "crc32_chunk_span" => Ok(Self::Crc32ChunkSpan),
            "zlib_stored_span" => Ok(Self::ZlibStoredSpan),
            "zlib2_span" => Ok(Self::Zlib2Span),
            "png_idat_span" => Ok(Self::PngIdatSpan),
            "png_zlib_span" => Ok(Self::PngZlibSpan),
            "png_zlib2_span" => Ok(Self::PngZlib2Span),
            "png_zlib_split_span" => Ok(Self::PngZlibSplitSpan),
            "png_zlib3_span" => Ok(Self::PngZlib3Span),
            "png_zlib4_span" => Ok(Self::PngZlib4Span),
            "png_image_zlib_span" => Ok(Self::PngImageZlibSpan),
            "png_image_filter1_zlib_span" => Ok(Self::PngImageFilter1ZlibSpan),
            "png_image_filter3_zlib_span" => Ok(Self::PngImageFilter3ZlibSpan),
            "png_image_filter2_rows2_zlib_span" => Ok(Self::PngImageFilter2Rows2ZlibSpan),
            "png_image_sub_up_rows2_zlib_span" => Ok(Self::PngImageSubUpRows2ZlibSpan),
            "png_image_sub_avg_rows2_zlib_span" => Ok(Self::PngImageSubAvgRows2ZlibSpan),
            "png_image_up_paeth_rows2_zlib_span" => Ok(Self::PngImageUpPaethRows2ZlibSpan),
            "png_image_sub_paeth_rows2_zlib_span" => Ok(Self::PngImageSubPaethRows2ZlibSpan),
            "png_image_up_avg_rows2_zlib_span" => Ok(Self::PngImageUpAvgRows2ZlibSpan),
            "png_image_avg_paeth_rows2_zlib_span" => Ok(Self::PngImageAvgPaethRows2ZlibSpan),
            "png_image_avg_avg_rows2_zlib_span" => Ok(Self::PngImageAvgAvgRows2ZlibSpan),
            "png_image_sub_sub_rows2_zlib_span" => Ok(Self::PngImageSubSubRows2ZlibSpan),
            "png_image_paeth_paeth_rows2_zlib_span" => Ok(Self::PngImagePaethPaethRows2ZlibSpan),
            "png_image_up_sub_rows2_zlib_span" => Ok(Self::PngImageUpSubRows2ZlibSpan),
            "png_image_avg_sub_rows2_zlib_span" => Ok(Self::PngImageAvgSubRows2ZlibSpan),
            "png_image_avg_up_rows2_zlib_span" => Ok(Self::PngImageAvgUpRows2ZlibSpan),
            "png_image_paeth_sub_rows2_zlib_span" => Ok(Self::PngImagePaethSubRows2ZlibSpan),
            "png_image_paeth_up_rows2_zlib_span" => Ok(Self::PngImagePaethUpRows2ZlibSpan),
            "png_image_paeth_avg_rows2_zlib_span" => Ok(Self::PngImagePaethAvgRows2ZlibSpan),
            "up_span" => Ok(Self::UpSpan),
            "up_requirements" => Ok(Self::UpRequirements),
            "up_init" => Ok(Self::UpInit),
            "up_step" => Ok(Self::UpStep),
            "up_reset" => Ok(Self::UpReset),
            "up_commit" => Ok(Self::UpCommit),
            "wasi_start" => Ok(Self::WasiStart),
            _ => Err(format!("unknown entry role {s}")),
        }
    }
    pub fn contract(self, stage: Stage) -> Option<&'static str> {
        match self {
            Self::Start => None,
            Self::Add => Some(ADD),
            Self::Copy => Some(stage.copy_contract()),
            Self::SubSpan => Some(SUB_SPAN),
            Self::Sub4Span => Some(SUB4_SPAN),
            Self::AvgSpan => Some(AVG_SPAN),
            Self::PaethSpan => Some(PAETH_SPAN),
            Self::Avg4Span => Some(AVG4_SPAN),
            Self::Paeth4Span => Some(PAETH4_SPAN),
            Self::Png2Span => Some(PNG2_SPAN),
            Self::Crc32Span => Some(CRC32_SPAN),
            Self::Crc32ChunkSpan => Some(CRC32_CHUNK_SPAN),
            Self::ZlibStoredSpan => Some(ZLIB_STORED_SPAN),
            Self::Zlib2Span => Some(ZLIB2_SPAN),
            Self::PngIdatSpan => Some(PNG_IDAT_SPAN),
            Self::PngZlibSpan => Some(PNG_ZLIB_SPAN),
            Self::PngZlib2Span => Some(PNG_ZLIB2_SPAN),
            Self::PngZlibSplitSpan => Some(PNG_ZLIB_SPLIT_SPAN),
            Self::PngZlib3Span => Some(PNG_ZLIB3_SPAN),
            Self::PngZlib4Span => Some(PNG_ZLIB4_SPAN),
            Self::PngImageZlibSpan => Some(PNG_IMAGE_ZLIB_SPAN),
            Self::PngImageFilter1ZlibSpan => Some(PNG_IMAGE_FILTER1_ZLIB_SPAN),
            Self::PngImageFilter3ZlibSpan => Some(PNG_IMAGE_FILTER3_ZLIB_SPAN),
            Self::PngImageFilter2Rows2ZlibSpan => Some(PNG_IMAGE_FILTER2_ROWS2_ZLIB_SPAN),
            Self::PngImageSubUpRows2ZlibSpan => Some(PNG_IMAGE_SUB_UP_ROWS2_ZLIB_SPAN),
            Self::PngImageSubAvgRows2ZlibSpan => Some(PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_SPAN),
            Self::PngImageUpPaethRows2ZlibSpan => Some(PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_SPAN),
            Self::PngImageSubPaethRows2ZlibSpan => Some(PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_SPAN),
            Self::PngImageUpAvgRows2ZlibSpan => Some(PNG_IMAGE_UP_AVG_ROWS2_ZLIB_SPAN),
            Self::PngImageAvgPaethRows2ZlibSpan => Some(PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_SPAN),
            Self::PngImageAvgAvgRows2ZlibSpan => Some(PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_SPAN),
            Self::PngImageSubSubRows2ZlibSpan => Some(PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_SPAN),
            Self::PngImagePaethPaethRows2ZlibSpan => Some(PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_SPAN),
            Self::PngImageUpSubRows2ZlibSpan => Some(PNG_IMAGE_UP_SUB_ROWS2_ZLIB_SPAN),
            Self::PngImageAvgSubRows2ZlibSpan => Some(PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_SPAN),
            Self::PngImageAvgUpRows2ZlibSpan => Some(PNG_IMAGE_AVG_UP_ROWS2_ZLIB_SPAN),
            Self::PngImagePaethSubRows2ZlibSpan => Some(PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_SPAN),
            Self::PngImagePaethUpRows2ZlibSpan => Some(PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_SPAN),
            Self::PngImagePaethAvgRows2ZlibSpan => Some(PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_SPAN),
            Self::UpSpan => Some(SPAN),
            Self::UpRequirements => Some(UP_REQUIREMENTS),
            Self::UpInit => Some(UP_INIT),
            Self::UpStep => Some(UP_STEP),
            Self::UpReset => Some(UP_RESET),
            Self::UpCommit => Some(COMMIT),
            Self::WasiStart => Some(WASI_STDOUT),
            // Custom entries carry their contract identifier in the package
            // data registered from the approved contract set (audit) or the
            // package source (build).
            Self::Custom(name) => crate::registry::entry(name).map(|entry| entry.contract),
        }
    }
    pub fn is_stream(self) -> bool {
        matches!(
            self,
            Self::UpRequirements | Self::UpInit | Self::UpStep | Self::UpReset
        )
    }

    pub fn is_png_average(self) -> bool {
        matches!(self, Self::AvgSpan | Self::Avg4Span)
    }

    pub fn is_png_paeth(self) -> bool {
        matches!(self, Self::PaethSpan | Self::Paeth4Span)
    }

    pub fn is_png_nonlinear(self) -> bool {
        self.is_png_average() || self.is_png_paeth()
    }

    pub fn is_png_bpp4(self) -> bool {
        matches!(self, Self::Avg4Span | Self::Paeth4Span)
    }

    pub fn is_crc32(self) -> bool {
        matches!(self, Self::Crc32Span | Self::Crc32ChunkSpan)
    }

    pub fn is_zlib_stored(self) -> bool {
        matches!(self, Self::ZlibStoredSpan | Self::Zlib2Span)
    }

    pub fn is_png_idat(self) -> bool {
        self == Self::PngIdatSpan
    }

    pub fn is_png_zlib(self) -> bool {
        self == Self::PngZlibSpan
    }

    pub fn is_png_zlib2(self) -> bool {
        self == Self::PngZlib2Span
    }

    pub fn is_png_zlib_split(self) -> bool {
        self == Self::PngZlibSplitSpan
    }

    pub fn is_png_zlib3(self) -> bool {
        self == Self::PngZlib3Span
    }

    pub fn is_png_zlib4(self) -> bool {
        self == Self::PngZlib4Span
    }

    pub fn is_png_image_zlib(self) -> bool {
        self == Self::PngImageZlibSpan
    }

    pub fn is_png_image_filter1_zlib(self) -> bool {
        self == Self::PngImageFilter1ZlibSpan
    }

    pub fn is_png_image_filter3_zlib(self) -> bool {
        self == Self::PngImageFilter3ZlibSpan
    }

    pub fn is_png_image_filter2_rows2_zlib(self) -> bool {
        self == Self::PngImageFilter2Rows2ZlibSpan
    }

    pub fn is_png_image_sub_up_rows2_zlib(self) -> bool {
        self == Self::PngImageSubUpRows2ZlibSpan
    }

    pub fn is_png_image_sub_avg_rows2_zlib(self) -> bool {
        self == Self::PngImageSubAvgRows2ZlibSpan
    }

    pub fn is_png_image_up_paeth_rows2_zlib(self) -> bool {
        self == Self::PngImageUpPaethRows2ZlibSpan
    }

    pub fn is_png_image_sub_paeth_rows2_zlib(self) -> bool {
        self == Self::PngImageSubPaethRows2ZlibSpan
    }

    pub fn is_png_image_up_avg_rows2_zlib(self) -> bool {
        self == Self::PngImageUpAvgRows2ZlibSpan
    }

    pub fn is_png_image_avg_paeth_rows2_zlib(self) -> bool {
        self == Self::PngImageAvgPaethRows2ZlibSpan
    }

    pub fn is_png_image_avg_avg_rows2_zlib(self) -> bool {
        self == Self::PngImageAvgAvgRows2ZlibSpan
    }

    pub fn is_png_image_sub_sub_rows2_zlib(self) -> bool {
        self == Self::PngImageSubSubRows2ZlibSpan
    }

    pub fn is_png_image_paeth_paeth_rows2_zlib(self) -> bool {
        self == Self::PngImagePaethPaethRows2ZlibSpan
    }

    pub fn is_png_image_up_sub_rows2_zlib(self) -> bool {
        self == Self::PngImageUpSubRows2ZlibSpan
    }

    pub fn is_png_image_avg_sub_rows2_zlib(self) -> bool {
        self == Self::PngImageAvgSubRows2ZlibSpan
    }

    pub fn is_png_image_avg_up_rows2_zlib(self) -> bool {
        self == Self::PngImageAvgUpRows2ZlibSpan
    }

    pub fn is_png_image_paeth_sub_rows2_zlib(self) -> bool {
        self == Self::PngImagePaethSubRows2ZlibSpan
    }

    pub fn is_png_image_paeth_up_rows2_zlib(self) -> bool {
        self == Self::PngImagePaethUpRows2ZlibSpan
    }

    pub fn is_png_image_paeth_avg_rows2_zlib(self) -> bool {
        self == Self::PngImagePaethAvgRows2ZlibSpan
    }

    pub fn uses_compact_png_crc(self) -> bool {
        self.is_png_zlib4()
            || self.is_png_image_zlib()
            || self.is_png_image_filter1_zlib()
            || self.is_png_image_filter3_zlib()
            || self.is_png_image_filter2_rows2_zlib()
            || self.is_png_image_sub_up_rows2_zlib()
            || self.is_png_image_sub_avg_rows2_zlib()
            || self.is_png_image_up_paeth_rows2_zlib()
            || self.is_png_image_sub_paeth_rows2_zlib()
            || self.is_png_image_up_avg_rows2_zlib()
            || self.is_png_image_avg_paeth_rows2_zlib()
            || self.is_png_image_avg_avg_rows2_zlib()
            || self.is_png_image_sub_sub_rows2_zlib()
            || self.is_png_image_paeth_paeth_rows2_zlib()
            || self.is_png_image_up_sub_rows2_zlib()
            || self.is_png_image_avg_sub_rows2_zlib()
            || self.is_png_image_avg_up_rows2_zlib()
            || self.is_png_image_paeth_sub_rows2_zlib()
            || self.is_png_image_paeth_up_rows2_zlib()
            || self.is_png_image_paeth_avg_rows2_zlib()
    }

    pub fn is_png_zlib_family(self) -> bool {
        self.is_png_zlib()
            || self.is_png_zlib2()
            || self.is_png_zlib_split()
            || self.is_png_zlib3()
            || self.is_png_zlib4()
            || self.is_png_image_zlib()
            || self.is_png_image_filter1_zlib()
            || self.is_png_image_filter3_zlib()
            || self.is_png_image_filter2_rows2_zlib()
            || self.is_png_image_sub_up_rows2_zlib()
            || self.is_png_image_sub_avg_rows2_zlib()
            || self.is_png_image_up_paeth_rows2_zlib()
            || self.is_png_image_sub_paeth_rows2_zlib()
            || self.is_png_image_up_avg_rows2_zlib()
            || self.is_png_image_avg_paeth_rows2_zlib()
            || self.is_png_image_avg_avg_rows2_zlib()
            || self.is_png_image_sub_sub_rows2_zlib()
            || self.is_png_image_paeth_paeth_rows2_zlib()
            || self.is_png_image_up_sub_rows2_zlib()
            || self.is_png_image_avg_sub_rows2_zlib()
            || self.is_png_image_avg_up_rows2_zlib()
            || self.is_png_image_paeth_sub_rows2_zlib()
            || self.is_png_image_paeth_up_rows2_zlib()
            || self.is_png_image_paeth_avg_rows2_zlib()
    }

    /// Roles whose byte arithmetic is represented in the nonlinear width-32
    /// bitvector fragment before explicit byte truncation.
    pub fn uses_nonlinear_bv(self) -> bool {
        // Custom entries execute through the exact bitvector models whenever
        // their decoded instructions call for them: instruction declarations
        // already bound what the artifact may contain at decode time, so the
        // exact semantics need no additional role-level scoping here.
        self.is_png_nonlinear()
            || self.is_zlib_stored()
            || self.is_png_idat()
            || self.is_png_zlib_family()
            || matches!(self, Self::Custom(_))
    }
    pub fn name(self) -> &'static str {
        match self {
            Self::Start => "start",
            Self::Add => "add",
            Self::Copy => "copy",
            Self::SubSpan => "sub_span",
            Self::Sub4Span => "sub4_span",
            Self::AvgSpan => "avg_span",
            Self::PaethSpan => "paeth_span",
            Self::Avg4Span => "avg4_span",
            Self::Paeth4Span => "paeth4_span",
            Self::Png2Span => "png2_span",
            Self::Crc32Span => "crc32_span",
            Self::Crc32ChunkSpan => "crc32_chunk_span",
            Self::ZlibStoredSpan => "zlib_stored_span",
            Self::Zlib2Span => "zlib2_span",
            Self::PngIdatSpan => "png_idat_span",
            Self::PngZlibSpan => "png_zlib_span",
            Self::PngZlib2Span => "png_zlib2_span",
            Self::PngZlibSplitSpan => "png_zlib_split_span",
            Self::PngZlib3Span => "png_zlib3_span",
            Self::PngZlib4Span => "png_zlib4_span",
            Self::PngImageZlibSpan => "png_image_zlib_span",
            Self::PngImageFilter1ZlibSpan => "png_image_filter1_zlib_span",
            Self::PngImageFilter3ZlibSpan => "png_image_filter3_zlib_span",
            Self::PngImageFilter2Rows2ZlibSpan => "png_image_filter2_rows2_zlib_span",
            Self::PngImageSubUpRows2ZlibSpan => "png_image_sub_up_rows2_zlib_span",
            Self::PngImageSubAvgRows2ZlibSpan => "png_image_sub_avg_rows2_zlib_span",
            Self::PngImageUpPaethRows2ZlibSpan => "png_image_up_paeth_rows2_zlib_span",
            Self::PngImageSubPaethRows2ZlibSpan => "png_image_sub_paeth_rows2_zlib_span",
            Self::PngImageUpAvgRows2ZlibSpan => "png_image_up_avg_rows2_zlib_span",
            Self::PngImageAvgPaethRows2ZlibSpan => "png_image_avg_paeth_rows2_zlib_span",
            Self::PngImageAvgAvgRows2ZlibSpan => "png_image_avg_avg_rows2_zlib_span",
            Self::PngImageSubSubRows2ZlibSpan => "png_image_sub_sub_rows2_zlib_span",
            Self::PngImagePaethPaethRows2ZlibSpan => "png_image_paeth_paeth_rows2_zlib_span",
            Self::PngImageUpSubRows2ZlibSpan => "png_image_up_sub_rows2_zlib_span",
            Self::PngImageAvgSubRows2ZlibSpan => "png_image_avg_sub_rows2_zlib_span",
            Self::PngImageAvgUpRows2ZlibSpan => "png_image_avg_up_rows2_zlib_span",
            Self::PngImagePaethSubRows2ZlibSpan => "png_image_paeth_sub_rows2_zlib_span",
            Self::PngImagePaethUpRows2ZlibSpan => "png_image_paeth_up_rows2_zlib_span",
            Self::PngImagePaethAvgRows2ZlibSpan => "png_image_paeth_avg_rows2_zlib_span",
            Self::UpSpan => "up_span",
            Self::UpRequirements => "up_requirements",
            Self::UpInit => "up_init",
            Self::UpStep => "up_step",
            Self::UpReset => "up_reset",
            Self::UpCommit => "up_commit",
            Self::WasiStart => "wasi_start",
            Self::Custom(name) => name,
        }
    }
}

pub fn machine_profiles(stage: Stage) -> Vec<(Target, &'static str, &'static str, &'static str)> {
    match stage {
        Stage::P0 => vec![
            (
                Target::Native,
                "amd64-p0-v1",
                "sysv-amd64-linux-entry-v1",
                "elf64-fixed-rx-v1",
            ),
            (
                Target::Wasm,
                "wasm-core-p0-v1",
                "wasm32-p0-signatures-v1",
                "wasm-module-p0-v1",
            ),
        ],
        Stage::P1 => vec![
            (
                Target::Native,
                "amd64-p1-parts-v1",
                "sysv-amd64-linux-entry-v1",
                "elf64-fixed-rx-v1",
            ),
            (
                Target::Wasm,
                "wasm-core-p1-parts-v1",
                "wasm32-p1-parts-signatures-v1",
                "wasm-module-p1-parts-v1",
            ),
        ],
        Stage::P2Parts => vec![
            (
                Target::Native,
                "amd64-sse2-p2-parts-v1",
                "sysv-amd64-linux-entry-v1",
                "elf64-fixed-rx-v1",
            ),
            (
                Target::Wasm,
                "wasm-core-p1-parts-v1",
                "wasm32-p1-parts-signatures-v1",
                "wasm-module-p1-parts-v1",
            ),
        ],
        Stage::P2Stream => vec![
            (
                Target::Native,
                "amd64-sse2-p2-stream-v1",
                "sysv-amd64-linux-entry-v1",
                "elf64-fixed-rx-v1",
            ),
            (
                Target::Wasm,
                "wasm-core-p1-stream-v1",
                "wasm32-p1-stream-signatures-v1",
                "wasm-module-p1-stream-v1",
            ),
        ],
        Stage::P1Stream => vec![
            (
                Target::Native,
                "amd64-p1-stream-v1",
                "sysv-amd64-linux-entry-v1",
                "elf64-fixed-rx-v1",
            ),
            (
                Target::Wasm,
                "wasm-core-p1-stream-v1",
                "wasm32-p1-stream-signatures-v1",
                "wasm-module-p1-stream-v1",
            ),
        ],
        Stage::P3Sub => vec![
            (
                Target::Native,
                "amd64-p3-sub-v9",
                "sysv-amd64-linux-entry-v1",
                "elf64-fixed-rx-v1",
            ),
            (
                Target::Wasm,
                "wasm-core-p3-sub-v9",
                "wasm32-p3-sub-signatures-v9",
                "wasm-module-p3-sub-v9",
            ),
        ],
        Stage::ZlibStored => vec![
            (
                Target::Native,
                "amd64-zlib-stored-v2",
                "sysv-amd64-linux-entry-v1",
                "elf64-fixed-rx-v1",
            ),
            (
                Target::Wasm,
                "wasm-core-zlib-stored-v2",
                "wasm32-zlib-stored-signatures-v2",
                "wasm-module-zlib-stored-v2",
            ),
        ],
        Stage::PngIdat => vec![
            (
                Target::Native,
                "amd64-png-idat-v1",
                "sysv-amd64-linux-entry-v1",
                "elf64-fixed-rx-v1",
            ),
            (
                Target::Wasm,
                "wasm-core-png-idat-v1",
                "wasm32-png-idat-signatures-v1",
                "wasm-module-png-idat-v1",
            ),
        ],
        Stage::PngZlib => vec![
            (
                Target::Native,
                "amd64-png-zlib-v19",
                "sysv-amd64-linux-entry-v1",
                "elf64-fixed-rx-v1",
            ),
            (
                Target::Wasm,
                "wasm-core-png-zlib-v19",
                "wasm32-png-zlib-signatures-v19",
                "wasm-module-png-zlib-v19",
            ),
        ],
        Stage::WasiStdout => vec![(
            Target::Wasm,
            "wasm-core-wasi-2iov-errno-guard-v1",
            "wasi-preview1-fd-write-2iov-errno-guard-v1",
            "wasm-module-wasi-2iov-errno-guard-v1",
        )],
        Stage::Custom(_) => vec![
            (
                Target::Native,
                "amd64-custom-v1",
                "sysv-amd64-linux-entry-v1",
                "elf64-fixed-rx-v1",
            ),
            (
                Target::Wasm,
                "wasm-core-custom-v1",
                "wasm32-custom-signatures-v1",
                "wasm-module-custom-v1",
            ),
        ],
    }
}

pub fn require(ok: bool, message: impl Into<String>) -> Answer<()> {
    if ok { Ok(()) } else { Err(message.into()) }
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub fn digest(bytes: &[u8]) -> String {
    hex(&Sha256::digest(bytes))
}

pub fn read(path: &Path) -> Answer<Vec<u8>> {
    let max = MAX_WIRE as u64;
    let metadata = fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    require(
        metadata.is_file() && metadata.len() <= max,
        format!("invalid file {}", path.display()),
    )?;
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    require(bytes.len() as u64 <= max, "file exceeds size limit")?;
    Ok(bytes)
}

pub fn parse_json<T: serde::de::DeserializeOwned>(bytes: &[u8]) -> Answer<T> {
    serde_json::from_slice(bytes).map_err(|e| e.to_string())
}

pub fn write_json<T: Serialize>(path: &Path, value: &T) -> Answer<()> {
    let mut bytes = serde_json::to_vec_pretty(value).map_err(|e| e.to_string())?;
    bytes.push(b'\n');
    fs::write(path, bytes).map_err(|e| format!("{}: {e}", path.display()))
}

pub fn write_secret_json<T: Serialize>(path: &Path, value: &T) -> Answer<()> {
    // Secret key material must never exist with permissions wider than the
    // owner's, not even transiently between creation and a later chmod.
    // Create the file with its final restrictive permissions atomically and
    // refuse to replace an existing key: overwriting key material is a
    // deliberate separate operation.
    let mut bytes = serde_json::to_vec_pretty(value).map_err(|e| e.to_string())?;
    bytes.push(b'\n');
    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = options.open(path).map_err(|e| {
        if e.kind() == std::io::ErrorKind::AlreadyExists {
            format!(
                "{}: secret key already exists; remove it explicitly to rotate",
                path.display()
            )
        } else {
            format!("{}: {e}", path.display())
        }
    })?;
    use std::io::Write;
    file.write_all(&bytes)
        .map_err(|e| format!("{}: {e}", path.display()))
}
