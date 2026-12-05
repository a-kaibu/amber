use serde::{Deserialize, Serialize};

pub const IMPORT_MODULE: &str = "wasi_snapshot_preview1";
pub const IMPORT_FIELD: &str = "fd_write";
pub const HOST_EFFECT: &str = "wasi_preview1.fd_write.stdout";
pub const PAYLOAD: &[u8; 11] = b"amber-wasi\x0a";
pub const DATA_IMAGE: [u8; 35] = [
    0x18, 0x00, 0x00, 0x00, // ciovec[0].buf = 24
    0x06, 0x00, 0x00, 0x00, // ciovec[0].buf_len = 6
    0x1e, 0x00, 0x00, 0x00, // ciovec[1].buf = 30
    0x05, 0x00, 0x00, 0x00, // ciovec[1].buf_len = 5
    0x00, 0x00, 0x00, 0x00, // nwritten scratch
    0x00, 0x00, 0x00, 0x00, // padding
    b'a', b'm', b'b', b'e', b'r', b'-', b'w', b'a', b's', b'i', 0x0a,
];

pub const PREMISES: [&str; 6] = [
    "wasi-preview1-fd_write-scalar-abi-i32-i32-i32-i32-to-i32",
    "wasi-preview1-fd_write-errno-result-zero-extended-valid-tag-0-to-76",
    "wasi-one-page-memory-image-data0-34-ciovec0-buf24-len6-ciovec1-buf30-len5-nwritten16-zero20-23-payload24-amber-wasi-newline-zero35-65535-le",
    "no-external-memory-mutation-before-_start",
    "host-memory-writes-at-most-u32le-nwritten-cell-16-for-this-call",
    "fd_write-returns-once-without-guest-reentrancy",
];

/// A WASI Preview1 errno tag in the closed valid range. The host ABI passes it
/// zero-extended in the i32 result of fd_write. Keeping the range in the wire
/// type makes malformed model inputs, replay records and evidence fail closed.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Errno(u8);

impl Errno {
    pub const ZERO: Self = Self(0);
    pub const MAX: u8 = 76;

    pub fn new(value: u32) -> Option<Self> {
        u8::try_from(value)
            .ok()
            .filter(|value| *value <= Self::MAX)
            .map(Self)
    }

    pub fn get(self) -> u8 {
        self.0
    }

    pub fn all() -> impl Iterator<Item = Self> {
        (0..=Self::MAX).map(Self)
    }
}

impl Serialize for Errno {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_u8(self.0)
    }
}

impl<'de> Deserialize<'de> for Errno {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let value = u32::deserialize(deserializer)?;
        Self::new(value)
            .ok_or_else(|| serde::de::Error::custom("WASI Preview1 errno tag must be in 0..=76"))
    }
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Termination {
    Return,
    Trap,
}

/// Explicit whole-command WASI outcome: host import events in execution order
/// followed by the observable termination kind. The numeric nwritten cell is
/// deliberately not part of this outcome.
#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WasiOutcome {
    pub host_events: Vec<HostEvent>,
    pub termination: Termination,
}

impl WasiOutcome {
    pub fn expected_fixed_stdout(errno: Errno) -> Self {
        Self {
            host_events: vec![HostEvent::fixed_stdout_request()],
            termination: if errno == Errno::ZERO {
                Termination::Return
            } else {
                Termination::Trap
            },
        }
    }
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum HostImport {
    FdWrite,
}

#[derive(Debug, Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "event", deny_unknown_fields)]
pub enum HostEvent {
    WasiFdWrite {
        fd: u32,
        iovs: u32,
        iovs_len: u32,
        nwritten: u32,
    },
}

impl HostEvent {
    pub fn fixed_stdout_request() -> Self {
        Self::WasiFdWrite {
            fd: 1,
            iovs: 0,
            iovs_len: 2,
            nwritten: 16,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn fixed_memory_image_has_the_exact_wasi_layout() {
        assert_eq!(&DATA_IMAGE[0..4], &24u32.to_le_bytes());
        assert_eq!(&DATA_IMAGE[4..8], &6u32.to_le_bytes());
        assert_eq!(&DATA_IMAGE[8..12], &30u32.to_le_bytes());
        assert_eq!(&DATA_IMAGE[12..16], &5u32.to_le_bytes());
        assert_eq!(&DATA_IMAGE[16..24], &[0; 8]);
        assert_eq!(&DATA_IMAGE[24..], PAYLOAD);
        assert_eq!(DATA_IMAGE.len(), 0x23);
    }

    #[test]
    fn errno_wire_type_is_the_closed_preview1_range() {
        assert_eq!(Errno::all().count(), 77);
        assert_eq!(Errno::all().next(), Some(Errno::ZERO));
        assert_eq!(Errno::all().last().map(Errno::get), Some(76));
        assert_eq!(serde_json::to_value(Errno::ZERO).unwrap(), json!(0));
        assert_eq!(
            serde_json::from_value::<Errno>(json!(76)).unwrap().get(),
            76
        );
        for value in [json!(77), json!(4_294_967_295_u32), json!(-1)] {
            assert!(serde_json::from_value::<Errno>(value).is_err());
        }
    }

    #[test]
    fn expected_outcome_is_fixed_event_then_errno_guard_termination() {
        let success = WasiOutcome::expected_fixed_stdout(Errno::ZERO);
        assert_eq!(success.host_events, [HostEvent::fixed_stdout_request()]);
        assert_eq!(success.termination, Termination::Return);
        let failure = WasiOutcome::expected_fixed_stdout(Errno::new(1).unwrap());
        assert_eq!(failure.host_events, success.host_events);
        assert_eq!(failure.termination, Termination::Trap);
        assert_eq!(
            serde_json::to_value(failure).unwrap()["termination"],
            json!("trap")
        );
    }
}
