use serde::{Deserialize, Serialize};

pub const IMPORT_MODULE: &str = "wasi_snapshot_preview1";
pub const IMPORT_FIELD: &str = "fd_write";
pub const HOST_EFFECT: &str = "wasi_preview1.fd_write.stdout";
pub const PAYLOAD: &[u8; 11] = b"amber-wasi\n";
pub const DATA_IMAGE: [u8; 27] = [
    0x10, 0x00, 0x00, 0x00, // ciovec.buf = 16
    0x0b, 0x00, 0x00, 0x00, // ciovec.buf_len = 11
    0x00, 0x00, 0x00, 0x00, // nwritten scratch
    0x00, 0x00, 0x00, 0x00, // padding
    b'a', b'm', b'b', b'e', b'r', b'-', b'w', b'a', b's', b'i', b'\n',
];

pub const PREMISES: [&str; 4] = [
    "wasi-preview1-fd_write-scalar-abi-i32-i32-i32-i32-to-i32",
    "wasi-one-page-memory-image-data0-26-ciovec0-buf16-len11-nwritten8-zero12-15-payload16-amber-wasi-newline-zero27-65535-le",
    "no-external-memory-mutation-before-_start",
    "host-writes-at-most-u32le-nwritten-cell-8-for-this-call",
];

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
            iovs_len: 1,
            nwritten: 8,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_memory_image_has_the_exact_wasi_layout() {
        assert_eq!(&DATA_IMAGE[0..4], &16u32.to_le_bytes());
        assert_eq!(&DATA_IMAGE[4..8], &11u32.to_le_bytes());
        assert_eq!(&DATA_IMAGE[8..16], &[0; 8]);
        assert_eq!(&DATA_IMAGE[16..], PAYLOAD);
        assert_eq!(DATA_IMAGE.len(), 0x1b);
    }
}
