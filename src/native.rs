use crate::{
    common::*,
    metrics::{BuildTiming, Span},
    native_stream::INSTRUCTIONS as STREAM_INSTRUCTIONS,
    source::{self, Line, Package},
};
use std::collections::BTreeMap;

pub const TEXT: usize = 120;
const BASE: u64 = 0x400000;
pub const VECTOR_BYTES: u64 = 16;

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum Reg {
    A,
    D,
    S,
    N,
    C,
    R8,
    R9,
    R10,
    R11,
    B,
    R12,
    R13,
    R14,
    R15,
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum CmovCondition {
    Sign,
    AboveEqual,
    Nonzero,
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum Branch {
    Zero,
    Nonzero,
    Above,
    AboveEqual,
    Below,
    Always,
}

impl Branch {
    fn encoding(self) -> &'static [u8] {
        match self {
            Self::Zero => &[0x0f, 0x84],
            Self::Nonzero => &[0x0f, 0x85],
            Self::Above => &[0x0f, 0x87],
            Self::AboveEqual => &[0x0f, 0x83],
            Self::Below => &[0x0f, 0x82],
            Self::Always => &[0xe9],
        }
    }
}

const STREAM_BRANCHES: &[(&str, Branch)] = &[
    ("jz near ", Branch::Zero),
    ("jnz near ", Branch::Nonzero),
    ("ja near ", Branch::Above),
    ("jb near ", Branch::Below),
    ("jmp near ", Branch::Always),
];

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum Op {
    Mov(Reg, Reg),
    Imm(Reg, u64),
    Add,
    Sub,
    Test(Reg),
    Inc32(Reg),
    Inc64(Reg),
    Dec32(Reg),
    Dec64(Reg),
    Load,
    LoadPreviousA,
    LoadInputR8,
    LoadOutputR8,
    Store,
    StoreDisp(u8),
    AddByte,
    Add32(Reg, Reg),
    Add64(Reg, Reg),
    Sub64(Reg, Reg),
    Sub32(Reg, Reg),
    Mov32(Reg, Reg),
    Cmp32(Reg, Reg),
    Test32(Reg),
    Cmov32(CmovCondition, Reg, Reg),
    LoadByte {
        to: Reg,
        base: Reg,
        displacement: i32,
    },
    And32Imm(Reg, u32),
    Neg32(Reg),
    Shr32(Reg, u8),
    Shr64(Reg, u8),
    Xor32(Reg, Reg),
    Not32(Reg),
    Push(Reg),
    Pop(Reg),
    Jump(bool, usize),
    NearJump(Branch, usize),
    VectorCompare,
    VectorJump {
        below: bool,
        to: usize,
    },
    VectorLoad {
        bank: usize,
        base: Reg,
    },
    VectorStore,
    VectorAdd {
        subtract: bool,
    },
    VectorAdvance(Reg),
    Stream(&'static str),
    Call(usize),
    Ret,
    Syscall,
    Nop,
}

impl Op {
    /// Register this instruction writes, if any.  Used by the SysV custom
    /// entry ABI check: callee-saved registers must survive the entry
    /// unchanged, and since the vocabulary has no save/restore sequence any
    /// write to one is necessarily a clobber.
    #[cfg(test)]
    pub(crate) fn write_target(&self) -> Option<Reg> {
        match *self {
            Op::Mov(to, _)
            | Op::Imm(to, _)
            | Op::Inc32(to)
            | Op::Inc64(to)
            | Op::Dec32(to)
            | Op::Dec64(to)
            | Op::Add32(to, _)
            | Op::Add64(to, _)
            | Op::Sub64(to, _)
            | Op::Sub32(to, _)
            | Op::Mov32(to, _)
            | Op::Cmov32(_, to, _)
            | Op::And32Imm(to, _)
            | Op::Neg32(to)
            | Op::Shr32(to, _)
            | Op::Shr64(to, _)
            | Op::Xor32(to, _)
            | Op::Not32(to)
            | Op::Pop(to)
            | Op::VectorAdvance(to) => Some(to),
            Op::LoadByte { to, .. } => Some(to),
            // Implicit-width forms write fixed caller-saved registers.
            Op::Add | Op::Sub | Op::AddByte | Op::Load | Op::LoadPreviousA => None,
            Op::LoadInputR8 | Op::LoadOutputR8 => None,
            // Non-writing operations: comparisons, stores, branches, calls.
            Op::Test(_) | Op::Cmp32(..) | Op::Test32(_) | Op::Store | Op::StoreDisp(_) => None,
            Op::Push(_) | Op::Jump(..) | Op::NearJump(..) | Op::VectorCompare => None,
            Op::VectorJump { .. } | Op::VectorLoad { .. } | Op::VectorStore => None,
            Op::VectorAdd { .. }
            | Op::Stream(_)
            | Op::Call(_)
            | Op::Ret
            | Op::Syscall
            | Op::Nop => None,
        }
    }

    /// Callee-saved registers in the SysV AMD64 ABI the machine models.
    #[cfg(test)]
    pub(crate) fn clobbers_callee_saved(&self) -> bool {
        matches!(
            self.write_target(),
            Some(Reg::B | Reg::R12 | Reg::R13 | Reg::R14 | Reg::R15)
        )
    }
}

const SSE2: &[(&str, &[u8], Op)] = &[
    ("cmp rcx, 16", b"\x48\x83\xf9\x10", Op::VectorCompare),
    (
        "movdqu xmm0, [rsi]",
        b"\xf3\x0f\x6f\x06",
        Op::VectorLoad {
            bank: 0,
            base: Reg::S,
        },
    ),
    (
        "movdqu xmm1, [rdx]",
        b"\xf3\x0f\x6f\x0a",
        Op::VectorLoad {
            bank: 1,
            base: Reg::N,
        },
    ),
    (
        "paddb xmm0, xmm1",
        b"\x66\x0f\xfc\xc1",
        Op::VectorAdd { subtract: false },
    ),
    (
        "psubb xmm0, xmm1",
        b"\x66\x0f\xf8\xc1",
        Op::VectorAdd { subtract: true },
    ),
    ("movdqu [rdi], xmm0", b"\xf3\x0f\x7f\x07", Op::VectorStore),
    (
        "add rsi, 16",
        b"\x48\x83\xc6\x10",
        Op::VectorAdvance(Reg::S),
    ),
    (
        "add rdx, 16",
        b"\x48\x83\xc2\x10",
        Op::VectorAdvance(Reg::N),
    ),
    (
        "add rdi, 16",
        b"\x48\x83\xc7\x10",
        Op::VectorAdvance(Reg::D),
    ),
    (
        "sub rcx, 16",
        b"\x48\x83\xe9\x10",
        Op::VectorAdvance(Reg::C),
    ),
];

const PAETH_INSTRUCTIONS: &[(&str, &[u8], Op)] = &[
    (
        "mov r8d, 0",
        b"\x41\xb8\x00\x00\x00\x00",
        Op::Imm(Reg::R8, 0),
    ),
    (
        "mov r10d, 1",
        b"\x41\xba\x01\x00\x00\x00",
        Op::Imm(Reg::R10, 1),
    ),
    (
        "movzx eax, byte [rdx+1]",
        b"\x0f\xb6\x42\x01",
        Op::LoadByte {
            to: Reg::A,
            base: Reg::N,
            displacement: 1,
        },
    ),
    (
        "movzx eax, byte [rdx]",
        b"\x0f\xb6\x02",
        Op::LoadByte {
            to: Reg::A,
            base: Reg::N,
            displacement: 0,
        },
    ),
    (
        "movzx eax, byte [rsi]",
        b"\x0f\xb6\x06",
        Op::LoadByte {
            to: Reg::A,
            base: Reg::S,
            displacement: 0,
        },
    ),
    (
        "movzx r8d, byte [rdx]",
        b"\x44\x0f\xb6\x02",
        Op::LoadByte {
            to: Reg::R8,
            base: Reg::N,
            displacement: 0,
        },
    ),
    (
        "movzx r8d, byte [rdx+1]",
        b"\x44\x0f\xb6\x42\x01",
        Op::LoadByte {
            to: Reg::R8,
            base: Reg::N,
            displacement: 1,
        },
    ),
    (
        "movzx r9d, byte [rdx]",
        b"\x44\x0f\xb6\x0a",
        Op::LoadByte {
            to: Reg::R9,
            base: Reg::N,
            displacement: 0,
        },
    ),
    (
        "movzx r10d, byte [rdi]",
        b"\x44\x0f\xb6\x17",
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::D,
            displacement: 0,
        },
    ),
    (
        "movzx r10d, byte [rsi]",
        b"\x44\x0f\xb6\x16",
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::S,
            displacement: 0,
        },
    ),
    (
        "movzx r11d, byte [rdi]",
        b"\x44\x0f\xb6\x1f",
        Op::LoadByte {
            to: Reg::R11,
            base: Reg::D,
            displacement: 0,
        },
    ),
    ("mov r9d, eax", b"\x41\x89\xc1", Op::Mov32(Reg::R9, Reg::A)),
    (
        "mov r9d, r11d",
        b"\x45\x89\xd9",
        Op::Mov32(Reg::R9, Reg::R11),
    ),
    (
        "mov r8d, r10d",
        b"\x45\x89\xd0",
        Op::Mov32(Reg::R8, Reg::R10),
    ),
    ("mov eax, r9d", b"\x44\x89\xc8", Op::Mov32(Reg::A, Reg::R9)),
    ("sub eax, r8d", b"\x44\x29\xc0", Op::Sub32(Reg::A, Reg::R8)),
    (
        "sub r11d, r8d",
        b"\x45\x29\xc3",
        Op::Sub32(Reg::R11, Reg::R8),
    ),
    (
        "sub r10d, r9d",
        b"\x45\x29\xca",
        Op::Sub32(Reg::R10, Reg::R9),
    ),
    ("neg r9d", b"\x41\xf7\xd9", Op::Neg32(Reg::R9)),
    ("neg r8d", b"\x41\xf7\xd8", Op::Neg32(Reg::R8)),
    ("test eax, eax", b"\x85\xc0", Op::Test32(Reg::A)),
    ("test r11d, r11d", b"\x45\x85\xdb", Op::Test32(Reg::R11)),
    ("test r10d, r10d", b"\x45\x85\xd2", Op::Test32(Reg::R10)),
    (
        "cmovs eax, r9d",
        b"\x41\x0f\x48\xc1",
        Op::Cmov32(CmovCondition::Sign, Reg::A, Reg::R9),
    ),
    (
        "cmovs r11d, r9d",
        b"\x45\x0f\x48\xd9",
        Op::Cmov32(CmovCondition::Sign, Reg::R11, Reg::R9),
    ),
    (
        "cmovs r10d, r8d",
        b"\x45\x0f\x48\xd0",
        Op::Cmov32(CmovCondition::Sign, Reg::R10, Reg::R8),
    ),
    (
        "cmp r10d, r11d",
        b"\x45\x39\xda",
        Op::Cmp32(Reg::R10, Reg::R11),
    ),
    (
        "cmp r10d, eax",
        b"\x41\x39\xc2",
        Op::Cmp32(Reg::R10, Reg::A),
    ),
    (
        "cmp r11d, eax",
        b"\x41\x39\xc3",
        Op::Cmp32(Reg::R11, Reg::A),
    ),
    (
        "cmovae r9d, r8d",
        b"\x45\x0f\x43\xc8",
        Op::Cmov32(CmovCondition::AboveEqual, Reg::R9, Reg::R8),
    ),
    (
        "cmovae r8d, r10d",
        b"\x45\x0f\x43\xc2",
        Op::Cmov32(CmovCondition::AboveEqual, Reg::R8, Reg::R10),
    ),
    (
        "cmovae eax, r8d",
        b"\x41\x0f\x43\xc0",
        Op::Cmov32(CmovCondition::AboveEqual, Reg::A, Reg::R8),
    ),
    (
        "cmovnz r9d, r10d",
        b"\x45\x0f\x45\xca",
        Op::Cmov32(CmovCondition::Nonzero, Reg::R9, Reg::R10),
    ),
    (
        "add r10d, r8d",
        b"\x45\x01\xc2",
        Op::Add32(Reg::R10, Reg::R8),
    ),
    ("add r9d, r9d", b"\x45\x01\xc9", Op::Add32(Reg::R9, Reg::R9)),
    ("add eax, r9d", b"\x44\x01\xc8", Op::Add32(Reg::A, Reg::R9)),
];

const ZLIB_INSTRUCTIONS: &[(&str, &[u8], Op)] = &[
    ("mov r8, rcx", &[0x49, 0x89, 0xc8], Op::Mov(Reg::R8, Reg::C)),
    ("mov r9, rsi", &[0x49, 0x89, 0xf1], Op::Mov(Reg::R9, Reg::S)),
    (
        "mov r10, rdi",
        &[0x49, 0x89, 0xfa],
        Op::Mov(Reg::R10, Reg::D),
    ),
    ("mov rcx, r8", &[0x4c, 0x89, 0xc1], Op::Mov(Reg::C, Reg::R8)),
    (
        "mov rdx, r10",
        &[0x4c, 0x89, 0xd2],
        Op::Mov(Reg::N, Reg::R10),
    ),
    ("mov rdx, r9", &[0x4c, 0x89, 0xca], Op::Mov(Reg::N, Reg::R9)),
    (
        "movzx eax, byte [rdx]",
        &[0x0f, 0xb6, 0x02],
        Op::LoadByte {
            to: Reg::A,
            base: Reg::N,
            displacement: 0,
        },
    ),
    (
        "movzx eax, byte [rsi+1]",
        &[0x0f, 0xb6, 0x46, 0x01],
        Op::LoadByte {
            to: Reg::A,
            base: Reg::S,
            displacement: 1,
        },
    ),
    (
        "movzx r8d, byte [rsi]",
        &[0x44, 0x0f, 0xb6, 0x06],
        Op::LoadByte {
            to: Reg::R8,
            base: Reg::S,
            displacement: 0,
        },
    ),
    (
        "movzx r8d, byte [rsi+1]",
        &[0x44, 0x0f, 0xb6, 0x46, 0x01],
        Op::LoadByte {
            to: Reg::R8,
            base: Reg::S,
            displacement: 1,
        },
    ),
    (
        "movzx r9d, byte [rsi]",
        &[0x44, 0x0f, 0xb6, 0x0e],
        Op::LoadByte {
            to: Reg::R9,
            base: Reg::S,
            displacement: 0,
        },
    ),
    ("mov rsi, r9", &[0x4c, 0x89, 0xce], Op::Mov(Reg::S, Reg::R9)),
    (
        "mov rdi, r10",
        &[0x4c, 0x89, 0xd7],
        Op::Mov(Reg::D, Reg::R10),
    ),
    ("inc r9", &[0x49, 0xff, 0xc1], Op::Inc64(Reg::R9)),
    ("dec r10", &[0x49, 0xff, 0xca], Op::Dec64(Reg::R10)),
    (
        "movzx r10d, byte [rsi]",
        &[0x44, 0x0f, 0xb6, 0x16],
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::S,
            displacement: 0,
        },
    ),
    (
        "movzx r10d, byte [rsi+1]",
        &[0x44, 0x0f, 0xb6, 0x56, 0x01],
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::S,
            displacement: 1,
        },
    ),
    (
        "movzx r10d, byte [rsi+2]",
        &[0x44, 0x0f, 0xb6, 0x56, 0x02],
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::S,
            displacement: 2,
        },
    ),
    (
        "movzx r10d, byte [rsi+3]",
        &[0x44, 0x0f, 0xb6, 0x56, 0x03],
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::S,
            displacement: 3,
        },
    ),
    (
        "movzx r10d, byte [rsi+4]",
        &[0x44, 0x0f, 0xb6, 0x56, 0x04],
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::S,
            displacement: 4,
        },
    ),
    (
        "movzx r10d, byte [rsi+5]",
        &[0x44, 0x0f, 0xb6, 0x56, 0x05],
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::S,
            displacement: 5,
        },
    ),
    (
        "movzx r10d, byte [rsi+6]",
        &[0x44, 0x0f, 0xb6, 0x56, 0x06],
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::S,
            displacement: 6,
        },
    ),
    (
        "movzx r10d, byte [rsi+7]",
        &[0x44, 0x0f, 0xb6, 0x56, 0x07],
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::S,
            displacement: 7,
        },
    ),
    (
        "movzx r10d, byte [r9]",
        &[0x45, 0x0f, 0xb6, 0x11],
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::R9,
            displacement: 0,
        },
    ),
    (
        "movzx r10d, byte [r9+1]",
        &[0x45, 0x0f, 0xb6, 0x51, 0x01],
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::R9,
            displacement: 1,
        },
    ),
    (
        "movzx r10d, byte [r9+2]",
        &[0x45, 0x0f, 0xb6, 0x51, 0x02],
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::R9,
            displacement: 2,
        },
    ),
    (
        "movzx r10d, byte [r9+3]",
        &[0x45, 0x0f, 0xb6, 0x51, 0x03],
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::R9,
            displacement: 3,
        },
    ),
    (
        "movzx r10d, byte [r9+4]",
        &[0x45, 0x0f, 0xb6, 0x51, 0x04],
        Op::LoadByte {
            to: Reg::R10,
            base: Reg::R9,
            displacement: 4,
        },
    ),
    (
        "movzx eax, byte [r9]",
        &[0x41, 0x0f, 0xb6, 0x01],
        Op::LoadByte {
            to: Reg::A,
            base: Reg::R9,
            displacement: 0,
        },
    ),
    (
        "movzx eax, byte [rdi]",
        &[0x0f, 0xb6, 0x07],
        Op::LoadByte {
            to: Reg::A,
            base: Reg::D,
            displacement: 0,
        },
    ),
    (
        "movzx edx, byte [rdi]",
        &[0x0f, 0xb6, 0x17],
        Op::LoadByte {
            to: Reg::N,
            base: Reg::D,
            displacement: 0,
        },
    ),
    (
        "movzx edx, byte [rdi+1]",
        &[0x0f, 0xb6, 0x57, 0x01],
        Op::LoadByte {
            to: Reg::N,
            base: Reg::D,
            displacement: 1,
        },
    ),
    (
        "movzx edx, byte [rdi+2]",
        &[0x0f, 0xb6, 0x57, 0x02],
        Op::LoadByte {
            to: Reg::N,
            base: Reg::D,
            displacement: 2,
        },
    ),
    (
        "movzx edx, byte [rdi+3]",
        &[0x0f, 0xb6, 0x57, 0x03],
        Op::LoadByte {
            to: Reg::N,
            base: Reg::D,
            displacement: 3,
        },
    ),
    (
        "mov edx, r8d",
        &[0x44, 0x89, 0xc2],
        Op::Mov32(Reg::N, Reg::R8),
    ),
    (
        "sub edx, r8d",
        &[0x44, 0x29, 0xc2],
        Op::Sub32(Reg::N, Reg::R8),
    ),
    (
        "sub ecx, r8d",
        &[0x44, 0x29, 0xc1],
        Op::Sub32(Reg::C, Reg::R8),
    ),
    (
        "cmp r10d, edx",
        &[0x41, 0x39, 0xd2],
        Op::Cmp32(Reg::R10, Reg::N),
    ),
    (
        "cmp edx, r10d",
        &[0x44, 0x39, 0xd2],
        Op::Cmp32(Reg::N, Reg::R10),
    ),
    (
        "cmovae eax, ecx",
        &[0x0f, 0x43, 0xc1],
        Op::Cmov32(CmovCondition::AboveEqual, Reg::A, Reg::C),
    ),
    (
        "cmovae ecx, eax",
        &[0x0f, 0x43, 0xc8],
        Op::Cmov32(CmovCondition::AboveEqual, Reg::C, Reg::A),
    ),
    ("test r11d, r11d", &[0x45, 0x85, 0xdb], Op::Test32(Reg::R11)),
    (
        "cmovnz r11d, ecx",
        &[0x44, 0x0f, 0x45, 0xd9],
        Op::Cmov32(CmovCondition::Nonzero, Reg::R11, Reg::C),
    ),
    (
        "cmovnz edx, eax",
        &[0x0f, 0x45, 0xd0],
        Op::Cmov32(CmovCondition::Nonzero, Reg::N, Reg::A),
    ),
    (
        "cmovnz eax, edx",
        &[0x0f, 0x45, 0xc2],
        Op::Cmov32(CmovCondition::Nonzero, Reg::A, Reg::N),
    ),
    ("shr ecx, 1", &[0xd1, 0xe9], Op::Shr32(Reg::C, 1)),
    ("shr edx, 1", &[0xd1, 0xea], Op::Shr32(Reg::N, 1)),
    (
        "movzx edx, byte [rsi]",
        &[0x0f, 0xb6, 0x16],
        Op::LoadByte {
            to: Reg::N,
            base: Reg::S,
            displacement: 0,
        },
    ),
    (
        "movzx edx, byte [r10]",
        &[0x41, 0x0f, 0xb6, 0x12],
        Op::LoadByte {
            to: Reg::N,
            base: Reg::R10,
            displacement: 0,
        },
    ),
    ("inc r10", &[0x49, 0xff, 0xc2], Op::Inc64(Reg::R10)),
    (
        "mov r10, rsi",
        &[0x49, 0x89, 0xf2],
        Op::Mov(Reg::R10, Reg::S),
    ),
    ("sub ecx, edx", &[0x29, 0xd1], Op::Sub32(Reg::C, Reg::N)),
    (
        "mov r9d, eax",
        &[0x41, 0x89, 0xc1],
        Op::Mov32(Reg::R9, Reg::A),
    ),
    (
        "mov eax, r9d",
        &[0x44, 0x89, 0xc8],
        Op::Mov32(Reg::A, Reg::R9),
    ),
    (
        "add r9d, edx",
        &[0x41, 0x01, 0xd1],
        Op::Add32(Reg::R9, Reg::N),
    ),
    (
        "and r9d, 255",
        &[0x41, 0x81, 0xe1, 0xff, 0x00, 0x00, 0x00],
        Op::And32Imm(Reg::R9, 255),
    ),
    (
        "and edx, 255",
        &[0x81, 0xe2, 0xff, 0x00, 0x00, 0x00],
        Op::And32Imm(Reg::N, 255),
    ),
    ("add edx, eax", &[0x01, 0xc2], Op::Add32(Reg::N, Reg::A)),
    ("add edx, edx", &[0x01, 0xd2], Op::Add32(Reg::N, Reg::N)),
    ("xor eax, eax", &[0x31, 0xc0], Op::Xor32(Reg::A, Reg::A)),
    ("xor ecx, ecx", &[0x31, 0xc9], Op::Xor32(Reg::C, Reg::C)),
    (
        "add r10d, edx",
        &[0x41, 0x01, 0xd2],
        Op::Add32(Reg::R10, Reg::N),
    ),
    (
        "mov eax, r10d",
        &[0x44, 0x89, 0xd0],
        Op::Mov32(Reg::A, Reg::R10),
    ),
    ("mov eax, edx", &[0x89, 0xd0], Op::Mov32(Reg::A, Reg::N)),
    (
        "mov eax, r11d",
        &[0x44, 0x89, 0xd8],
        Op::Mov32(Reg::A, Reg::R11),
    ),
    (
        "mov byte [rdi+1], al",
        &[0x88, 0x47, 0x01],
        Op::StoreDisp(1),
    ),
    (
        "mov byte [rdi+2], al",
        &[0x88, 0x47, 0x02],
        Op::StoreDisp(2),
    ),
    (
        "mov byte [rdi+3], al",
        &[0x88, 0x47, 0x03],
        Op::StoreDisp(3),
    ),
    (
        "mov byte [rdi+11], al",
        &[0x88, 0x47, 0x0b],
        Op::StoreDisp(11),
    ),
    (
        "mov byte [rdi+12], al",
        &[0x88, 0x47, 0x0c],
        Op::StoreDisp(12),
    ),
    (
        "mov byte [rdi+13], al",
        &[0x88, 0x47, 0x0d],
        Op::StoreDisp(13),
    ),
    (
        "mov byte [rdi+14], al",
        &[0x88, 0x47, 0x0e],
        Op::StoreDisp(14),
    ),
    (
        "mov byte [rdi+15], al",
        &[0x88, 0x47, 0x0f],
        Op::StoreDisp(15),
    ),
    (
        "mov byte [rdi+16], al",
        &[0x88, 0x47, 0x10],
        Op::StoreDisp(16),
    ),
    (
        "mov byte [rdi+17], al",
        &[0x88, 0x47, 0x11],
        Op::StoreDisp(17),
    ),
    (
        "movzx r11d, byte [rdi+10]",
        &[0x44, 0x0f, 0xb6, 0x5f, 0x0a],
        Op::LoadByte {
            to: Reg::R11,
            base: Reg::D,
            displacement: 10,
        },
    ),
    (
        "movzx r11d, byte [rdi+11]",
        &[0x44, 0x0f, 0xb6, 0x5f, 0x0b],
        Op::LoadByte {
            to: Reg::R11,
            base: Reg::D,
            displacement: 11,
        },
    ),
    (
        "cmovnz eax, r10d",
        &[0x41, 0x0f, 0x45, 0xc2],
        Op::Cmov32(CmovCondition::Nonzero, Reg::A, Reg::R10),
    ),
    ("mov rsi, rdi", &[0x48, 0x89, 0xfe], Op::Mov(Reg::S, Reg::D)),
    (
        "mov byte [rdi+9], al",
        &[0x88, 0x47, 0x09],
        Op::StoreDisp(9),
    ),
    (
        "movzx edx, byte [rdi+9]",
        &[0x0f, 0xb6, 0x57, 0x09],
        Op::LoadByte {
            to: Reg::N,
            base: Reg::D,
            displacement: 9,
        },
    ),
    (
        "movzx eax, byte [rdi+8]",
        &[0x0f, 0xb6, 0x47, 0x08],
        Op::LoadByte {
            to: Reg::A,
            base: Reg::D,
            displacement: 8,
        },
    ),
    ("shr eax, 8", &[0xc1, 0xe8, 0x08], Op::Shr32(Reg::A, 8)),
];

pub type Code = BTreeMap<usize, (Op, usize)>;

fn target(next: usize, displacement: i64) -> Answer<usize> {
    usize::try_from(next as i64 + displacement).map_err(|_| "negative branch target".into())
}

/// Whether a custom entry declares the instruction form.  Forms are written
/// in the same surface syntax as implementation bodies, with imm8/imm32
/// for immediate positions.  The built-in scalar core (moves, byte
/// load/store, test/inc/dec, jumps) needs no declaration because it is part
/// of every span contract's portable instruction vocabulary; gated forms
/// extend it exactly as the built-in role families extend it.
/// Normalize an instruction text to its declared form: immediate positions
/// collapse to their wildcard shapes so registration, encoding and decoding
/// all compare the same canonical form identity.
pub fn normalize_native_form(text: &str) -> String {
    if text.starts_with("shr eax, ") && text != "shr eax, 1" {
        "shr eax, imm8".to_string()
    } else if text.starts_with("mov byte [rdi+") && text.ends_with("], al") {
        "mov byte [rdi+imm8], al".to_string()
    } else {
        text.to_string()
    }
}

/// Register index in the x86 encoding for the subset of the register file
/// the verifier models: index four and five are the stack and frame pointer
/// and three is not part of any verified vocabulary, so they are absent.
fn reg_encoding(reg: Reg) -> Option<u8> {
    Some(match reg {
        Reg::A => 0,
        Reg::B => 3,
        Reg::C => 1,
        Reg::N => 2,
        Reg::S => 6,
        Reg::D => 7,
        Reg::R8 => 8,
        Reg::R9 => 9,
        Reg::R10 => 10,
        Reg::R11 => 11,
        Reg::R12 => 12,
        Reg::R13 => 13,
        Reg::R14 => 14,
        Reg::R15 => 15,
    })
}

fn reg_from_encoding(index: u8) -> Option<Reg> {
    Some(match index {
        0 => Reg::A,
        3 => Reg::B,
        1 => Reg::C,
        2 => Reg::N,
        6 => Reg::S,
        7 => Reg::D,
        8 => Reg::R8,
        9 => Reg::R9,
        10 => Reg::R10,
        11 => Reg::R11,
        12 => Reg::R12,
        13 => Reg::R13,
        14 => Reg::R14,
        15 => Reg::R15,
        _ => return None,
    })
}

fn reg_text64(reg: Reg) -> &'static str {
    match reg {
        Reg::A => "rax",
        Reg::C => "rcx",
        Reg::N => "rdx",
        Reg::S => "rsi",
        Reg::D => "rdi",
        Reg::R8 => "r8",
        Reg::R9 => "r9",
        Reg::R10 => "r10",
        Reg::R11 => "r11",
        Reg::B => "rbx",
        Reg::R12 => "r12",
        Reg::R13 => "r13",
        Reg::R14 => "r14",
        Reg::R15 => "r15",
    }
}

fn reg_text(reg: Reg) -> &'static str {
    match reg {
        Reg::A => "eax",
        Reg::C => "ecx",
        Reg::N => "edx",
        Reg::S => "esi",
        Reg::D => "edi",
        Reg::R8 => "r8d",
        Reg::R9 => "r9d",
        Reg::R10 => "r10d",
        Reg::R11 => "r11d",
        Reg::B => "ebx",
        Reg::R12 => "r12d",
        Reg::R13 => "r13d",
        Reg::R14 => "r14d",
        Reg::R15 => "r15d",
    }
}

fn reg_from_text(text: &str) -> Option<Reg> {
    Some(match text {
        "eax" => Reg::A,
        "ecx" => Reg::C,
        "edx" => Reg::N,
        "r8d" => Reg::R8,
        "r9d" => Reg::R9,
        "r10d" => Reg::R10,
        "r11d" => Reg::R11,
        "ebx" => Reg::B,
        "rax" => Reg::A,
        "rcx" => Reg::C,
        "rdx" => Reg::N,
        "rbx" => Reg::B,
        "rsi" => Reg::S,
        "rdi" => Reg::D,
        "r8" => Reg::R8,
        "r9" => Reg::R9,
        "r10" => Reg::R10,
        "r11" => Reg::R11,
        "r12" => Reg::R12,
        "r13" => Reg::R13,
        "r14" => Reg::R14,
        "r15" => Reg::R15,
        "esi" => Reg::S,
        "edi" => Reg::D,
        "r12d" => Reg::R12,
        "r13d" => Reg::R13,
        "r14d" => Reg::R14,
        "r15d" => Reg::R15,
        _ => return None,
    })
}

/// Encode a register-direct register pair operation.  `opcode` is the raw
/// opcode byte or the 0f-prefixed two byte opcode, and `reg_is_first` records
/// which operand occupies the modrm reg field (the operation-specific
/// direction the architecture mandates).
fn encode_regpair(reg_field: Reg, rm_field: Reg, opcode: &[u8]) -> Option<Vec<u8>> {
    let reg = reg_encoding(reg_field)?;
    let rm = reg_encoding(rm_field)?;
    let mut bytes = Vec::new();
    let rex = (if reg >= 8 { 4u8 } else { 0 }) | (if rm >= 8 { 1u8 } else { 0 });
    if rex != 0 {
        bytes.push(0x40 | rex);
    }
    bytes.extend_from_slice(opcode);
    bytes.push(0xc0 | ((reg & 7) << 3) | (rm & 7));
    Some(bytes)
}

/// Decode a register-direct register pair operation at `bytes`, returning
/// the reg and rm fields and the instruction size.  Handles the optional
/// REX prefix; 64-bit forms (REX.W) are never part of this vocabulary.
fn decode_regpair(bytes: &[u8], opcode: &[u8]) -> Option<(u8, u8, usize)> {
    let (rex_r, rex_b, rest) = if bytes.first().is_some_and(|b| (0x40..0x50).contains(b)) {
        let rex = bytes[0];
        if rex & 8 != 0 {
            return None;
        }
        (rex & 4 != 0, rex & 1 != 0, &bytes[1..])
    } else {
        (false, false, bytes)
    };
    if rest.len() < opcode.len() + 1 || rest[..opcode.len()] != *opcode {
        return None;
    }
    let modrm = rest[opcode.len()];
    if modrm & 0xc0 != 0xc0 {
        return None;
    }
    let reg = ((modrm >> 3) & 7) | if rex_r { 8 } else { 0 };
    let rm = (modrm & 7) | if rex_b { 8 } else { 0 };
    let size = opcode.len() + 1 + (bytes.len() - rest.len());
    Some((reg, rm, size))
}

fn custom_form(role: Role, form: &str) -> bool {
    match role {
        Role::Custom(name) => crate::registry::entry(name)
            .map(|entry| {
                let form = normalize_native_form(form);
                entry.native_forms.iter().any(|declared| *declared == form)
            })
            .unwrap_or(false),
        _ => false,
    }
}

/// Decode register-family instructions algorithmically for custom entries.
/// Every instruction is re-rendered to its canonical text and checked
/// against the entry's declared forms, so the verification surface remains
/// exactly the declared set; the algorithmic decoder only removes the need
/// to enumerate byte patterns for register combinations.
/// Encode register-family instructions algorithmically for custom entries,
/// mirroring decode_custom_family: the text is the declared form verbatim.
fn encode_custom_family(text: &str, role: Role) -> Option<Vec<u8>> {
    if !custom_form(role, text) {
        return None;
    }
    let (mnemonic, operands) = text.split_once(' ')?;
    if mnemonic == "inc" || mnemonic == "dec" {
        // The width comes from the register name as written: 64-bit names
        // encode with REX.W set, 32-bit names without it, and the extended
        // registers r8-r15 additionally need REX.B in either width.
        let (at, wide) = match operands {
            "rax" => (0u8, true),
            "rcx" => (1, true),
            "rdx" => (2, true),
            "rbx" => (3, true),
            "rsi" => (6, true),
            "rdi" => (7, true),
            "r8" => (8, true),
            "r9" => (9, true),
            "r10" => (10, true),
            "r11" => (11, true),
            "r12" => (12, true),
            "r13" => (13, true),
            "r14" => (14, true),
            "r15" => (15, true),
            "eax" => (0u8, false),
            "ecx" => (1, false),
            "edx" => (2, false),
            "ebx" => (3, false),
            "esi" => (6, false),
            "edi" => (7, false),
            "r8d" => (8, false),
            "r9d" => (9, false),
            "r10d" => (10, false),
            "r11d" => (11, false),
            "r12d" => (12, false),
            "r13d" => (13, false),
            "r14d" => (14, false),
            "r15d" => (15, false),
            _ => return None,
        };
        let group: u8 = if mnemonic == "inc" { 0 } else { 1 };
        let modrm = 0xc0 | (group << 3) | (at & 7);
        let mut bytes = Vec::new();
        let rex = (if wide { 8u8 } else { 0 }) | (if at >= 8 { 1u8 } else { 0 });
        if rex != 0 {
            bytes.push(0x40 | rex);
        }
        bytes.push(0xff);
        bytes.push(modrm);
        return Some(bytes);
    }
    if mnemonic == "shr" {
        // shr r32/r64, imm8 - the c1 /5 group the audit decoder
        // recognizes generically, extended registers riding the REX.B
        // prefix exactly as the decoder reads them.  Strided shapes need
        // the division this computes (rowsum's len/4 row count is two
        // bits); the one-bit d1 form is deliberately not duplicated here
        // because the audit vocabulary only carries the imm8 encoding.
        let (reg_text, imm) = operands.split_once(',')?;
        let reg = reg_from_text(reg_text)?;
        let index = reg_encoding(reg)?;
        let wide = matches!(
            reg_text,
            "rax"
                | "rcx"
                | "rdx"
                | "rbx"
                | "rsi"
                | "rdi"
                | "r8"
                | "r9"
                | "r10"
                | "r11"
                | "r12"
                | "r13"
                | "r14"
                | "r15"
        );
        let shift: u8 = match imm.trim().parse() {
            Ok(value) => value,
            Err(_) => return None,
        };
        let limit = if wide { 64 } else { 32 };
        if shift == 0 || shift >= limit {
            return None;
        }
        let modrm = 0xc0 | (5 << 3) | (index & 7);
        let mut bytes = Vec::new();
        if wide {
            bytes.push(0x48 | if index >= 8 { 1 } else { 0 });
        } else if index >= 8 {
            bytes.push(0x41);
        }
        bytes.push(0xc1);
        bytes.push(modrm);
        bytes.push(shift);
        return Some(bytes);
    }
    if mnemonic == "push" || mnemonic == "pop" {
        let index = reg_encoding(reg_from_text(operands)?)?;
        let mut bytes = Vec::new();
        if index >= 8 {
            bytes.push(0x41);
        }
        bytes.push((if mnemonic == "push" { 0x50 } else { 0x58 }) | (index & 7));
        return Some(bytes);
    }
    let (first, second) = operands.split_once(", ")?;
    if mnemonic == "mov" && second.parse::<u32>().is_ok() {
        let value = second.parse::<u32>().ok()?;
        let index = reg_encoding(reg_from_text(first)?)?;
        // Width comes from the register name as written: 64-bit names use
        // the sign-extended-imm32 form (REX.W c7 /0), 32-bit names the
        // zero-extending b8+ form.
        if matches!(
            first,
            "rax" | "rcx" | "rdx" | "rsi" | "rdi" | "r8" | "r9" | "r10" | "r11"
        ) {
            // The c7 /0 form sign-extends its imm32: a source value at or
            // above 2^31 would come out of the decoder as a different
            // (negative-sign-extended) number.  Reject it — the source
            // language must never write a byte sequence whose meaning
            // differs from the literal the user wrote.
            if value >= 0x8000_0000 {
                return None;
            }
            let mut bytes = vec![
                if index >= 8 { 0x49 } else { 0x48 },
                0xc7,
                0xc0 | (index & 7),
            ];
            bytes.extend_from_slice(&value.to_le_bytes());
            return Some(bytes);
        }
        let mut bytes = Vec::new();
        if index >= 8 {
            bytes.push(0x41);
        }
        bytes.push(0xb8 | (index & 7));
        bytes.extend_from_slice(&value.to_le_bytes());
        return Some(bytes);
    }
    if text.starts_with("mov byte [rdi+") && text.ends_with("], al") {
        let middle = &text["mov byte [rdi+".len()..text.len() - "], al".len()];
        let disp: u8 = middle.parse().ok()?;
        if (1..=16).contains(&disp) {
            return Some(vec![0x88, 0x47, disp]);
        }
        return None;
    }
    if mnemonic == "and" && second.parse::<u32>().is_ok() {
        let mask: u32 = second.parse().ok()?;
        let at = reg_encoding(reg_from_text(first)?)?;
        let mut bytes = Vec::new();
        if at >= 8 {
            bytes.push(0x41);
        }
        if mask as u8 as i8 as i32 as u32 == mask {
            bytes.push(0x83);
            bytes.push(0xc0 | 0x20 | (at & 7));
            bytes.push(mask as u8);
        } else {
            bytes.push(0x81);
            bytes.push(0xc0 | 0x20 | (at & 7));
            bytes.extend_from_slice(&mask.to_le_bytes());
        }
        return Some(bytes);
    }
    if mnemonic == "mov" && second.parse::<u32>().is_err() {
        let wide = |name: &str| -> Option<Reg> {
            let narrow = match name {
                "rax" => "eax",
                "rcx" => "ecx",
                "rdx" => "edx",
                "rsi" => "esi",
                "rdi" => "edi",
                "rbx" => "ebx",
                "r8" => "r8d",
                "r9" => "r9d",
                "r10" => "r10d",
                "r11" => "r11d",
                "r12" => "r12d",
                "r13" => "r13d",
                "r14" => "r14d",
                "r15" => "r15d",
                _ => return None,
            };
            reg_from_text(narrow)
        };
        if let (Some(to), Some(from)) = (wide(first), wide(second)) {
            let to_enc = reg_encoding(to)?;
            let from_enc = reg_encoding(from)?;
            let rex =
                0x48 | (if from_enc >= 8 { 4u8 } else { 0 }) | (if to_enc >= 8 { 1u8 } else { 0 });
            return Some(vec![rex, 0x89, 0xc0 | ((from_enc & 7) << 3) | (to_enc & 7)]);
        }
    }
    if mnemonic == "add" {
        // add r64, r64: same width-from-name rule as mov — the narrow
        // register-pair path below covers the 32-bit forms.
        let wide = |name: &str| -> Option<Reg> {
            let narrow = match name {
                "rax" => "eax",
                "rcx" => "ecx",
                "rdx" => "edx",
                "rsi" => "esi",
                "rdi" => "edi",
                "rbx" => "ebx",
                "r8" => "r8d",
                "r9" => "r9d",
                "r10" => "r10d",
                "r11" => "r11d",
                "r12" => "r12d",
                "r13" => "r13d",
                "r14" => "r14d",
                "r15" => "r15d",
                _ => return None,
            };
            reg_from_text(narrow)
        };
        if let (Some(to), Some(from)) = (wide(first), wide(second)) {
            let to_enc = reg_encoding(to)?;
            let from_enc = reg_encoding(from)?;
            let rex =
                0x48 | (if from_enc >= 8 { 4u8 } else { 0 }) | (if to_enc >= 8 { 1u8 } else { 0 });
            return Some(vec![rex, 0x01, 0xc0 | ((from_enc & 7) << 3) | (to_enc & 7)]);
        }
    }
    if mnemonic == "movzx" {
        // movzx r32, byte [base] or [base+disp8]
        let mem = second.strip_prefix("byte [")?.strip_suffix(']')?;
        let (base_text, displacement) = match mem.split_once('+') {
            Some((base, disp)) => (base, disp.parse::<i64>().ok()?),
            None => match mem.split_once('-') {
                Some((base, disp)) if !base.is_empty() => (base, -(disp.parse::<i64>().ok()?)),
                _ => (mem, 0i64),
            },
        };
        let base = match base_text {
            "rax" => Reg::A,
            "rcx" => Reg::C,
            "rdx" => Reg::N,
            "rsi" => Reg::S,
            "rdi" => Reg::D,
            "rbx" => Reg::B,
            "r8" => Reg::R8,
            "r9" => Reg::R9,
            "r10" => Reg::R10,
            "r11" => Reg::R11,
            "r12" => Reg::R12,
            "r13" => Reg::R13,
            "r14" => Reg::R14,
            "r15" => Reg::R15,
            _ => return None,
        };
        let to_enc = reg_encoding(reg_from_text(first)?)?;
        let base_enc = reg_encoding(base)?;
        let mut bytes = Vec::new();
        let rex = (if to_enc >= 8 { 4u8 } else { 0 }) | (if base_enc >= 8 { 1u8 } else { 0 });
        if rex != 0 {
            bytes.push(0x40 | rex);
        }
        // rsp/r12 as a base require a SIB byte in every addressing mode;
        // the modeled subset implements no SIB encodings, so reject those
        // forms at the source instead of emitting bytes hardware would
        // read through a different effective address.
        if base_enc & 7 == 4 {
            return None;
        }
        if !(-128..=127).contains(&displacement)
            && !(i32::MIN as i64..=i32::MAX as i64).contains(&displacement)
        {
            return None;
        }
        bytes.extend_from_slice(&[0x0f, 0xb6]);
        let reg_bits = (to_enc & 7) << 3;
        if displacement == 0 && base_enc & 7 != 5 {
            // mod 0x00 encodes [base] — except rm=5, which would mean a
            // disp32-only form, so rbp/r13 take the disp8=0 spelling below.
            bytes.push(reg_bits | (base_enc & 7));
        } else if (-128..=127).contains(&displacement) {
            bytes.push(0x40 | reg_bits | (base_enc & 7));
            bytes.push(displacement as i8 as u8);
        } else {
            bytes.push(0x80 | reg_bits | (base_enc & 7));
            bytes.extend_from_slice(&(displacement as i32).to_le_bytes());
        }
        return Some(bytes);
    }
    // 64-bit register-direct pairs: both operand names wide, REX.W set.
    // The width comes from the written register names, exactly like the
    // inc/dec path - narrow names never silently widen, wide names never
    // silently truncate.
    let wide_index = |name: &str| -> Option<u8> {
        Some(match name {
            "rax" => 0,
            "rcx" => 1,
            "rdx" => 2,
            "rbx" => 3,
            "rsi" => 6,
            "rdi" => 7,
            "r8" => 8,
            "r9" => 9,
            "r10" => 10,
            "r11" => 11,
            "r12" => 12,
            "r13" => 13,
            "r14" => 14,
            "r15" => 15,
            _ => return None,
        })
    };
    if let (Some(a64), Some(b64)) = (wide_index(first), wide_index(second)) {
        let (opcode, reg_field, rm_field) = match mnemonic {
            "mov" => (vec![0x89u8], b64, a64),
            "add" => (vec![0x01], b64, a64),
            "sub" => (vec![0x29], b64, a64),
            "xor" => (vec![0x31], b64, a64),
            "cmp" => (vec![0x39], b64, a64),
            "test" if first == second => (vec![0x85], b64, a64),
            _ => return None,
        };
        let rex =
            0x48 | (if reg_field >= 8 { 4u8 } else { 0 }) | (if rm_field >= 8 { 1u8 } else { 0 });
        let mut bytes = vec![rex];
        bytes.extend_from_slice(&opcode);
        bytes.push(0xc0 | ((reg_field & 7) << 3) | (rm_field & 7));
        return Some(bytes);
    }
    let (a, b) = (reg_from_text(first)?, reg_from_text(second)?);
    // Register-direct pair encodings; the modrm field assignment follows the
    // architectural operand direction for each operation.
    let (opcode, reg_field, rm_field) = match mnemonic {
        // mov/add/sub/xor: rm field is the destination (first operand).
        "mov" => (vec![0x89], b, a),
        "add" => (vec![0x01], b, a),
        "sub" => (vec![0x29], b, a),
        "xor" => (vec![0x31], b, a),
        // cmp/test share the same operand shape.
        "cmp" => (vec![0x39], b, a),
        "test" if a == b => (vec![0x85], b, a),
        // cmov: the reg field is the destination (reversed direction).
        "cmovae" => (vec![0x0f, 0x43], a, b),
        "cmovnz" => (vec![0x0f, 0x45], a, b),
        "cmovs" => (vec![0x0f, 0x48], a, b),
        _ => return None,
    };
    encode_regpair(reg_field, rm_field, &opcode)
}

fn decode_regpair64(bytes: &[u8], opcode: u8) -> Option<(u8, u8, usize)> {
    let rex = *bytes.first()?;
    if !(0x48..0x50).contains(&rex) {
        return None;
    }
    let rest = &bytes[1..];
    if rest.len() < 2 || rest[0] != opcode {
        return None;
    }
    let modrm = rest[1];
    if modrm & 0xc0 != 0xc0 {
        return None;
    }
    let reg = ((modrm >> 3) & 7) | if rex & 4 != 0 { 8 } else { 0 };
    let rm = (modrm & 7) | if rex & 1 != 0 { 8 } else { 0 };
    Some((reg, rm, 3))
}

fn decode_custom_family(bytes: &[u8], role: Role) -> Option<(Op, usize)> {
    let declare = |text: String| custom_form(role, &text);
    // push/pop r64: single-byte forms for the base registers, REX.B forms
    // for the extended ones; rsp/rbp encodings fall out because the modeled
    // register file does not include them.
    {
        let (opcode, index, size) = match bytes {
            [b0 @ 0x50..=0x5f, ..] => (*b0, (b0 & 7) as u8, 1usize),
            [0x41, b0 @ 0x50..=0x5f, ..] => (*b0, 8 + (b0 & 7) as u8, 2usize),
            _ => (0u8, u8::MAX, 0usize),
        };
        if size != 0 {
            if let Some(reg) = reg_from_encoding(index) {
                let mnemonic = if opcode & 8 == 0 { "push" } else { "pop" };
                if declare(format!("{mnemonic} {}", reg_text64(reg))) {
                    return Some((
                        if opcode & 8 == 0 {
                            Op::Push(reg)
                        } else {
                            Op::Pop(reg)
                        },
                        size,
                    ));
                }
            }
        }
    }
    if let Some((reg, rm, size)) = decode_regpair64(bytes, 0x89) {
        let (to, from) = (reg_from_encoding(rm)?, reg_from_encoding(reg)?);
        if declare(format!("mov {}, {}", reg_text64(to), reg_text64(from))) {
            return Some((Op::Mov(to, from), size));
        }
    }
    if let Some((reg, rm, size)) = decode_regpair64(bytes, 0x01) {
        let (to, from) = (reg_from_encoding(rm)?, reg_from_encoding(reg)?);
        if declare(format!("add {}, {}", reg_text64(to), reg_text64(from))) {
            return Some((Op::Add64(to, from), size));
        }
    }
    if let Some((reg, rm, size)) = decode_regpair64(bytes, 0x29) {
        let (to, from) = (reg_from_encoding(rm)?, reg_from_encoding(reg)?);
        if declare(format!("sub {}, {}", reg_text64(to), reg_text64(from))) {
            return Some((Op::Sub64(to, from), size));
        }
    }
    // test r64, r64: REX.W 85 /r, same-register nonzero form - mirrors the
    // 32-bit arm below and the general x86 decoder the audit uses.
    if let Some((reg, rm, size)) = decode_regpair64(bytes, 0x85) {
        if reg == rm {
            let at = reg_from_encoding(reg)?;
            if declare(format!("test {}, {}", reg_text64(at), reg_text64(at))) {
                return Some((Op::Test(at), size));
            }
        }
    }
    // mov r32, r32: the modrm reg field is the source, rm the destination.
    if let Some((reg, rm, size)) = decode_regpair(bytes, &[0x89]) {
        let (to, from) = (reg_from_encoding(rm)?, reg_from_encoding(reg)?);
        if declare(format!("mov {}, {}", reg_text(to), reg_text(from))) {
            return Some((Op::Mov32(to, from), size));
        }
    }
    // add/sub/xor r32, r32 share the mov operand direction.
    for (opcode, make, mnemonic) in [
        (0x01u8, Op::Add32 as fn(Reg, Reg) -> Op, "add"),
        (0x29, Op::Sub32 as fn(Reg, Reg) -> Op, "sub"),
        (0x31, Op::Xor32 as fn(Reg, Reg) -> Op, "xor"),
    ] {
        if let Some((reg, rm, size)) = decode_regpair(bytes, &[opcode]) {
            let (to, from) = (reg_from_encoding(rm)?, reg_from_encoding(reg)?);
            if declare(format!("{mnemonic} {}, {}", reg_text(to), reg_text(from))) {
                return Some((make(to, from), size));
            }
        }
    }
    // cmp r32, r32: the first text operand is the rm field.
    if let Some((reg, rm, size)) = decode_regpair(bytes, &[0x39]) {
        let (left, right) = (reg_from_encoding(rm)?, reg_from_encoding(reg)?);
        if declare(format!("cmp {}, {}", reg_text(left), reg_text(right))) {
            return Some((Op::Cmp32(left, right), size));
        }
    }
    // test r32, r32: only the same-register nonzero form is modeled.
    if let Some((reg, rm, size)) = decode_regpair(bytes, &[0x85]) {
        if reg == rm {
            let at = reg_from_encoding(reg)?;
            if declare(format!("test {}, {}", reg_text(at), reg_text(at))) {
                return Some((Op::Test32(at), size));
            }
        }
    }
    // neg/not r32: f7 /3 and f7 /2, including REX.B extended registers.
    {
        let (rex_b, rest, rex_len) = if bytes.first() == Some(&0xf7) {
            (false, bytes, 0usize)
        } else if bytes.len() > 1 && bytes[0] == 0x41 && bytes[1] == 0xf7 {
            (true, &bytes[1..], 1usize)
        } else {
            (false, &[][..], 0usize)
        };
        if rest.len() >= 2 && rest[0] == 0xf7 {
            let modrm = rest[1];
            if modrm & 0xc0 == 0xc0 {
                let group = (modrm >> 3) & 7;
                if let Some(at) = reg_from_encoding((modrm & 7) | if rex_b { 8 } else { 0 }) {
                    let text = reg_text(at);
                    if group == 3 && declare(format!("neg {text}")) {
                        return Some((Op::Neg32(at), rex_len + 2));
                    }
                    if group == 2 && declare(format!("not {text}")) {
                        return Some((Op::Not32(at), rex_len + 2));
                    }
                }
            }
        }
    }
    // cmovcc r32, r32: the modrm reg field is the destination (reversed).
    for (opcode, condition, mnemonic) in [
        (0x43u8, CmovCondition::AboveEqual, "cmovae"),
        (0x45, CmovCondition::Nonzero, "cmovnz"),
        (0x48, CmovCondition::Sign, "cmovs"),
    ] {
        if let Some((reg, rm, size)) = decode_regpair(bytes, &[0x0f, opcode]) {
            let (to, from) = (reg_from_encoding(reg)?, reg_from_encoding(rm)?);
            if declare(format!("{mnemonic} {}, {}", reg_text(to), reg_text(from))) {
                return Some((Op::Cmov32(condition, to, from), size));
            }
        }
    }
    // shr r32, imm8: c1 /5 with the register in the rm field - the
    // division form strided shapes assemble (rowsum's len/4 row count).
    // The REX.B prefix reaches the extended registers exactly as the
    // and-with-immediate decode already decides; the count range is the
    // flat decoder's own discipline, because the natural-number
    // correspondence divides by two to the count - a count the machine
    // would mask away is not the shift the proof arithmetic describes,
    // so the decode fails closed exactly where the flat decoder does.
    let (shr32_rex_b, shr32_rest, shr32_rex_len) = if bytes.first() == Some(&0xc1) {
        (false, bytes, 0usize)
    } else if bytes.len() > 1 && bytes[0] == 0x41 && bytes[1] == 0xc1 {
        (true, &bytes[1..], 1usize)
    } else {
        (false, &[][..], 0usize)
    };
    if shr32_rest.len() >= 3 && shr32_rest[0] == 0xc1 {
        let modrm = shr32_rest[1];
        if modrm & 0xc0 == 0xc0 && (modrm >> 3) & 7 == 5 {
            if let Some(at) = reg_from_encoding((modrm & 7) | if shr32_rex_b { 8 } else { 0 }) {
                let shift = shr32_rest[2];
                if shift == 0 || shift >= 32 {
                    return None;
                }
                if declare(format!("shr {}, {}", reg_text(at), shift)) {
                    return Some((Op::Shr32(at, shift), shr32_rex_len + 3));
                }
            }
        }
    }
    // shr r64, imm8: REX.W c1 /5 - the full-width form whose natural
    // correspondence needs no range premise.  The count discipline is
    // the width-32 one's own reasoning: the unconditional natural
    // correspondence divides by two to the count, so a count the machine
    // masks to nothing is not the division the proof performs.
    if bytes.len() >= 4 && matches!(bytes.first(), Some(&0x48) | Some(&0x49)) && bytes[1] == 0xc1 {
        let modrm = bytes[2];
        if modrm & 0xc0 == 0xc0 && (modrm >> 3) & 7 == 5 {
            if let Some(at) = reg_from_encoding((modrm & 7) | if bytes[0] == 0x49 { 8 } else { 0 })
            {
                let shift = bytes[3];
                if shift == 0 || shift >= 64 {
                    return None;
                }
                if declare(format!("shr {}, {}", reg_text64(at), shift)) {
                    return Some((Op::Shr64(at, shift), 4));
                }
            }
        }
    }
    // and r32, imm8: 83 /4 with the register in the rm field.
    {
        let (rex_b, rest, rex_len) = if matches!(bytes.first(), Some(&0x83) | Some(&0x81)) {
            (false, bytes, 0usize)
        } else if bytes.len() > 1 && bytes[0] == 0x41 && matches!(bytes[1], 0x83 | 0x81) {
            (true, &bytes[1..], 1usize)
        } else {
            (false, &[][..], 0usize)
        };
        if rest.len() >= 3 && rest[0] == 0x83 {
            let modrm = rest[1];
            if modrm & 0xc0 == 0xc0 && (modrm >> 3) & 7 == 4 {
                if let Some(at) = reg_from_encoding((modrm & 7) | if rex_b { 8 } else { 0 }) {
                    let mask = i32::from(rest[2] as i8) as u32;
                    if declare(format!("and {}, {}", reg_text(at), mask)) {
                        return Some((Op::And32Imm(at, mask), rex_len + 3));
                    }
                }
            }
        }
        if rest.len() >= 6 && rest[0] == 0x81 {
            let modrm = rest[1];
            if modrm & 0xc0 == 0xc0 && (modrm >> 3) & 7 == 4 {
                if let Some(at) = reg_from_encoding((modrm & 7) | if rex_b { 8 } else { 0 }) {
                    let mask = u32::from_le_bytes([rest[2], rest[3], rest[4], rest[5]]);
                    if declare(format!("and {}, {}", reg_text(at), mask)) {
                        return Some((Op::And32Imm(at, mask), rex_len + 6));
                    }
                }
            }
        }
    }
    // inc/dec r32: ff /0 and ff /1 with the register in the rm field.  The
    // 64-bit forms of these encodings decode through the portable literal
    // arms; the 32-bit custom vocabulary uses the same operation.
    if bytes.first() == Some(&0xff)
        || (bytes.len() > 1 && (0x40..0x50).contains(&bytes[0]) && bytes[1] == 0xff)
    {
        let (rex_w, rex_b, rest, rex_len) = if bytes[0] == 0xff {
            (false, false, bytes, 0usize)
        } else {
            (bytes[0] & 8 != 0, bytes[0] & 1 != 0, &bytes[1..], 1usize)
        };
        if rest.len() >= 2 && rest[0] == 0xff {
            let modrm = rest[1];
            let group = (modrm >> 3) & 7;
            if modrm & 0xc0 == 0xc0 && (group == 0 || group == 1) {
                if let Some(at) = reg_from_encoding((modrm & 7) | if rex_b { 8 } else { 0 }) {
                    // The operation width is fixed by REX.W, and the declared
                    // form must spell the register in the same width.
                    let name = if rex_w { reg_text64(at) } else { reg_text(at) };
                    let mnemonic = if group == 0 { "inc" } else { "dec" };
                    if declare(format!("{mnemonic} {name}")) {
                        let op = match (group, rex_w) {
                            (0, true) => Op::Inc64(at),
                            (0, false) => Op::Inc32(at),
                            (1, true) => Op::Dec64(at),
                            _ => Op::Dec32(at),
                        };
                        return Some((op, rex_len + 2));
                    }
                }
            }
        }
    }
    // movzx r32, byte [base] and [base+disp8] for input/output bases.
    if let Some((to, base, displacement, size)) = decode_movzx(bytes) {
        let base_text = reg_text64(base);
        let text = if displacement == 0 {
            format!("movzx {}, byte [{}]", reg_text(to), base_text)
        } else {
            format!(
                "movzx {}, byte [{}+{}]",
                reg_text(to),
                base_text,
                displacement
            )
        };
        if declare(text) {
            return Some((
                Op::LoadByte {
                    to,
                    base,
                    displacement,
                },
                size,
            ));
        }
    }
    // mov r32, imm32: the opcode byte embeds the destination encoding.
    if let Some((at, value, size)) = decode_movimm(bytes) {
        if declare(format!("mov {}, {}", reg_text(at), value)) {
            return Some((Op::Imm(at, u64::from(value)), size));
        }
    }
    // mov r64, imm32 (sign-extended): REX.W c7 /0.  The immediate is
    // sign-extended to 64 bits exactly as the hardware does — the model
    // must agree with the real machine for every byte sequence, not only
    // for values below 2^31.
    {
        let rex_b = match bytes.first() {
            Some(0x48) => false,
            Some(0x49) => true,
            _ => None::<bool>.unwrap_or(false),
        };
        let has_rex = matches!(bytes.first(), Some(0x48) | Some(0x49));
        let rest = if has_rex { &bytes[1..] } else { &[][..] };
        if rest.len() >= 6 && rest[0] == 0xc7 {
            let modrm = rest[1];
            if modrm & 0xc0 == 0xc0 && (modrm >> 3) & 7 == 0 {
                let index = (modrm & 7) | if rex_b { 8 } else { 0 };
                if let Some(at) = reg_from_encoding(index) {
                    let value =
                        i32::from_le_bytes([rest[2], rest[3], rest[4], rest[5]]) as i64 as u64;
                    if declare(format!("mov {}, {}", reg_text64(at), value)) {
                        return Some((Op::Imm(at, value), 7));
                    }
                }
            }
        }
    }
    None
}

/// Decode a movzx byte load with an optional REX prefix, handling the
/// modrm memory forms [base] and [base+disp8] for the modeled bases.
fn decode_movzx(bytes: &[u8]) -> Option<(Reg, Reg, i32, usize)> {
    let (rex_r, rex_b, rest) = if bytes.first().is_some_and(|b| (0x40..0x50).contains(b)) {
        let rex = bytes[0];
        if rex & 8 != 0 {
            return None;
        }
        (rex & 4 != 0, rex & 1 != 0, &bytes[1..])
    } else {
        (false, false, bytes)
    };
    if rest.len() < 3 || rest[0] != 0x0f || rest[1] != 0xb6 {
        return None;
    }
    let modrm = rest[2];
    let rex_len = bytes.len() - rest.len();
    let reg = (((modrm >> 3) & 7) | if rex_r { 8 } else { 0 }) as u8;
    let to = reg_from_encoding(reg)?;
    // rm=4 means a SIB byte follows in every addressing mode; the modeled
    // subset implements no SIB encodings, so those byte sequences are not
    // part of the decodable vocabulary at all.
    if modrm & 7 == 4 {
        return None;
    }
    match modrm & 0xc0 {
        // [base] with no displacement, except base encodings that require
        // additional bytes the modeled subset never uses.
        0x00 if (modrm & 7) != 5 => {
            let base = reg_from_encoding((modrm & 7) | if rex_b { 8 } else { 0 })?;
            Some((to, base, 0, rex_len + 3))
        }
        // [base+disp8]: the displacement byte is *signed* — hardware
        // sign-extends it before adding it to the base.
        0x40 => {
            if rest.len() < 4 {
                return None;
            }
            let base = reg_from_encoding((modrm & 7) | if rex_b { 8 } else { 0 })?;
            Some((to, base, rest[3] as i8 as i32, rex_len + 4))
        }
        // [base+disp32] with a little-endian signed displacement.
        0x80 => {
            if rest.len() < 7 {
                return None;
            }
            let base = reg_from_encoding((modrm & 7) | if rex_b { 8 } else { 0 })?;
            let displacement = i32::from_le_bytes([rest[3], rest[4], rest[5], rest[6]]);
            Some((to, base, displacement, rex_len + 7))
        }
        _ => None,
    }
}

/// Decode mov r32, imm32: opcode b8+r with an optional REX.B prefix.
fn decode_movimm(bytes: &[u8]) -> Option<(Reg, u32, usize)> {
    let (rex_b, rest) = if bytes.first().is_some_and(|b| (0x40..0x50).contains(b)) {
        let rex = bytes[0];
        if rex & 8 != 0 || rex & 6 != 0 {
            return None;
        }
        (rex & 1 != 0, &bytes[1..])
    } else {
        (false, bytes)
    };
    if rest.len() < 5 || (rest[0] & 0xf8) != 0xb8 {
        return None;
    }
    let index = (rest[0] & 7) | if rex_b { 8 } else { 0 };
    let at = reg_from_encoding(index)?;
    let value = u32::from_le_bytes([rest[1], rest[2], rest[3], rest[4]]);
    Some((at, value, bytes.len() - rest.len() + 5))
}

/// Development-time probe hook exercised by tests/x86_spec_check.py: decode
/// a byte span through the exact verification decoder for the role.  This
/// exposes no additional power - the decode logic is precisely what artifact
/// verification uses - it only makes the behavior observable to the
/// cross-check harness.
pub fn probe_decode(bytes: &[u8], role: Role) -> Answer<Code> {
    decode(bytes, 0, bytes.len(), role, false)
}

/// Decode one role's span out of an artifact-wide byte array: the program
/// counters stay artifact-absolute exactly as the production multi-entry
/// decode lays them out, so cross-entry call targets resolve the way the
/// linked artifact means them.  `inspect` reaches this through the ELF
/// wrapper; tests constructing artifact bytes directly need the same
/// decode without the container.
#[cfg(test)]
pub(crate) fn decode_span(bytes: &[u8], start: usize, end: usize, role: Role) -> Answer<Code> {
    decode(bytes, start, end, role, false)
}

fn decode(bytes: &[u8], start: usize, end: usize, role: Role, sse2: bool) -> Answer<Code> {
    let mut code = Code::new();
    let mut at = start;
    while at < end {
        let b = &bytes[at..end];
        let (op, size) = match b {
            [0x48, 0x89, 0xf8, ..] => (Op::Mov(Reg::A, Reg::D), 3),
            [0x48, 0x89, 0xc7, ..] => (Op::Mov(Reg::D, Reg::A), 3),
            [0x48, 0x89, 0xfa, ..] => (Op::Mov(Reg::N, Reg::D), 3),
            [0x48, 0x89, 0xd1, ..] => (Op::Mov(Reg::C, Reg::N), 3),
            [0x48, 0x89, 0xc1, ..] => (Op::Mov(Reg::C, Reg::A), 3),
            [0x48, 0x01, 0xf0, ..] => (Op::Add, 3),
            [0x48, 0x29, 0xf0, ..] => (Op::Sub, 3),
            [0x48, 0x85, 0xd2, ..] => (Op::Test(Reg::N), 3),
            [0x48, 0x85, 0xc9, ..] => (Op::Test(Reg::C), 3),
            [0x48, 0xff, 0xc6, ..] => (Op::Inc64(Reg::S), 3),
            [0x48, 0xff, 0xc7, ..] => (Op::Inc64(Reg::D), 3),
            [0x48, 0xff, 0xc2, ..] => (Op::Inc64(Reg::N), 3),
            [0x48, 0xff, 0xca, ..] => (Op::Dec64(Reg::N), 3),
            [0x48, 0xff, 0xcf, ..] => (Op::Dec64(Reg::D), 3),
            [0x48, 0xff, 0xc9, ..] => (Op::Dec64(Reg::C), 3),
            [0x49, 0xff, 0xca, ..] if role.uses_compact_png_crc() => (Op::Dec64(Reg::R10), 3),
            [0x0f, 0xb6, 0x06, ..] => (Op::Load, 3),
            [0x0f, 0xb6, 0x02, ..] if role.is_png_average() => (Op::LoadPreviousA, 3),
            [0x44, 0x0f, 0xb6, 0x06, ..]
                if role.is_png_average() || custom_form(role, "movzx r8d, byte [rsi]") =>
            {
                (Op::LoadInputR8, 4)
            }
            [0x44, 0x0f, 0xb6, 0x07, ..] if role.is_png_average() => (Op::LoadOutputR8, 4),
            [0x88, 0x07, ..] => (Op::Store, 2),
            [0x88, 0x47, displacement, ..]
                if (role.is_crc32() && (1..=3).contains(displacement))
                    || (matches!(role, Role::AvgSpan | Role::PaethSpan) && *displacement == 1)
                    || ((1..=16).contains(displacement)
                        && custom_form(role, "mov byte [rdi+imm8], al")) =>
            {
                (Op::StoreDisp(*displacement), 3)
            }
            [0x02, 0x02, ..] => (Op::AddByte, 2),
            [0x44, 0x01, 0xc0, ..]
                if role.is_png_average() || custom_form(role, "add eax, r8d") =>
            {
                (Op::Add32(Reg::A, Reg::R8), 3)
            }
            [0x83, 0xe1, mask, ..]
                if role.is_crc32() || (role.is_png_idat() || role.is_png_zlib_family()) =>
            {
                // The 83 /4 ib encoding sign-extends its 8-bit immediate to the
                // operand width, so decode it back to the exact machine value.
                (Op::And32Imm(Reg::C, i32::from(*mask as i8) as u32), 3)
            }
            [0x81, 0xe1, a, b, c, d, ..]
                if role.is_crc32() || (role.is_png_idat() || role.is_png_zlib_family()) =>
            {
                (
                    Op::And32Imm(Reg::C, u32::from_le_bytes([*a, *b, *c, *d])),
                    6,
                )
            }
            [0xf7, 0xd9, ..]
                if role.is_crc32()
                    || (role.is_png_idat() || role.is_png_zlib_family())
                    || custom_form(role, "neg ecx") =>
            {
                (Op::Neg32(Reg::C), 2)
            }
            [0xd1, 0xe8, ..]
                if role.is_crc32()
                    || role.is_png_average()
                    || (role.is_png_idat() || role.is_png_zlib_family())
                    || custom_form(role, "shr eax, 1") =>
            {
                (Op::Shr32(Reg::A, 1), 2)
            }
            [0xd1, 0xe9, ..] if custom_form(role, "shr ecx, 1") => (Op::Shr32(Reg::C, 1), 2),
            [0xd1, 0xea, ..] if custom_form(role, "shr edx, 1") => (Op::Shr32(Reg::N, 1), 2),
            [0xc1, 0xe8, shift, ..]
                if (1..32).contains(shift)
                    && (role.is_crc32()
                        || (role.is_png_idat() || role.is_png_zlib_family())
                        || custom_form(role, "shr eax, imm8")) =>
            {
                (Op::Shr32(Reg::A, *shift), 3)
            }
            [0x31, 0xc0, ..]
                if role.is_crc32()
                    || (role.is_png_idat() || role.is_png_zlib_family())
                    || custom_form(role, "xor eax, eax") =>
            {
                (Op::Xor32(Reg::A, Reg::A), 2)
            }
            [0x31, 0xc8, ..]
                if role.is_crc32()
                    || (role.is_png_idat() || role.is_png_zlib_family())
                    || custom_form(role, "xor eax, ecx") =>
            {
                (Op::Xor32(Reg::A, Reg::C), 2)
            }
            [0xf7, 0xd0, ..]
                if role.is_crc32()
                    || (role.is_png_idat() || role.is_png_zlib_family())
                    || custom_form(role, "not eax") =>
            {
                (Op::Not32(Reg::A), 2)
            }
            [0x0f, opcode @ (0x82 | 0x83), a, b, c, d, ..] if matches!(role, Role::Custom(_)) => (
                Op::NearJump(
                    if *opcode == 0x82 {
                        Branch::Below
                    } else {
                        Branch::AboveEqual
                    },
                    target(at + 6, i32::from_le_bytes([*a, *b, *c, *d]) as i64)?,
                ),
                6,
            ),
            [0x0f, opcode @ (0x84 | 0x85), a, b, c, d, ..]
                if role.is_crc32()
                    || role.is_png_nonlinear()
                    || (role.is_png_idat() || role.is_png_zlib_family())
                    || matches!(role, Role::Custom(_)) =>
            {
                (
                    Op::NearJump(
                        if *opcode == 0x84 {
                            Branch::Zero
                        } else {
                            Branch::Nonzero
                        },
                        target(at + 6, i32::from_le_bytes([*a, *b, *c, *d]) as i64)?,
                    ),
                    6,
                )
            }
            [0xe9, a, b, c, d, ..]
                if role.is_crc32()
                    || role.is_png_nonlinear()
                    || (role.is_png_idat() || role.is_png_zlib_family())
                    || matches!(role, Role::Custom(_)) =>
            {
                (
                    Op::NearJump(
                        Branch::Always,
                        target(at + 5, i32::from_le_bytes([*a, *b, *c, *d]) as i64)?,
                    ),
                    5,
                )
            }
            [0x51 | 0x52 | 0x56 | 0x57 | 0x59 | 0x5a | 0x5e | 0x5f, ..] => {
                let reg = match b[0] & 7 {
                    1 => Reg::C,
                    2 => Reg::N,
                    3 => Reg::B,
                    6 => Reg::S,
                    _ => Reg::D,
                };
                (
                    if b[0] & 8 == 0 {
                        Op::Push(reg)
                    } else {
                        Op::Pop(reg)
                    },
                    1,
                )
            }
            [0x74 | 0x75, disp, ..] => (
                Op::Jump(b[0] == 0x74, target(at + 2, *disp as i8 as i64)?),
                2,
            ),
            [0xe8, a, b, c, d, ..] => (
                Op::Call(target(at + 5, i32::from_le_bytes([*a, *b, *c, *d]) as i64)?),
                5,
            ),
            [0xb8 | 0xbe | 0xbf, a, c, d, e, ..]
                if !(role.is_zlib_stored()
                    || (role.is_png_idat() || role.is_png_zlib_family())) =>
            {
                let reg = match b[0] {
                    0xb8 => Reg::A,
                    0xbe => Reg::S,
                    _ => Reg::D,
                };
                (
                    Op::Imm(reg, u64::from(u32::from_le_bytes([*a, *c, *d, *e]))),
                    5,
                )
            }
            [0xc3, ..] => (Op::Ret, 1),
            [0x0f, 0x05, ..] => (Op::Syscall, 2),
            [0x90, ..] => (Op::Nop, 1),
            [0x72 | 0xeb, displacement, ..] if sse2 && role == Role::UpSpan => (
                Op::VectorJump {
                    below: b[0] == 0x72,
                    to: target(at + 2, *displacement as i8 as i64)?,
                },
                2,
            ),
            [opcode @ (0xb8 | 0xb9 | 0xba), a, x, c, d, ..]
                if role.is_zlib_stored() || (role.is_png_idat() || role.is_png_zlib_family()) =>
            {
                (
                    Op::Imm(
                        match opcode {
                            0xb8 => Reg::A,
                            0xb9 => Reg::C,
                            _ => Reg::N,
                        },
                        u64::from(u32::from_le_bytes([*a, *x, *c, *d])),
                    ),
                    5,
                )
            }
            [0x41, 0xb8, a, x, c, d, ..] if role.uses_compact_png_crc() => (
                Op::Imm(Reg::R8, u64::from(u32::from_le_bytes([*a, *x, *c, *d]))),
                6,
            ),
            [0x41, opcode @ (0xba | 0xbb), a, x, c, d, ..]
                if role.is_zlib_stored() || (role.is_png_idat() || role.is_png_zlib_family()) =>
            {
                (
                    Op::Imm(
                        if *opcode == 0xba { Reg::R10 } else { Reg::R11 },
                        u64::from(u32::from_le_bytes([*a, *x, *c, *d])),
                    ),
                    6,
                )
            }
            _ if role.is_zlib_stored() || (role.is_png_idat() || role.is_png_zlib_family()) => {
                if let Some((_, prefix, op)) = ZLIB_INSTRUCTIONS
                    .iter()
                    .find(|(_, prefix, _)| b.starts_with(prefix))
                {
                    (op.clone(), prefix.len())
                } else if (role.is_png_image_up_paeth_rows2_zlib()
                    || role.is_png_image_sub_paeth_rows2_zlib()
                    || role.is_png_image_avg_paeth_rows2_zlib()
                    || role.is_png_image_paeth_paeth_rows2_zlib())
                    && let Some((_, prefix, op)) = PAETH_INSTRUCTIONS
                        .iter()
                        .find(|(_, prefix, _)| b.starts_with(prefix))
                {
                    (op.clone(), prefix.len())
                } else {
                    return Err(format!("unsupported zlib instruction at file byte {at}"));
                }
            }
            _ if role.is_png_paeth() => PAETH_INSTRUCTIONS
                .iter()
                .find(|(_, prefix, _)| b.starts_with(prefix))
                .map(|(_, prefix, op)| (op.clone(), prefix.len()))
                .ok_or_else(|| format!("unsupported Paeth instruction at file byte {at}"))?,
            _ if sse2 && role == Role::UpSpan => SSE2
                .iter()
                .find(|(_, prefix, _)| b.starts_with(prefix))
                .map(|(_, prefix, op)| (op.clone(), prefix.len()))
                .ok_or_else(|| format!("unsupported SSE2 instruction at file byte {at}"))?,
            _ if role.is_stream() => decode_stream(b, at)?,
            _ if matches!(role, Role::Custom(_)) => match decode_custom_family(b, role) {
                Some((op, size)) => (op, size),
                None => {
                    return Err(format!(
                        "unsupported x86-64 encoding at file byte {at}: {}",
                        hex(&b[..b.len().min(6)])
                    ));
                }
            },
            _ => {
                return Err(format!(
                    "unsupported x86-64 encoding at file byte {at}: {}",
                    hex(&b[..b.len().min(6)])
                ));
            }
        };
        code.insert(at, (op, at + size));
        at += size;
    }
    for (at, (op, _)) in &code {
        if let Op::Jump(_, to) | Op::NearJump(_, to) | Op::VectorJump { to, .. } = op {
            require(
                code.contains_key(to),
                format!("branch at file byte {at} leaves the entry or targets an operand"),
            )?;
        }
    }
    Ok(code)
}

fn decode_stream(bytes: &[u8], at: usize) -> Answer<(Op, usize)> {
    for &(_, branch) in STREAM_BRANCHES {
        let prefix = branch.encoding();
        if let Some(operand) = bytes.strip_prefix(prefix) {
            let data = operand.get(..4).ok_or("truncated x86-64 branch")?;
            let size = prefix.len() + 4;
            let displacement = i32::from_le_bytes(data.try_into().unwrap());
            return Ok((
                Op::NearJump(branch, target(at + size, i64::from(displacement))?),
                size,
            ));
        }
    }
    STREAM_INSTRUCTIONS
        .iter()
        .find_map(|&(name, encoding)| {
            bytes
                .starts_with(encoding)
                .then_some((Op::Stream(name), encoding.len()))
        })
        .ok_or_else(|| format!("unsupported stream instruction at file byte {at}"))
}

enum Encoded<'a> {
    Bytes(Vec<u8>),
    Jump(u8, &'a str),
    NearJump(Branch, &'a str),
    Call(Role),
}

impl Encoded<'_> {
    fn len(&self) -> usize {
        match self {
            Self::Bytes(b) => b.len(),
            Self::Jump(..) => 2,
            Self::NearJump(branch, _) => branch.encoding().len() + 4,
            Self::Call(_) => 5,
        }
    }
}

fn zlib_imm(text: &str) -> Option<Vec<u8>> {
    let (register, value) = text.strip_prefix("mov ")?.split_once(", ")?;
    let value = value.parse::<u32>().ok()?;
    let mut out = match register {
        "eax" => vec![0xb8],
        "ecx" => vec![0xb9],
        "edx" => vec![0xba],
        "r8d" => vec![0x41, 0xb8],
        "r10d" => vec![0x41, 0xba],
        "r11d" => vec![0x41, 0xbb],
        _ => return None,
    };
    out.extend(value.to_le_bytes());
    Some(out)
}

fn instruction(text: &str, role: Role, sse2: bool) -> Answer<Encoded<'_>> {
    if let Role::Custom(_) = role {
        // Custom entries encode exactly the forms they declare.  The shared
        // tables supply the canonical encodings; table membership alone is
        // never sufficient - the form must be declared by the entry.
        for table in [ZLIB_INSTRUCTIONS, PAETH_INSTRUCTIONS] {
            if let Some((_, encoding, _)) = table.iter().find(|(name, _, _)| text == *name) {
                require(
                    custom_form(role, text),
                    format!("instruction {text} is not declared by this entry"),
                )?;
                return Ok(Encoded::Bytes(encoding.to_vec()));
            }
        }
        if let Some(value) = text.strip_prefix("shr eax, ") {
            let shift = value
                .parse::<u8>()
                .map_err(|_| "invalid eax shift count".to_owned())?;
            require((1..32).contains(&shift), "unsupported eax shift count")?;
            if shift == 1 {
                require(
                    custom_form(role, "shr eax, 1"),
                    "instruction shr eax, 1 is not declared by this entry",
                )?;
                return Ok(Encoded::Bytes(vec![0xd1, 0xe8]));
            }
            require(
                custom_form(role, "shr eax, imm8"),
                "instruction shr eax, imm8 is not declared by this entry",
            )?;
            return Ok(Encoded::Bytes(vec![0xc1, 0xe8, shift]));
        }
        for (name, byte, form) in [
            ("shr ecx, 1", 0xe9u8, "shr ecx, 1"),
            ("shr edx, 1", 0xeau8, "shr edx, 1"),
        ] {
            if text == name {
                require(
                    custom_form(role, form),
                    "instruction shift form is not declared by this entry",
                )?;
                return Ok(Encoded::Bytes(vec![0xd1, byte]));
            }
        }
    }
    if role.is_zlib_stored() || (role.is_png_idat() || role.is_png_zlib_family()) {
        if let Some(bytes) = zlib_imm(text) {
            require(
                !text.starts_with("mov r8d, ") || role.uses_compact_png_crc(),
                "mov r8d imm32 is limited to compact PNG CRC roles",
            )?;
            return Ok(Encoded::Bytes(bytes));
        }
        if let Some((_, encoding, _)) = ZLIB_INSTRUCTIONS.iter().find(|(name, _, _)| text == *name)
        {
            require(
                text != "dec r10" || role.uses_compact_png_crc(),
                "dec r10 is limited to compact PNG CRC roles",
            )?;
            return Ok(Encoded::Bytes(encoding.to_vec()));
        }
    }
    if (role.is_png_paeth()
        || (role.is_png_image_up_paeth_rows2_zlib()
            || role.is_png_image_sub_paeth_rows2_zlib()
            || role.is_png_image_avg_paeth_rows2_zlib()
            || role.is_png_image_paeth_paeth_rows2_zlib()))
        && let Some((_, encoding, _)) = PAETH_INSTRUCTIONS.iter().find(|(name, _, _)| text == *name)
    {
        return Ok(Encoded::Bytes(encoding.to_vec()));
    }
    if sse2 && role == Role::UpSpan {
        if let Some((_, encoding, _)) = SSE2.iter().find(|(name, _, _)| text == *name) {
            return Ok(Encoded::Bytes(encoding.to_vec()));
        }
        if let Some(label) = text.strip_prefix("jb ") {
            return Ok(Encoded::Jump(0x72, label));
        }
        if let Some(label) = text.strip_prefix("jmp ") {
            return Ok(Encoded::Jump(0xeb, label));
        }
    }
    if role.is_crc32()
        || role.is_png_nonlinear()
        || (role.is_png_idat() || role.is_png_zlib_family())
        || matches!(role, Role::Custom(_))
    {
        if let Some(label) = text.strip_prefix("jz near ") {
            return Ok(Encoded::NearJump(Branch::Zero, label));
        }
        if let Some(label) = text.strip_prefix("jnz near ") {
            return Ok(Encoded::NearJump(Branch::Nonzero, label));
        }
        if let Some(label) = text.strip_prefix("jb near ") {
            return Ok(Encoded::NearJump(Branch::Below, label));
        }
        if let Some(label) = text.strip_prefix("jae near ") {
            return Ok(Encoded::NearJump(Branch::AboveEqual, label));
        }
        if let Some(label) = text.strip_prefix("jmp near ") {
            return Ok(Encoded::NearJump(Branch::Always, label));
        }
    }
    if role.is_stream() {
        for &(mnemonic, branch) in STREAM_BRANCHES {
            if let Some(label) = text.strip_prefix(mnemonic) {
                return Ok(Encoded::NearJump(branch, label));
            }
        }
        if let Some(&(_, bytes)) = STREAM_INSTRUCTIONS.iter().find(|&&(name, _)| name == text) {
            return Ok(Encoded::Bytes(bytes.to_vec()));
        }
    }
    let bytes: &[u8] = match text {
        "mov rax, rdi" => &[0x48, 0x89, 0xf8],
        "mov rdi, rax" => &[0x48, 0x89, 0xc7],
        "mov rdx, rdi" => &[0x48, 0x89, 0xfa],
        "mov rcx, rdx" => &[0x48, 0x89, 0xd1],
        "mov rcx, rax" => &[0x48, 0x89, 0xc1],
        "add rax, rsi" => &[0x48, 0x01, 0xf0],
        "sub rax, rsi" => &[0x48, 0x29, 0xf0],
        "test rdx, rdx" => &[0x48, 0x85, 0xd2],
        "test rcx, rcx" => &[0x48, 0x85, 0xc9],
        "inc rsi" => &[0x48, 0xff, 0xc6],
        "inc rdi" => &[0x48, 0xff, 0xc7],
        "inc rdx" => &[0x48, 0xff, 0xc2],
        "dec rdx" => &[0x48, 0xff, 0xca],
        "dec rdi" => &[0x48, 0xff, 0xcf],
        "dec rcx" => &[0x48, 0xff, 0xc9],
        "movzx eax, byte [rsi]" => &[0x0f, 0xb6, 0x06],
        "movzx eax, byte [rdx]" if role.is_png_average() => &[0x0f, 0xb6, 0x02],
        "movzx r8d, byte [rsi]"
            if role.is_png_average() || custom_form(role, "movzx r8d, byte [rsi]") =>
        {
            &[0x44, 0x0f, 0xb6, 0x06]
        }
        "movzx r8d, byte [rdi]" if role.is_png_average() => &[0x44, 0x0f, 0xb6, 0x07],
        "mov byte [rdi], al" => &[0x88, 0x07],
        "add al, byte [rdx]" => &[0x02, 0x02],
        "add eax, r8d" if role.is_png_average() || custom_form(role, "add eax, r8d") => {
            &[0x44, 0x01, 0xc0]
        }
        "and ecx, 1"
            if role.is_crc32()
                || (role.is_png_idat() || role.is_png_zlib_family())
                || custom_form(role, "and ecx, 1") =>
        {
            &[0x83, 0xe1, 0x01]
        }
        "neg ecx"
            if role.is_crc32()
                || (role.is_png_idat() || role.is_png_zlib_family())
                || custom_form(role, "neg ecx") =>
        {
            &[0xf7, 0xd9]
        }
        "shr eax, 1"
            if role.is_crc32()
                || role.is_png_average()
                || (role.is_png_idat() || role.is_png_zlib_family())
                || custom_form(role, "shr eax, 1") =>
        {
            &[0xd1, 0xe8]
        }
        "xor eax, ecx"
            if role.is_crc32()
                || (role.is_png_idat() || role.is_png_zlib_family())
                || custom_form(role, "xor eax, ecx") =>
        {
            &[0x31, 0xc8]
        }
        "not eax"
            if role.is_crc32()
                || (role.is_png_idat() || role.is_png_zlib_family())
                || custom_form(role, "not eax") =>
        {
            &[0xf7, 0xd0]
        }
        "mov byte [rdi+1], al"
            if matches!(
                role,
                Role::Crc32Span | Role::Crc32ChunkSpan | Role::AvgSpan | Role::PaethSpan
            ) =>
        {
            &[0x88, 0x47, 0x01]
        }
        "mov byte [rdi+2], al" if role.is_crc32() => &[0x88, 0x47, 0x02],
        "mov byte [rdi+3], al" if role.is_crc32() => &[0x88, 0x47, 0x03],
        "push rcx" => &[0x51],
        "push rbx" => &[0x53],
        "push rdx" => &[0x52],
        "push rsi" => &[0x56],
        "push rdi" => &[0x57],
        "pop rcx" => &[0x59],
        "pop rbx" => &[0x5b],
        "pop rdx" => &[0x5a],
        "pop rsi" => &[0x5e],
        "pop rdi" => &[0x5f],
        "ret" => &[0xc3],
        "syscall" => &[0x0f, 0x05],
        "nop" => &[0x90],
        _ => {
            if let Some(label) = text.strip_prefix("jz ") {
                return Ok(Encoded::Jump(0x74, label));
            }
            if let Some(label) = text.strip_prefix("jnz ") {
                return Ok(Encoded::Jump(0x75, label));
            }
            if let Some(name) = text.strip_prefix("call ") {
                if let Ok(role) = Role::parse(name) {
                    return Ok(Encoded::Call(role));
                }
                // Custom entries are call targets inside their own
                // package: the registry resolves them scoped to the
                // package being built, so same-named entries elsewhere
                // can never be picked up.
                if crate::registry::entry(name).is_some() {
                    return Ok(Encoded::Call(Role::Custom(crate::common::intern(name))));
                }
                return Err(format!("unknown call target {name}"));
            }
            if role.is_crc32() || (role.is_png_idat() || role.is_png_zlib_family()) {
                if let Some(value) = text.strip_prefix("and ecx, ") {
                    let value = value
                        .parse::<u32>()
                        .map_err(|_| "invalid ecx mask imm32".to_owned())?;
                    let mut result = vec![0x81, 0xe1];
                    result.extend(value.to_le_bytes());
                    return Ok(Encoded::Bytes(result));
                }
                if let Some(value) = text.strip_prefix("shr eax, ") {
                    let shift = value
                        .parse::<u8>()
                        .map_err(|_| "invalid eax shift count".to_owned())?;
                    require((2..32).contains(&shift), "unsupported eax shift count")?;
                    return Ok(Encoded::Bytes(vec![0xc1, 0xe8, shift]));
                }
            }
            for (register, opcode) in [("edi", 0xbf), ("esi", 0xbe), ("eax", 0xb8)] {
                if let Some(value) = text.strip_prefix(&format!("mov {register}, ")) {
                    if let Ok(value) = value.parse::<u32>() {
                        let mut result = vec![opcode];
                        result.extend(value.to_le_bytes());
                        return Ok(Encoded::Bytes(result));
                    }
                }
            }
            if matches!(role, Role::Custom(_)) {
                if let Some(bytes) = encode_custom_family(text, role) {
                    return Ok(Encoded::Bytes(bytes));
                }
            }
            return Err(format!("unsupported x86-64 instruction {text}"));
        }
    };
    Ok(Encoded::Bytes(bytes.to_vec()))
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub(crate) struct CallRelocation {
    /// Offset of the immutable little-endian displacement field within the
    /// fragment text. This is one byte after the `e8` call opcode.
    pub offset: usize,
    pub target: Role,
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub(crate) struct Fragment {
    pub text: Vec<u8>,
    pub spans: BTreeMap<Role, (usize, usize)>,
    pub relocations: Vec<CallRelocation>,
}

struct Body<'a> {
    instructions: Vec<(&'a Line, Encoded<'a>)>,
    labels: BTreeMap<&'a str, usize>,
    size: usize,
}

impl<'a> Body<'a> {
    fn parse(lines: &'a [Line], role: Role, sse2: bool) -> Answer<Self> {
        let mut body = Self {
            instructions: Vec::new(),
            labels: BTreeMap::new(),
            size: 0,
        };
        for line in lines {
            if let Some(label) = line.text.strip_suffix(':') {
                require(
                    !label.is_empty()
                        && label
                            .bytes()
                            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                        && line.exact.is_none()
                        && body.labels.insert(label, body.size).is_none(),
                    "invalid or duplicate label",
                )?;
            } else {
                let op = instruction(&line.text, role, sse2)
                    .map_err(|e| format!("line {}: {e}", line.number))?;
                body.size += op.len();
                body.instructions.push((line, op));
            }
        }
        require(
            body.size <= 4096,
            format!(
                "native entry exceeds 4096 bytes: {} bytes in {}",
                body.size,
                role.name()
            ),
        )?;
        require(body.size > 0, "empty native entry")?;
        Ok(body)
    }

    fn link(&self, at: usize, symbols: &BTreeMap<Role, (usize, usize)>) -> Answer<Vec<u8>> {
        let mut result = Vec::with_capacity(self.size);
        for (line, encoded) in &self.instructions {
            let pos = result.len();
            let bytes = match encoded {
                Encoded::Bytes(b) => b.clone(),
                Encoded::Jump(op, label) => {
                    let dest = self
                        .labels
                        .get(label)
                        .ok_or_else(|| format!("unresolved label {label}"))?;
                    let disp = i8::try_from(*dest as i64 - (pos + 2) as i64)
                        .map_err(|_| "short branch outside rel8 range")?;
                    vec![*op, disp as u8]
                }
                Encoded::NearJump(branch, label) => {
                    let dest = self
                        .labels
                        .get(label)
                        .ok_or_else(|| format!("unresolved label {label}"))?;
                    let disp = i32::try_from(*dest as i64 - (pos + encoded.len()) as i64)
                        .map_err(|_| "branch outside rel32 range")?;
                    [branch.encoding(), &disp.to_le_bytes()].concat()
                }
                Encoded::Call(role) => {
                    let (dest, _) = symbols.get(role).ok_or("unresolved call")?;
                    let disp = i32::try_from(*dest as i64 - (at + pos + 5) as i64)
                        .map_err(|_| "call outside rel32 range")?;
                    [vec![0xe8], disp.to_le_bytes().to_vec()].concat()
                }
            };
            source::exact(line, &bytes)?;
            result.extend(bytes);
        }
        Ok(result)
    }

    /// Encode this body for a relocatable fragment. Role calls are emitted in
    /// the canonical open-object form `e8 00 00 00 00`; the returned offsets
    /// identify the four displacement bytes, not the opcode. Exact-encoding
    /// annotations therefore constrain those zero object bytes in this mode.
    fn link_unresolved(&self) -> Answer<(Vec<u8>, Vec<CallRelocation>)> {
        let mut result = Vec::with_capacity(self.size);
        let mut relocations = Vec::new();
        for (line, encoded) in &self.instructions {
            let pos = result.len();
            let bytes = match encoded {
                Encoded::Bytes(b) => b.clone(),
                Encoded::Jump(op, label) => {
                    let dest = self
                        .labels
                        .get(label)
                        .ok_or_else(|| format!("unresolved label {label}"))?;
                    let disp = i8::try_from(*dest as i64 - (pos + 2) as i64)
                        .map_err(|_| "short branch outside rel8 range")?;
                    vec![*op, disp as u8]
                }
                Encoded::NearJump(branch, label) => {
                    let dest = self
                        .labels
                        .get(label)
                        .ok_or_else(|| format!("unresolved label {label}"))?;
                    let disp = i32::try_from(*dest as i64 - (pos + encoded.len()) as i64)
                        .map_err(|_| "branch outside rel32 range")?;
                    [branch.encoding(), &disp.to_le_bytes()].concat()
                }
                Encoded::Call(role) => {
                    relocations.push(CallRelocation {
                        offset: pos + 1,
                        target: *role,
                    });
                    vec![0xe8, 0, 0, 0, 0]
                }
            };
            source::exact(line, &bytes)?;
            result.extend(bytes);
        }
        Ok((result, relocations))
    }
}

pub(crate) fn link_text(
    package: &Package,
    origin: usize,
    startup: bool,
) -> Answer<(Vec<u8>, BTreeMap<Role, (usize, usize)>, BuildTiming)> {
    let measuring = Span::start();
    let mut bodies = BTreeMap::new();
    for role in package
        .stage
        .roles(Target::Native)
        .into_iter()
        .filter(|role| startup || *role != Role::Start)
    {
        let body = Body::parse(
            &package.entries[&(Target::Native, role)],
            role,
            package.stage.has_sse2(),
        )?;
        bodies.insert(role, body);
    }
    let encode = measuring.finish();
    let measuring = Span::start();
    let mut symbols = BTreeMap::new();
    let mut end = origin;
    for (&role, body) in &bodies {
        symbols.insert(role, (end, end + body.size));
        end += body.size;
    }
    let mut text = Vec::with_capacity(end - origin);
    for (role, body) in &bodies {
        text.extend(body.link(symbols[role].0, &symbols)?);
    }
    Ok((
        text,
        symbols,
        BuildTiming {
            encode,
            link: measuring.finish(),
        },
    ))
}

pub(crate) fn encode_fragment(
    package: &Package,
    roles: &[Role],
    allow_start: bool,
) -> Answer<Fragment> {
    require(!roles.is_empty(), "fragment requires at least one role")?;
    // Preserve the caller's canonical profile order rather than re-sorting by
    // the unrelated `Role` enum declaration order. For both current profiles
    // those orders agree, but object layout is a profile contract.
    let mut bodies: Vec<(Role, Body)> = Vec::new();
    for &role in roles {
        require(
            allow_start || role != Role::Start,
            "relocatable fragments cannot contain start in this profile",
        )?;
        require(
            !bodies.iter().any(|(existing, _)| *existing == role),
            "duplicate fragment role",
        )?;
        let lines = package
            .entries
            .get(&(Target::Native, role))
            .ok_or_else(|| format!("missing native implementation for {}", role.name()))?;
        bodies.push((role, Body::parse(lines, role, package.stage.has_sse2())?));
    }
    let mut text = Vec::new();
    let mut spans = BTreeMap::new();
    let mut relocations = Vec::new();
    for (role, body) in &bodies {
        let base = text.len();
        let (bytes, mut calls) = body.link_unresolved()?;
        text.extend(bytes);
        spans.insert(*role, (base, text.len()));
        for call in &mut calls {
            call.offset += base;
        }
        relocations.extend(calls);
    }
    Ok(Fragment {
        text,
        spans,
        relocations,
    })
}

/// Decode fragment role bodies and return every zero-displacement call's
/// displacement-field offset. A nonzero direct-call operand is not valid in
/// the open relocatable representation, even if it happens to decode to a
/// plausible in-fragment target.
pub(crate) fn unresolved_call_fields(
    bytes: &[u8],
    spans: &BTreeMap<Role, (usize, usize)>,
    stage: Stage,
) -> Answer<Vec<usize>> {
    let mut result = Vec::new();
    for (&role, &(start, end)) in spans {
        let code = decode(bytes, start, end, role, stage.has_sse2())?;
        for (at, (op, next)) in code {
            if let Op::Call(_) = op {
                require(
                    next == at + 5 && bytes[at + 1..at + 5] == [0; 4],
                    format!("direct call at fragment byte {at} is not in canonical zero form"),
                )?;
                result.push(at + 1);
            }
        }
    }
    result.sort_unstable();
    Ok(result)
}

/// Wrap already linked text in the ordinary fixed-RX x86-64 Linux executable
/// carrier. Keeping this construction shared makes object composition produce
/// exactly the same final bytes as a monolithic `build`.
pub(crate) fn fixed_rx_executable(text: &[u8]) -> Vec<u8> {
    let end = TEXT + text.len();
    let mut file = Vec::with_capacity(end);
    file.extend(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0");
    file.extend(2u16.to_le_bytes());
    file.extend(62u16.to_le_bytes());
    file.extend(1u32.to_le_bytes());
    file.extend((BASE + TEXT as u64).to_le_bytes());
    file.extend(64u64.to_le_bytes());
    file.extend(0u64.to_le_bytes());
    file.extend(0u32.to_le_bytes());
    for word in [64u16, 56, 1, 0, 0, 0] {
        file.extend(word.to_le_bytes());
    }
    file.extend(1u32.to_le_bytes());
    file.extend(5u32.to_le_bytes());
    for word in [0, BASE, BASE, end as u64, end as u64, 4096] {
        file.extend(word.to_le_bytes());
    }
    file.extend(text);
    file
}

pub fn link(package: &Package) -> Answer<(Vec<u8>, BTreeMap<Role, (usize, usize)>, BuildTiming)> {
    let (text, symbols, mut timing) = link_text(package, TEXT, true)?;
    let measuring = Span::start();
    let file = fixed_rx_executable(&text);
    timing.link = timing.link.then(measuring.finish());
    Ok((file, symbols, timing))
}

pub fn inspect(
    bytes: &[u8],
    spans: &BTreeMap<Role, (usize, usize)>,
    stage: Stage,
) -> Answer<BTreeMap<Role, Code>> {
    let roles = stage.roles(Target::Native);
    require(
        bytes.len() >= TEXT && bytes.len() <= TEXT + roles.len() * 4096,
        "invalid ELF length",
    )?;
    let u16_at = |i| u16::from_le_bytes(bytes[i..i + 2].try_into().unwrap());
    let u32_at = |i| u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap());
    let u64_at = |i| u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap());
    require(
        &bytes[..16] == b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0"
            && u16_at(16) == 2
            && u16_at(18) == 62
            && u32_at(20) == 1
            && u64_at(32) == 64
            && u64_at(40) == 0
            && u32_at(48) == 0
            && u16_at(52) == 64
            && u16_at(54) == 56
            && u16_at(56) == 1
            && bytes[58..64] == [0; 6],
        "unsupported ELF header",
    )?;
    require(
        u32_at(64) == 1
            && u32_at(68) == 5
            && u64_at(72) == 0
            && u64_at(80) == BASE
            && u64_at(88) == BASE
            && u64_at(96) == bytes.len() as u64
            && u64_at(104) == u64_at(96)
            && u64_at(112) == 4096,
        "unsupported ELF load conditions",
    )?;
    require(
        u64_at(24) == BASE + TEXT as u64,
        "incorrect ELF startup address",
    )?;
    inspect_text(bytes, spans, stage, TEXT..bytes.len(), true)
}

pub(crate) fn inspect_text(
    bytes: &[u8],
    spans: &BTreeMap<Role, (usize, usize)>,
    stage: Stage,
    text: std::ops::Range<usize>,
    startup: bool,
) -> Answer<BTreeMap<Role, Code>> {
    let roles: Vec<_> = stage
        .roles(Target::Native)
        .into_iter()
        .filter(|role| startup || *role != Role::Start)
        .collect();
    require(
        text.start <= text.end && text.end <= bytes.len() && spans.len() == roles.len(),
        "incorrect component text range or entry set",
    )?;
    let mut out = BTreeMap::new();
    let mut cursor = text.start;
    for role in roles {
        let &(start, end) = spans.get(&role).ok_or("missing ELF entry")?;
        require(
            start == cursor && end > start && end <= text.end && end - start <= 4096,
            "ELF entry ranges must cover the loaded code consecutively",
        )?;
        out.insert(role, decode(bytes, start, end, role, stage.has_sse2())?);
        cursor = end;
    }
    if stage.has_sse2() {
        require(
            out[&Role::UpSpan]
                .values()
                .any(|(op, _)| *op == Op::VectorStore),
            "SSE2 profile requires an executable vector store in up_span",
        )?;
    }
    require(cursor == text.end, "unidentified executable bytes")?;
    for (role, code) in &out {
        for (at, (op, _)) in code {
            if let Op::Call(to) = op {
                let allowed = match role {
                    Role::Start => *to == spans[&Role::Add].0,
                    Role::UpCommit => [Role::UpSpan, Role::Copy]
                        .into_iter()
                        .any(|callee| *to == spans[&callee].0),
                    Role::Png2Span => [Role::SubSpan, Role::PaethSpan]
                        .into_iter()
                        .any(|callee| *to == spans[&callee].0),
                    Role::UpStep => *to == spans[&Role::UpCommit].0,
                    // Custom entries compose within their own package: the
                    // exact-target discipline is enforced by the
                    // compositional audit (span starts only, effects
                    // established by the callee's own certificate), so the
                    // loader admits the shape rather than re-deciding it.
                    Role::Custom(_) => spans
                        .keys()
                        .any(|target| matches!(target, Role::Custom(_)) && spans[target].0 == *to),
                    _ => false,
                };
                require(allowed, format!("unapproved call target at file byte {at}"))?;
            }
            if matches!(op, Op::Push(_) | Op::Pop(_)) {
                require(
                    matches!(*role, Role::UpCommit | Role::Png2Span | Role::Custom(_)),
                    format!("unapproved stack operation at file byte {at}"),
                )?;
            }
            if *op == Op::Syscall {
                require(
                    *role == Role::Start,
                    format!("syscall outside startup at file byte {at}"),
                )?;
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    /// Encode every width/register/displacement combination of the
    /// algorithmic custom families through the real `encode_custom_family`
    /// path and check that an independent decoder reads the emitted bytes as
    /// the same instruction the source text spells.  Covers the inc/dec
    /// operation widths and the signed/extended displacement classes whose
    /// mismatch the follow-up review reproduced.
    #[test]
    fn custom_family_matches_independent_decoder() {
        use iced_x86::{Decoder, DecoderOptions, Formatter, NasmFormatter};

        let mut forms: Vec<String> = Vec::new();
        let wide64 = [
            "rax", "rcx", "rdx", "rbx", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13",
            "r14", "r15",
        ];
        let narrow32 = [
            "eax", "ecx", "edx", "ebx", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d",
            "r14d", "r15d",
        ];
        for mnemonic in ["inc", "dec"] {
            for reg in wide64.iter().chain(narrow32.iter()) {
                forms.push(format!("{mnemonic} {reg}"));
            }
        }
        for reg in narrow32.iter().chain(wide64.iter()) {
            let count = if reg.ends_with('d')
                || matches!(*reg, "eax" | "ecx" | "edx" | "ebx" | "esi" | "edi")
            {
                31
            } else {
                63
            };
            forms.push(format!("shr {reg}, 1"));
            forms.push(format!("shr {reg}, {count}"));
        }
        // eax shift counts above one normalize to the imm8 wildcard -
        // the historical declared shape the pipeline derives - so the
        // declaration list carries the wildcard exactly as a real
        // contract set would.
        forms.push("shr eax, imm8".to_string());
        let movzx_cases: &[&str] = &[
            "movzx eax, byte [rsi]",
            "movzx eax, byte [rsi+1]",
            "movzx eax, byte [rsi+127]",
            "movzx eax, byte [rsi+128]",
            "movzx eax, byte [rsi+4096]",
            "movzx eax, byte [rdi+16]",
            "movzx edx, byte [rdx+13]",
            "movzx r8d, byte [r9+5]",
            "movzx eax, byte [r13]",
            "movzx eax, byte [r13+200]",
        ];
        for form in movzx_cases {
            forms.push((*form).to_string());
        }
        forms.push("movzx eax, byte [r12]".to_string());
        forms.push("movzx eax, byte [r12+8]".to_string());
        let spec_text = "length 4..=8
abi output-input-len
output[0] = trunc8(const32(0))
";
        let package = crate::registry::CustomPackage {
            name: "amber-crosscheck-fixture",
            entries: vec![crate::registry::CustomEntry {
                name: "crosscheck_fixture",
                contract: "crosscheck.fixture.v1",
                spec: crate::spec::parse_spec(spec_text).expect("fixture spec parses"),
                spec_text: spec_text.to_string(),
                native_forms: forms.clone(),
                wasm_forms: Vec::new(),
            }],
            targets: vec![crate::common::Target::Native],
        };
        crate::registry::register_package(package).expect("fixture registers");
        let role = Role::Custom("crosscheck_fixture");

        fn normalize(text: &str) -> String {
            let mut out = String::new();
            for token in text.to_ascii_lowercase().split([',', ' ', '+', '[', ']']) {
                if token.is_empty() {
                    continue;
                }
                let value = if let Some(hex) = token.strip_prefix("0x") {
                    u64::from_str_radix(hex, 16).ok()
                } else if token.len() > 1 && token.ends_with('h') {
                    u64::from_str_radix(&token[..token.len() - 1], 16).ok()
                } else if token.chars().all(|c| c.is_ascii_digit()) && !token.is_empty() {
                    token.parse::<u64>().ok()
                } else {
                    None
                };
                if let Some(v) = value {
                    out.push_str(&v.to_string());
                } else {
                    out.push_str(token);
                }
            }
            out
        }
        let mut checked = 0;
        for form in forms.iter().filter(|form| {
            !form.contains("[r12]") && !form.contains("[r12+") && !form.contains("imm8")
        }) {
            let bytes = encode_custom_family(form, role)
                .unwrap_or_else(|| panic!("{form}: custom encoder accepts the declared form"));
            let mut decoder = Decoder::new(64, &bytes, DecoderOptions::NONE);
            let mut formatter = NasmFormatter::new();
            let mut disassembly = String::new();
            let mut count = 0;
            for instruction in decoder.iter() {
                formatter.format(&instruction, &mut disassembly);
                count += 1;
            }
            assert_eq!(count, 1, "{form}: exactly one instruction");
            let strip_sizes = |text: &str| {
                normalize(text)
                    .replace("byte", "")
                    .replace("qword", "")
                    .replace("dword", "")
                    .replace("word", "")
            };
            assert_eq!(
                strip_sizes(&disassembly),
                strip_sizes(form),
                "{form}: independent decoder reads `{disassembly}`"
            );
            // The bytes must also decode back through amber's own custom
            // decoder to the same width-carrying operation.
            assert!(
                decode_custom_family(&bytes, role).is_some(),
                "{form}: amber decoder round-trips"
            );
            checked += 1;
        }
        // rsp/r12 bases need a SIB byte the modeled subset does not implement;
        // even when the forms are declared the encoder must refuse them
        // rather than emit bytes hardware reads through another address.
        for rejected in ["movzx eax, byte [r12]", "movzx eax, byte [r12+8]"] {
            assert_eq!(encode_custom_family(rejected, role), None, "{rejected}");
        }
        assert!(checked >= 60, "cross-checked {checked} custom encodings");
    }

    /// Shift counts outside the width's unmasked range must never
    /// decode - even when a hostile contract-set declares them.  The
    /// machine masks the count field, so such bytes are not the division
    /// the natural-number correspondence describes: admitting them
    /// proves facts about a machine that does not exist.  The rejection
    /// is the flat decoder's own discipline, exactly mirrored.
    #[test]
    fn out_of_range_shift_counts_never_decode() {
        let spec_text = "length 4..=8
abi output-input-len
output[0] = trunc8(const32(0))
";
        let forms = vec![
            "shr eax, 1".to_string(),
            "shr r8d, 1".to_string(),
            "shr eax, 32".to_string(),
            "shr rax, 64".to_string(),
            "shr r8d, 0".to_string(),
        ];
        let package = crate::registry::CustomPackage {
            name: "amber-shift-range-fixture",
            entries: vec![crate::registry::CustomEntry {
                name: "shift_range_fixture",
                contract: "shift.range.fixture.v1",
                spec: crate::spec::parse_spec(spec_text).expect("fixture spec parses"),
                spec_text: spec_text.to_string(),
                native_forms: forms,
                wasm_forms: Vec::new(),
            }],
            targets: vec![crate::common::Target::Native],
        };
        crate::registry::register_package(package).expect("fixture registers");
        let role = Role::Custom("shift_range_fixture");
        // the valid form decodes, REX.B reaches the extended registers,
        // and every out-of-range count fails closed - declared or not
        assert_eq!(
            decode_custom_family(&[0xc1, 0xe8, 1], role),
            Some((Op::Shr32(Reg::A, 1), 3))
        );
        assert_eq!(
            decode_custom_family(&[0x41, 0xc1, 0xe8, 1], role),
            Some((Op::Shr32(Reg::R8, 1), 4)),
            "REX.B extends the shr32 register file"
        );
        for bytes in [
            &[0xc1, 0xe8, 0][..],   // count zero is a hardware no-op the flags dispute
            &[0xc1, 0xe8, 32][..],  // the first count the machine masks away
            &[0xc1, 0xe8, 255][..], // every larger count equally
            &[0x48, 0xc1, 0xe8, 0][..],
            &[0x48, 0xc1, 0xe8, 64][..],
            &[0x48, 0xc1, 0xe8, 200][..],
            &[0x41, 0xc1, 0xe8, 32][..],
        ] {
            assert_eq!(
                decode_custom_family(bytes, role),
                None,
                "out-of-range count {bytes:?} must never decode"
            );
        }
    }

    /// The SysV custom entry ABI promise: any write to a callee-saved
    /// register classifies as a clobber, ordinary scratch writes do not.
    #[test]
    fn callee_saved_clobber_classification() {
        assert!(Op::Inc64(Reg::R12).clobbers_callee_saved());
        assert!(Op::Mov32(Reg::B, Reg::A).clobbers_callee_saved());
        assert!(
            Op::LoadByte {
                to: Reg::R15,
                base: Reg::S,
                displacement: 0,
            }
            .clobbers_callee_saved()
        );
        assert!(!Op::Inc64(Reg::R9).clobbers_callee_saved());
        assert!(!Op::Mov(Reg::D, Reg::S).clobbers_callee_saved());
        assert!(!Op::Xor32(Reg::A, Reg::A).clobbers_callee_saved());
        assert!(!Op::StoreDisp(3).clobbers_callee_saved());
        assert!(!Op::Ret.clobbers_callee_saved());
    }

    #[test]
    fn regpair_family_roundtrip() {
        // Known-good vectors lifted from the static tables.
        let cases: &[(&str, Reg, Reg, &[u8])] = &[
            ("mov", Reg::R9, Reg::A, &[0x41, 0x89, 0xc1]), // mov r9d, eax
            ("mov", Reg::R8, Reg::R10, &[0x45, 0x89, 0xd0]), // mov r8d, r10d
            ("mov", Reg::A, Reg::R9, &[0x44, 0x89, 0xc8]), // mov eax, r9d
            ("sub", Reg::A, Reg::R8, &[0x44, 0x29, 0xc0]), // sub eax, r8d
            ("test", Reg::R11, Reg::R11, &[0x45, 0x85, 0xdb]),
            ("cmovae", Reg::A, Reg::C, &[0x0f, 0x43, 0xc1]), // cmovae eax, ecx
            ("cmovnz", Reg::R9, Reg::R10, &[0x45, 0x0f, 0x45, 0xca]),
            ("cmovs", Reg::A, Reg::R9, &[0x41, 0x0f, 0x48, 0xc1]),
        ];
        for (mnemonic, first, second, want) in cases {
            // reproduce the field assignment encode_custom_family performs
            let (opcode, reg_field, rm_field) = match *mnemonic {
                "mov" => (vec![0x89u8], *second, *first),
                "sub" => (vec![0x29], *second, *first),
                "test" => (vec![0x85], *second, *first),
                "cmovae" => (vec![0x0f, 0x43], *first, *second),
                "cmovnz" => (vec![0x0f, 0x45], *first, *second),
                "cmovs" => (vec![0x0f, 0x48], *first, *second),
                _ => unreachable!(),
            };
            let got = encode_regpair(reg_field, rm_field, &opcode).expect("encodes");
            assert_eq!(&got, want, "{mnemonic} encoding");
            let (reg, rm, size) = decode_regpair(&got, &opcode).expect("decodes");
            assert_eq!(size, want.len());
            assert_eq!(
                reg_encoding(reg_field).unwrap() & 15,
                reg | (reg & 8),
                "reg field bits consistent"
            );
            assert_eq!(reg_from_encoding(reg), Some(reg_field));
            assert_eq!(reg_from_encoding(rm), Some(rm_field));
        }
    }

    #[test]
    fn custom_near_unsigned_branches_encode_and_decode() {
        let role = Role::Custom(crate::common::intern("unsigned-branch-test"));
        for (text, opcode, branch) in [
            ("jb near done", 0x82u8, Branch::Below),
            ("jae near done", 0x83u8, Branch::AboveEqual),
        ] {
            let encoded = instruction(text, role, false).expect("unsigned branch encodes");
            let Encoded::NearJump(got, "done") = encoded else {
                panic!("unsigned branch must encode as a near jump");
            };
            assert_eq!(got, branch);
            assert_eq!(got.encoding()[1], opcode);

            // rel32 +0 targets the ret immediately after the branch, so
            // decode-time target validation covers a real boundary.
            let bytes = [0x0f, opcode, 0, 0, 0, 0, 0xc3];
            let code = decode(&bytes, 0, bytes.len(), role, false).expect("decodes");
            assert_eq!(code[&0].0, Op::NearJump(branch, 6));
        }
    }

    #[test]
    fn movzx_family_decodes() {
        // movzx edx, byte [rdi+2] = 0f b6 57 02
        let (to, base, disp, size) = decode_movzx(&[0x0f, 0xb6, 0x57, 0x02]).expect("decodes");
        assert_eq!((to, base, disp, size), (Reg::N, Reg::D, 2, 4));
        // movzx r8d, byte [rsi] = 44 0f b6 06 (REX.R)
        let (to, base, disp, size) = decode_movzx(&[0x44, 0x0f, 0xb6, 0x06]).expect("decodes");
        assert_eq!((to, base, disp, size), (Reg::R8, Reg::S, 0, 4));
        // movzx eax, byte [rdi] = 0f b6 07
        let (to, base, disp, size) = decode_movzx(&[0x0f, 0xb6, 0x07]).expect("decodes");
        assert_eq!((to, base, disp, size), (Reg::A, Reg::D, 0, 3));
    }

    #[test]
    fn movimm_family_decodes() {
        // mov r10d, 1 = 41 ba 01 00 00 00
        let (at, value, size) = decode_movimm(&[0x41, 0xba, 0x01, 0, 0, 0]).expect("decodes");
        assert_eq!((at, value, size), (Reg::R10, 1, 6));
        // mov eax, 7 = b8 07 00 00 00
        let (at, value, size) = decode_movimm(&[0xb8, 0x07, 0, 0, 0]).expect("decodes");
        assert_eq!((at, value, size), (Reg::A, 7, 5));
    }

    use super::*;

    #[test]
    fn png_zlib4_scalar_loop_encodings_are_role_bound() {
        let bytes = b"\x49\xff\xca\x41\xb8\x3b\x00\x00\x00";
        let code = decode(bytes, 0, bytes.len(), Role::PngZlib4Span, false).unwrap();
        assert_eq!(code[&0].0, Op::Dec64(Reg::R10));
        assert_eq!(code[&3].0, Op::Imm(Reg::R8, 59));
        assert!(decode(bytes, 0, bytes.len(), Role::PngZlib3Span, false).is_err());
        assert!(decode(bytes, 0, bytes.len(), Role::ZlibStoredSpan, false).is_err());
        assert!(decode(bytes, 0, bytes.len(), Role::PngIdatSpan, false).is_err());
        assert_eq!(
            instruction("mov r8d, 59", Role::PngZlib4Span, false)
                .unwrap()
                .len(),
            6
        );
        assert!(instruction("mov r8d, 59", Role::PngZlib3Span, false).is_err());
        assert_eq!(
            instruction("dec r10", Role::PngZlib4Span, false)
                .unwrap()
                .len(),
            3
        );
        assert!(instruction("dec r10", Role::PngZlib3Span, false).is_err());
    }

    #[test]
    fn and_imm8_masks_use_exact_machine_encodings() {
        fn bytes(encoded: Encoded<'_>) -> Vec<u8> {
            match encoded {
                Encoded::Bytes(bytes) => bytes,
                _ => panic!("expected byte encoding"),
            }
        }
        // 255 is not representable as a sign-extended imm8, so the short 83
        // form cannot encode `and edx, 255` on real hardware: 83 e2 ff is
        // `and edx, 0xffffffff` on a CPU.  The encoder must therefore select
        // the imm32 form, and the decoder must agree with the hardware on the
        // meaning of every accepted byte sequence.
        let edx = bytes(instruction("and edx, 255", Role::PngZlibSpan, false).unwrap());
        assert_eq!(edx, [0x81, 0xe2, 0xff, 0x00, 0x00, 0x00]);
        let r9 = bytes(instruction("and r9d, 255", Role::PngZlibSpan, false).unwrap());
        assert_eq!(r9, [0x41, 0x81, 0xe1, 0xff, 0x00, 0x00, 0x00]);
        let code = decode(&edx, 0, edx.len(), Role::PngZlibSpan, false).unwrap();
        assert_eq!(code[&0].0, Op::And32Imm(Reg::N, 255));
        let code = decode(&r9, 0, r9.len(), Role::PngZlibSpan, false).unwrap();
        assert_eq!(code[&0].0, Op::And32Imm(Reg::R9, 255));

        // The sign-extended imm8 form decodes to the value a CPU computes.
        // 83 e1 ff is `and ecx, 0xffffffff`, not `and ecx, 255`.
        let short = [0x83, 0xe1, 0xff];
        let code = decode(&short, 0, short.len(), Role::PngZlibSpan, false).unwrap();
        assert_eq!(code[&0].0, Op::And32Imm(Reg::C, 0xffff_ffff));
        let positive = [0x83, 0xe1, 0x7f];
        let code = decode(&positive, 0, positive.len(), Role::PngZlibSpan, false).unwrap();
        assert_eq!(code[&0].0, Op::And32Imm(Reg::C, 0x7f));

        // Small immediates are identical in both encodings, so the compact
        // form remains correct for them.
        let one = bytes(instruction("and ecx, 1", Role::PngZlibSpan, false).unwrap());
        assert_eq!(one, [0x83, 0xe1, 0x01]);
        let code = decode(&one, 0, one.len(), Role::PngZlibSpan, false).unwrap();
        assert_eq!(code[&0].0, Op::And32Imm(Reg::C, 1));
    }
    #[test]
    fn whitelisted_encodings_match_independent_decoder() {
        use iced_x86::{Decoder, DecoderOptions, Formatter, NasmFormatter};
        fn normalize(text: &str) -> String {
            // Canonicalize whitespace, size keywords, and integer literals so
            // that comparisons express semantics rather than formatting.
            let mut out = String::new();
            for token in text.to_ascii_lowercase().split([',', ' ', '+', '[', ']']) {
                if token.is_empty() {
                    continue;
                }
                let value = if let Some(hex) = token.strip_prefix("0x") {
                    u64::from_str_radix(hex, 16).ok()
                } else if token.len() > 1 && token.ends_with('h') {
                    // iced-x86 renders immediates in the nasm `10h`/`0ffh` style
                    u64::from_str_radix(&token[..token.len() - 1], 16).ok()
                } else if token.chars().all(|c| c.is_ascii_digit()) && !token.is_empty() {
                    token.parse::<u64>().ok()
                } else {
                    None
                };
                if let Some(v) = value {
                    out.push_str(&v.to_string());
                } else {
                    // Condition-code mnemonics have interchangeable aliases in
                    // x86 assembly; canonicalize them so the comparison does
                    // not depend on the spelling each side happens to use.
                    let canonical = match token {
                        "cmovne" => "cmovnz",
                        "cmove" => "cmovz",
                        "cmovae" | "cmovnc" => "cmovnb",
                        "cmovc" | "cmovnae" => "cmovb",
                        "cmovna" => "cmovbe",
                        "cmovnbe" => "cmova",
                        "jne" => "jnz",
                        "je" => "jz",
                        other => other,
                    };
                    out.push_str(canonical);
                }
            }
            out
        }
        fn cross_check(name: &str, bytes: &[u8]) {
            let mut decoder = Decoder::new(64, bytes, DecoderOptions::NONE);
            let mut formatter = NasmFormatter::new();
            let mut disassembly = String::new();
            let mut count = 0;
            for instruction in decoder.iter() {
                formatter.format(&instruction, &mut disassembly);
                count += 1;
            }
            assert_eq!(count, 1, "{name}: expected exactly one instruction");
            let strict = normalize(&disassembly) == normalize(name);
            if !strict {
                // nasm omits operand-size keywords that the register operands
                // already imply (`mov [rdi],al` for `mov byte [rdi],al`),
                // while movzx keeps its meaningful source width.  Compare
                // again with size keywords removed from both sides, which is
                // exact for the redundant cases and still sound here because
                // movzx memory references are the only size-carrying operands
                // in the whitelist and iced-x86 always prints their width.
                let strip_sizes = |text: &str| {
                    normalize(text)
                        .replace("byte", "")
                        .replace("xmmword", "")
                        .replace("qword", "")
                        .replace("dword", "")
                        .replace("word", "")
                };
                assert_eq!(
                    strip_sizes(&disassembly),
                    strip_sizes(name),
                    "{name}: independent decoder reads `{disassembly}`"
                );
            }
        }
        let tables: [&[(&str, &[u8], Op)]; 3] = [SSE2, PAETH_INSTRUCTIONS, ZLIB_INSTRUCTIONS];
        let mut checked = 0;
        for table in tables {
            for (name, bytes, _) in table {
                cross_check(name, bytes);
                checked += 1;
            }
        }
        assert!(checked >= 100, "cross-checked {checked} encodings");
    }

    #[test]
    fn independent_decoder_confirms_sign_extension_boundaries() {
        use iced_x86::{Decoder, DecoderOptions, Formatter};
        // For every immediate boundary, the immediate iced-x86 recovers from
        // the sign-extended 83 form must equal the immediate our decoder
        // stores in the model.  This is the exact mismatch that produced
        // machine-level divergence on hardware.
        for mask in [0x00u8, 0x01, 0x7f, 0x80, 0xfe, 0xff] {
            let bytes = [0x83, 0xe1, mask];
            let mut iced = Decoder::new(64, &bytes, DecoderOptions::NONE);
            let instruction = iced.decode();
            // iced-x86 stores the raw immediate field; the sign extension to
            // the operand width that the CPU performs is exposed through the
            // formatter, so recover the effective value from the disassembly.
            let mut formatted = String::new();
            iced_x86::NasmFormatter::new().format(&instruction, &mut formatted);
            let immediate = formatted
                .rsplit(',')
                .next()
                .unwrap()
                .trim()
                .trim_end_matches('h');
            let reference = u32::from_str_radix(immediate, 16).unwrap() as u32;
            let code = decode(&bytes, 0, bytes.len(), Role::PngZlibSpan, false).unwrap();
            let Op::And32Imm(Reg::C, model) = code[&0].0 else {
                panic!("unexpected decode for mask {mask:#x}");
            };
            assert_eq!(
                model, reference,
                "mask {mask:#x}: model {model:#x} vs reference {reference:#x}"
            );
        }
    }
}
