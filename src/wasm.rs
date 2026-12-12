use crate::{
    common::*,
    metrics::{BuildTiming, Span},
    source::{self, Line, Package},
    wasi::{self, HostImport},
};
use std::collections::BTreeMap;

const MAGIC: &[u8] = b"\0asm\x01\0\0\0";
const TYPES: &[u8] = b"\x02\x60\x02\x7e\x7e\x01\x7e\x60\x03\x7f\x7f\x7f\x00";
const FUNCTIONS: &[u8] = b"\x02\x00\x01";
const MEMORY: &[u8] = b"\x01\x01\x01\x01";
const EXPORTS: &[u8] = b"\x03\x03add\x00\x00\x04copy\x00\x01\x06memory\x02\x00";

const WASI_TYPES: &[u8] = b"\x02\x60\x04\x7f\x7f\x7f\x7f\x01\x7f\x60\x00\x00";
const WASI_IMPORTS: &[u8] = b"\x01\x16wasi_snapshot_preview1\x08fd_write\x00\x00";
const WASI_FUNCTIONS: &[u8] = b"\x01\x01";
const WASI_EXPORTS: &[u8] = b"\x02\x06_start\x00\x01\x06memory\x02\x00";

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
struct CoreProfile {
    types: &'static [u8],
    functions: &'static [u8],
    memory: &'static [u8],
    exports: &'static [u8],
}

impl CoreProfile {
    fn sections(self) -> [&'static [u8]; 4] {
        [self.types, self.functions, self.memory, self.exports]
    }
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
enum ModuleProfile {
    Core(CoreProfile),
    WasiStdout,
}

impl ModuleProfile {
    fn imported_functions(self) -> usize {
        match self {
            Self::Core(_) => 0,
            Self::WasiStdout => 1,
        }
    }
}

fn profile(stage: Stage) -> ModuleProfile {
    let core = |types, functions, exports| {
        ModuleProfile::Core(CoreProfile {
            types,
            functions,
            memory: MEMORY,
            exports,
        })
    };
    match stage {
        Stage::P0 => core(TYPES, FUNCTIONS, EXPORTS),
        Stage::P1 | Stage::P2Parts => core(
            b"\x03\x60\x02\x7e\x7e\x01\x7e\x60\x03\x7f\x7f\x7f\x00\x60\x04\x7f\x7f\x7f\x7f\x00",
            b"\x04\x00\x01\x02\x02",
            b"\x05\x03add\x00\x00\x04copy\x00\x01\x06memory\x02\x00\x07up_span\x00\x02\x09up_commit\x00\x03",
        ),
        Stage::P3Sub => core(
            b"\x03\x60\x02\x7e\x7e\x01\x7e\x60\x03\x7f\x7f\x7f\x00\x60\x04\x7f\x7f\x7f\x7f\x00",
            b"\x0b\x00\x01\x01\x01\x02\x02\x01\x02\x02\x01\x01",
            b"\x0c\x03\x61\x64\x64\x00\x00\x04\x63\x6f\x70\x79\x00\x01\x06\x6d\x65\x6d\x6f\x72\x79\x02\x00\x08\x73\x75\x62\x5f\x73\x70\x61\x6e\x00\x02\x09\x73\x75\x62\x34\x5f\x73\x70\x61\x6e\x00\x03\x08\x61\x76\x67\x5f\x73\x70\x61\x6e\x00\x04\x0a\x70\x61\x65\x74\x68\x5f\x73\x70\x61\x6e\x00\x05\x0a\x63\x72\x63\x33\x32\x5f\x73\x70\x61\x6e\x00\x06\x09\x61\x76\x67\x34\x5f\x73\x70\x61\x6e\x00\x07\x0b\x70\x61\x65\x74\x68\x34\x5f\x73\x70\x61\x6e\x00\x08\x09\x70\x6e\x67\x32\x5f\x73\x70\x61\x6e\x00\x09\x10\x63\x72\x63\x33\x32\x5f\x63\x68\x75\x6e\x6b\x5f\x73\x70\x61\x6e\x00\x0a",
        ),
        Stage::ZlibStored => core(
            TYPES,
            b"\x04\x00\x01\x01\x01",
            b"\x05\x03add\x00\x00\x04copy\x00\x01\x06memory\x02\x00\x10zlib_stored_span\x00\x02\x0azlib2_span\x00\x03",
        ),
        Stage::PngIdat => core(
            TYPES,
            b"\x03\x00\x01\x01",
            b"\x04\x03add\x00\x00\x04copy\x00\x01\x06memory\x02\x00\x0dpng_idat_span\x00\x02",
        ),
        Stage::PngZlib => core(
            TYPES,
            b"\x1a\x00\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01\x01",
            b"\x1b\x03add\x00\x00\x04copy\x00\x01\x06memory\x02\x00\x0dpng_zlib_span\x00\x02\x0epng_zlib2_span\x00\x03\x13png_zlib_split_span\x00\x04\x0epng_zlib3_span\x00\x05\x0epng_zlib4_span\x00\x06\x13png_image_zlib_span\x00\x07\x1bpng_image_filter1_zlib_span\x00\x08\x1bpng_image_filter3_zlib_span\x00\x09\x21png_image_filter2_rows2_zlib_span\x00\x0a\x20png_image_sub_up_rows2_zlib_span\x00\x0b\x21png_image_sub_avg_rows2_zlib_span\x00\x0c\x22png_image_up_paeth_rows2_zlib_span\x00\x0d\x23png_image_sub_paeth_rows2_zlib_span\x00\x0e\x20png_image_up_avg_rows2_zlib_span\x00\x0f\x23png_image_avg_paeth_rows2_zlib_span\x00\x10\x21png_image_avg_avg_rows2_zlib_span\x00\x11\x21png_image_sub_sub_rows2_zlib_span\x00\x12\x25png_image_paeth_paeth_rows2_zlib_span\x00\x13\x20png_image_up_sub_rows2_zlib_span\x00\x14\x21png_image_avg_sub_rows2_zlib_span\x00\x15\x20png_image_avg_up_rows2_zlib_span\x00\x16\x23png_image_paeth_sub_rows2_zlib_span\x00\x17\x22png_image_paeth_up_rows2_zlib_span\x00\x18\x23png_image_paeth_avg_rows2_zlib_span\x00\x19",
        ),
        Stage::P1Stream | Stage::P2Stream => core(
            b"\x07\
              \x60\x02\x7e\x7e\x01\x7e\
              \x60\x03\x7f\x7f\x7f\x00\
              \x60\x04\x7f\x7f\x7f\x7f\x00\
              \x60\x00\x01\x7f\
              \x60\x03\x7f\x7f\x7e\x01\x7f\
              \x60\x06\x7f\x7f\x7f\x7f\x7f\x7f\x01\x7f\
              \x60\x01\x7f\x01\x7f",
            b"\x08\x00\x01\x02\x02\x03\x04\x05\x06",
            b"\x09\x03add\x00\x00\x04copy\x00\x01\x06memory\x02\x00\
              \x07up_span\x00\x02\x09up_commit\x00\x03\
              \x0fup_requirements\x00\x04\x07up_init\x00\x05\
              \x07up_step\x00\x06\x08up_reset\x00\x07",
        ),
        Stage::WasiStdout => ModuleProfile::WasiStdout,
        Stage::Custom(name) => custom_profile(name),
    }
}

/// Generate the core Wasm module shape for a custom package: one type per
/// distinct entry signature in first-use order, one function per entry in
/// declaration order, the single one-page memory, and exports naming every
/// entry plus the memory.  The generated bytes are leaked so the profile can
/// share the built-in static representation; a package is generated once per
/// run and the bytes are exactly as stable as the static tables.
fn custom_profile(name: &str) -> ModuleProfile {
    let package = crate::registry::package(name)
        .unwrap_or_else(|| panic!("custom package {name} is not registered"));
    let mut types: Vec<Vec<u8>> = Vec::new();
    let mut type_indices = Vec::new();
    for entry in &package.entries {
        let (parameters, results) = signature(entry.role());
        let mut encoding = vec![0x60, parameters.len() as u8];
        for parameter in parameters {
            encoding.push(match parameter {
                I32 => 0x7f,
                I64 => 0x7e,
            });
        }
        encoding.push(results.len() as u8);
        for result in results {
            encoding.push(match result {
                I32 => 0x7f,
                I64 => 0x7e,
            });
        }
        let index = match types.iter().position(|existing| *existing == encoding) {
            Some(index) => index,
            None => {
                types.push(encoding);
                types.len() - 1
            }
        };
        type_indices.push(index as u8);
    }
    let mut types_section = leb(types.len() as u32);
    for encoding in &types {
        types_section.extend(encoding);
    }
    let mut functions_section = leb(type_indices.len() as u32);
    functions_section.extend(&type_indices);
    let mut exports_section = Vec::new();
    exports_section.extend(leb(package.entries.len() as u32 + 1));
    for (index, entry) in package.entries.iter().enumerate() {
        exports_section.extend(leb(entry.name.len() as u32));
        exports_section.extend(entry.name.as_bytes());
        exports_section.push(0x00);
        exports_section.extend(leb(index as u32));
    }
    exports_section.extend(leb(6));
    exports_section.extend(b"memory");
    exports_section.push(0x02);
    exports_section.push(0x00);
    ModuleProfile::Core(CoreProfile {
        types: Box::leak(types_section.into_boxed_slice()),
        functions: Box::leak(functions_section.into_boxed_slice()),
        memory: MEMORY,
        exports: Box::leak(exports_section.into_boxed_slice()),
    })
}

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum Op {
    Get(usize),
    Set(usize),
    Tee(usize),
    I32Const(u32),
    Const64(u64),
    WordMemory { offset: u32, store: bool },
    StreamNumber(u8),
    I32Add,
    I32Sub,
    I32Eqz,
    I32And,
    I32Xor,
    I32ShrU,
    I32LeU,
    I32LtU,
    Select,
    I64Add,
    I64Sub,
    Load8(u32),
    Store8(u32),
    If(usize),
    Loop,
    BrIf(usize),
    Call(Role),
    CallImport(HostImport),
    Drop,
    End,
    Return,
    Nop,
    Unreachable,
}

#[derive(Debug, Clone, Copy)]
pub struct Instruction {
    pub offset: usize,
    pub op: Op,
}
pub type Code = Vec<Instruction>;

fn leb(mut n: u32) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        let low = (n & 127) as u8;
        n >>= 7;
        out.push(low | if n == 0 { 0 } else { 128 });
        if n == 0 {
            return out;
        }
    }
}

fn sleb(mut n: i64) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        let low = (n as u8) & 127;
        n >>= 7;
        let done = (n == 0 && low < 64) || (n == -1 && low >= 64);
        out.push(low | if done { 0 } else { 128 });
        if done {
            return out;
        }
    }
}

struct Reader<'a> {
    data: &'a [u8],
    pos: usize,
    base: usize,
}

impl<'a> Reader<'a> {
    fn new(data: &'a [u8], base: usize) -> Self {
        Self { data, pos: 0, base }
    }
    fn offset(&self) -> usize {
        self.base + self.pos
    }
    fn take(&mut self, count: usize) -> Answer<&'a [u8]> {
        let end = self.pos.checked_add(count).ok_or("Wasm size overflow")?;
        let result = self
            .data
            .get(self.pos..end)
            .ok_or("truncated Wasm byte vector")?;
        self.pos = end;
        Ok(result)
    }
    fn byte(&mut self) -> Answer<u8> {
        Ok(self.take(1)?[0])
    }
    fn number(&mut self) -> Answer<u32> {
        let start = self.pos;
        let mut value = 0u32;
        for shift in [0, 7, 14, 21, 28] {
            let b = self.byte()?;
            require(shift != 28 || b < 16, "Wasm u32 LEB overflow")?;
            value |= u32::from(b & 127) << shift;
            if b < 128 {
                require(
                    self.data[start..self.pos] == leb(value),
                    "non-canonical Wasm u32 LEB",
                )?;
                return Ok(value);
            }
        }
        Err("invalid Wasm u32 LEB".into())
    }

    fn signed(&mut self, width: usize) -> Answer<i64> {
        let start = self.pos;
        let mut value = 0i128;
        for shift in (0..width).step_by(7) {
            let b = self.byte()?;
            value |= i128::from(b & 127) << shift;
            if b < 128 {
                if b & 64 != 0 {
                    value -= 1i128 << (shift + 7);
                }
                let bound = 1i128 << (width - 1);
                require((-bound..bound).contains(&value), "Wasm signed LEB overflow")?;
                let value = value as i64;
                require(
                    self.data[start..self.pos] == sleb(value),
                    "non-canonical Wasm signed LEB",
                )?;
                return Ok(value);
            }
        }
        Err("invalid Wasm signed LEB".into())
    }
    fn vector(&mut self) -> Answer<Reader<'a>> {
        let len = self.number()? as usize;
        let base = self.offset();
        Ok(Reader::new(self.take(len)?, base))
    }
    fn section(&mut self, id: u8) -> Answer<Reader<'a>> {
        require(
            self.byte()? == id,
            format!("unsupported or misplaced Wasm section, expected {id}"),
        )?;
        self.vector()
    }
    fn done(&self) -> bool {
        self.pos == self.data.len()
    }
}

/// A custom entry declares its instruction forms in its approved
/// implementation; the forms carry no immediates for these bare mnemonics,
/// so the text matches the declaration exactly.
fn custom_form(role: Role, form: &str) -> bool {
    match role {
        Role::Custom(name) => crate::registry::entry(name)
            .map(|entry| entry.wasm_forms.iter().any(|declared| declared == form))
            .unwrap_or(false),
        _ => false,
    }
}

fn encode_line(
    line: &Line,
    roles: &[Role],
    role: Role,
    imported_functions: usize,
) -> Answer<Vec<u8>> {
    let text = line.text.as_str();
    if let Some(symbol) = text.strip_prefix("call_import ") {
        require(
            role == Role::WasiStart && symbol == "wasi_snapshot_preview1.fd_write",
            "unsupported WASI import call",
        )?;
        let mut bytes = vec![0x10];
        bytes.extend(leb(0));
        source::exact(line, &bytes)?;
        return Ok(bytes);
    }
    if let Some(symbol) = text.strip_prefix("call ") {
        let callee = Role::parse(symbol)?;
        let index = roles
            .iter()
            .position(|role| *role == callee)
            .ok_or("unresolved Wasm function")?;
        let mut bytes = vec![0x10];
        bytes.extend(leb((imported_functions + index) as u32));
        source::exact(line, &bytes)?;
        return Ok(bytes);
    }

    if role.is_stream() {
        if let Some(op) = STREAM_NUMBERS.iter().find(|number| number.name == text) {
            let bytes = vec![op.code];
            source::exact(line, &bytes)?;
            return Ok(bytes);
        }
        if let Some((op, immediate)) = text.split_once(' ') {
            let bytes = match op {
                "i32.const" => Some((
                    0x41,
                    sleb(i64::from(
                        immediate
                            .parse::<i32>()
                            .map_err(|_| "invalid i32.const value")?,
                    )),
                )),
                "i64.const" => Some((
                    0x42,
                    sleb(
                        immediate
                            .parse::<i64>()
                            .map_err(|_| "invalid i64.const value")?,
                    ),
                )),
                "i64.load" | "i64.store" => {
                    let mut memarg = vec![0];
                    memarg.extend(leb(immediate
                        .parse::<u32>()
                        .map_err(|_| "invalid i64 memory offset")?));
                    Some((if op == "i64.load" { 0x29 } else { 0x37 }, memarg))
                }
                _ => None,
            };
            if let Some((opcode, operands)) = bytes {
                let mut encoded = vec![opcode];
                encoded.extend(operands);
                source::exact(line, &encoded)?;
                return Ok(encoded);
            }
        }
    }
    let bytes: &[u8] = match text {
        "i32.add" => &[0x6a],
        "i32.sub" => &[0x6b],
        "i32.eqz" => &[0x45],
        "i32.and"
            if role.is_crc32()
                || (role.is_png_idat() || role.is_png_zlib_family())
                || custom_form(role, "i32.and") =>
        {
            &[0x71]
        }
        "i32.xor"
            if role.is_crc32()
                || (role.is_png_idat() || role.is_png_zlib_family())
                || custom_form(role, "i32.xor") =>
        {
            &[0x73]
        }
        "i32.shr_u"
            if role.is_crc32()
                || role.is_png_average()
                || role.is_zlib_stored()
                || (role.is_png_idat() || role.is_png_zlib_family())
                || custom_form(role, "i32.shr_u") =>
        {
            &[0x76]
        }
        "i32.le_u"
            if role.is_png_paeth()
                || role.is_zlib_stored()
                || (role.is_png_idat() || role.is_png_zlib_family())
                || custom_form(role, "i32.le_u") =>
        {
            &[0x4d]
        }
        "i32.lt_u" if matches!(role, Role::Custom(_)) && custom_form(role, "i32.lt_u") => &[0x49],
        "select"
            if role.is_png_paeth()
                || role.is_zlib_stored()
                || (role.is_png_idat() || role.is_png_zlib_family())
                || custom_form(role, "select") =>
        {
            &[0x1b]
        }
        "i64.add" => &[0x7c],
        "i64.sub" => &[0x7d],
        "drop" if role == Role::WasiStart => &[0x1a],
        "unreachable" if role == Role::WasiStart => &[0x00],
        "return" => &[0x0f],
        "if" => &[0x04, 0x40],
        "loop" => &[0x03, 0x40],
        "end" => &[0x0b],
        "nop" => &[0x01],
        _ => {
            if let Some(value) = text.strip_prefix("i32.const ") {
                let value = value
                    .parse::<i32>()
                    .map_err(|_| "invalid i32.const value".to_owned())?;
                let mut bytes = vec![0x41];
                bytes.extend(sleb(i64::from(value)));
                source::exact(line, &bytes)?;
                return Ok(bytes);
            }
            for (op, opcode) in [
                ("local.get", 0x20),
                ("local.set", 0x21),
                ("local.tee", 0x22),
                ("i32.load8_u", 0x2d),
                ("i32.store8", 0x3a),
                ("br_if", 0x0d),
            ] {
                if let Some(value) = text.strip_prefix(op).and_then(|s| s.strip_prefix(' ')) {
                    let value = value
                        .parse::<u32>()
                        .map_err(|_| "invalid Wasm immediate".to_owned())?;
                    let mut bytes = vec![opcode];
                    if opcode == 0x2d || opcode == 0x3a {
                        bytes.push(0);
                    }
                    bytes.extend(leb(value));
                    source::exact(line, &bytes)?;
                    return Ok(bytes);
                }
            }
            return Err(format!(
                "unsupported Wasm instruction at line {}: {text}",
                line.number
            ));
        }
    };
    source::exact(line, bytes)?;
    Ok(bytes.to_vec())
}

fn sized(out: &mut Vec<u8>, data: &[u8]) {
    out.extend(leb(data.len() as u32));
    out.extend(data);
}

fn wasi_data_section() -> Vec<u8> {
    let mut section = vec![1, 0, 0x41, 0, 0x0b];
    section.extend(leb(wasi::DATA_IMAGE.len() as u32));
    section.extend(wasi::DATA_IMAGE);
    section
}

pub fn link(package: &Package) -> Answer<(Vec<u8>, BuildTiming)> {
    let measuring = Span::start();
    let roles = package.stage.roles(Target::Wasm);
    let shape = profile(package.stage);
    let imported_functions = shape.imported_functions();
    let mut functions = Vec::with_capacity(roles.len());
    for &role in &roles {
        let lines = &package.entries[&(Target::Wasm, role)];
        let mut body = match role {
            Role::Custom(_) => {
                let (parameters, _) = signature(role);
                infer_custom_locals(lines, parameters.len())?
            }
            _ => local_declarations(role).to_vec(),
        };
        for line in lines {
            body.extend(encode_line(line, &roles, role, imported_functions)?);
            require(body.len() <= 4096, "Wasm entry exceeds 4096 bytes")?;
        }
        functions.push(body);
    }
    let encode = measuring.finish();
    let measuring = Span::start();
    let mut file = MAGIC.to_vec();
    match shape {
        ModuleProfile::Core(core) => {
            for (id, contents) in [1, 3, 5, 7].into_iter().zip(core.sections()) {
                file.push(id);
                sized(&mut file, contents);
            }
        }
        ModuleProfile::WasiStdout => {
            for (id, contents) in [
                (1, WASI_TYPES),
                (2, WASI_IMPORTS),
                (3, WASI_FUNCTIONS),
                (5, MEMORY),
                (7, WASI_EXPORTS),
            ] {
                file.push(id);
                sized(&mut file, contents);
            }
        }
    }
    let mut bodies = leb(functions.len() as u32);
    for body in functions {
        sized(&mut bodies, &body);
    }
    file.push(10);
    sized(&mut file, &bodies);
    if shape == ModuleProfile::WasiStdout {
        file.push(11);
        sized(&mut file, &wasi_data_section());
    }
    Ok((
        file,
        BuildTiming {
            encode,
            link: measuring.finish(),
        },
    ))
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
enum Type {
    I32,
    I64,
}

struct StreamNumber {
    name: &'static str,
    code: u8,
    operands: &'static [Type],
    output: Type,
}

use Type::{I32, I64};

const STREAM_NUMBERS: &[StreamNumber] = &[
    StreamNumber {
        name: "i32.eq",
        code: 0x46,
        operands: &[I32, I32],
        output: I32,
    },
    StreamNumber {
        name: "i32.gt_u",
        code: 0x4b,
        operands: &[I32, I32],
        output: I32,
    },
    StreamNumber {
        name: "i32.mul",
        code: 0x6c,
        operands: &[I32, I32],
        output: I32,
    },
    StreamNumber {
        name: "i32.or",
        code: 0x72,
        operands: &[I32, I32],
        output: I32,
    },
    StreamNumber {
        name: "i64.eq",
        code: 0x51,
        operands: &[I64, I64],
        output: I32,
    },
    StreamNumber {
        name: "i64.gt_u",
        code: 0x56,
        operands: &[I64, I64],
        output: I32,
    },
    StreamNumber {
        name: "i64.mul",
        code: 0x7e,
        operands: &[I64, I64],
        output: I64,
    },
    StreamNumber {
        name: "i64.div_u",
        code: 0x80,
        operands: &[I64, I64],
        output: I64,
    },
    StreamNumber {
        name: "i64.extend_i32_u",
        code: 0xad,
        operands: &[I32],
        output: I64,
    },
];

/// Local declarations for a custom entry, inferred from its implementation:
/// every local index the body references must exist, indices below the
/// parameter count are the parameters themselves, and custom entries use
/// only i32 locals.  The encoding is deterministic given the instruction
/// stream, so the decoder can validate the artifact's self-declared locals
/// against exactly the same rule.
fn infer_custom_locals(lines: &[Line], parameters: usize) -> Answer<Vec<u8>> {
    let mut highest = None;
    for line in lines {
        let text = line.text.as_str();
        for prefix in ["local.get ", "local.set ", "local.tee "] {
            if let Some(value) = text.strip_prefix(prefix) {
                let index: usize = value
                    .trim()
                    .parse()
                    .map_err(|_| format!("invalid local index in {text}"))?;
                highest = Some(highest.map_or(index, |seen: usize| seen.max(index)));
            }
        }
    }
    // Parameter references are ordinary low local indices in wasm: a body
    // that touches nothing beyond them simply needs no additional locals.
    let needed = match highest {
        Some(index) if index >= parameters => index + 1 - parameters,
        Some(_) => 0,
        None => 0,
    };
    require(needed <= 16, "custom entries are limited to 16 locals")?;
    // Run-length encoding: one group of `needed` i32 locals, or no groups.
    Ok(if needed == 0 {
        vec![0]
    } else {
        vec![1, needed as u8, 0x7f]
    })
}

fn local_declarations(role: Role) -> &'static [u8] {
    match role {
        Role::UpStep => b"\x02\x03\x7f\x02\x7e",
        // crc and mask locals, both i32.
        Role::Crc32Span | Role::Crc32ChunkSpan => b"\x01\x02\x7f",
        // pa, temporary, pb, pc, b_or_c, cond2, and choose_a locals.
        Role::PaethSpan | Role::Paeth4Span => b"\x01\x07\x7f",
        // n, count, byte, a/crc, b/mask, valid, equality temporaries, input/output cursors.
        Role::ZlibStoredSpan
        | Role::Zlib2Span
        | Role::PngIdatSpan
        | Role::PngZlibSpan
        | Role::PngZlib2Span
        | Role::PngZlibSplitSpan
        | Role::PngZlib3Span
        | Role::PngZlib4Span
        | Role::PngImageZlibSpan
        | Role::PngImageFilter1ZlibSpan
        | Role::PngImageFilter3ZlibSpan
        | Role::PngImageFilter2Rows2ZlibSpan
        | Role::PngImageSubUpRows2ZlibSpan
        | Role::PngImageSubAvgRows2ZlibSpan
        | Role::PngImageUpPaethRows2ZlibSpan
        | Role::PngImageSubPaethRows2ZlibSpan
        | Role::PngImageUpAvgRows2ZlibSpan
        | Role::PngImageAvgPaethRows2ZlibSpan
        | Role::PngImageSubSubRows2ZlibSpan
        | Role::PngImageAvgAvgRows2ZlibSpan
        | Role::PngImageUpSubRows2ZlibSpan
        | Role::PngImageAvgSubRows2ZlibSpan
        | Role::PngImageAvgUpRows2ZlibSpan
        | Role::PngImagePaethSubRows2ZlibSpan
        | Role::PngImagePaethUpRows2ZlibSpan
        | Role::PngImagePaethAvgRows2ZlibSpan
        | Role::PngImagePaethPaethRows2ZlibSpan => b"\x01\x0c\x7f",
        _ => b"\x00",
    }
}

#[derive(Debug, Copy, Clone)]
struct Frame {
    entry: usize,
    is_loop: bool,
    height: usize,
    unreachable: bool,
}

// WebAssembly validation uses a bottom operand type after unconditional control
// transfers. Bottom is produced by polymorphic underflow but is never itself pushed by
// the narrow instruction set, so the value stack can hold concrete types while pops
// represent bottom implicitly.
struct ValidationStack {
    values: Vec<Type>,
    frames: Vec<Frame>,
    outer_unreachable: bool,
}

impl ValidationStack {
    fn new() -> Self {
        Self {
            values: Vec::new(),
            frames: Vec::new(),
            outer_unreachable: false,
        }
    }

    fn floor(&self) -> usize {
        self.frames.last().map_or(0, |frame| frame.height)
    }

    fn is_unreachable(&self) -> bool {
        self.frames
            .last()
            .map_or(self.outer_unreachable, |frame| frame.unreachable)
    }

    fn push(&mut self, ty: Type) {
        self.values.push(ty);
    }

    fn pop_any(&mut self, offset: usize) -> Answer<()> {
        let floor = self.floor();
        if self.values.len() == floor {
            require(
                self.is_unreachable(),
                format!("Wasm operand type at byte {offset}"),
            )?;
        } else {
            self.values.pop();
        }
        Ok(())
    }

    fn pop(&mut self, ty: Type, offset: usize) -> Answer<()> {
        let floor = self.floor();
        if self.values.len() == floor {
            require(
                self.is_unreachable(),
                format!("Wasm operand type at byte {offset}"),
            )?;
            return Ok(());
        }
        let actual = self.values.pop().expect("operand height checked");
        require(actual == ty, format!("Wasm operand type at byte {offset}"))
    }

    fn unreachable(&mut self) {
        let floor = self.floor();
        self.values.truncate(floor);
        if let Some(frame) = self.frames.last_mut() {
            frame.unreachable = true;
        } else {
            self.outer_unreachable = true;
        }
    }

    fn push_frame(&mut self, entry: usize, is_loop: bool) {
        self.frames.push(Frame {
            entry,
            is_loop,
            height: self.values.len(),
            unreachable: false,
        });
    }

    fn pop_frame(&mut self, offset: usize) -> Answer<Option<Frame>> {
        let Some(frame) = self.frames.pop() else {
            return Ok(None);
        };
        require(
            self.values.len() == frame.height,
            format!("invalid void block result at byte {offset}"),
        )?;
        Ok(Some(frame))
    }

    fn finish(&mut self, result: &[Type], offset: usize) -> Answer<()> {
        for ty in result.iter().rev() {
            self.pop(*ty, offset)?;
        }
        require(
            self.values.is_empty(),
            "invalid Wasm function result or trailing bytes",
        )
    }
}

fn declared_locals(declared: &[u8]) -> Answer<Vec<Type>> {
    let mut reader = Reader::new(declared, 0);
    let groups = reader.number()?;
    let mut locals = Vec::new();
    for _ in 0..groups {
        let count = reader.number()?;
        let ty = match reader.byte()? {
            0x7f => I32,
            0x7e => I64,
            byte => return Err(format!("unsupported Wasm local type 0x{byte:02x}").into()),
        };
        locals.extend((0..count).map(|_| ty));
    }
    require(reader.done(), "trailing Wasm local declarations")?;
    Ok(locals)
}

fn signature(role: Role) -> (&'static [Type], &'static [Type]) {
    match role {
        Role::Add => (&[Type::I64; 2], &[Type::I64]),
        Role::Copy
        | Role::SubSpan
        | Role::Sub4Span
        | Role::Png2Span
        | Role::Crc32Span
        | Role::Crc32ChunkSpan
        | Role::ZlibStoredSpan
        | Role::Zlib2Span
        | Role::PngIdatSpan
        | Role::PngZlibSpan
        | Role::PngZlib2Span
        | Role::PngZlibSplitSpan
        | Role::PngZlib3Span
        | Role::PngZlib4Span
        | Role::PngImageZlibSpan
        | Role::PngImageFilter1ZlibSpan
        | Role::PngImageFilter3ZlibSpan
        | Role::PngImageFilter2Rows2ZlibSpan
        | Role::PngImageSubUpRows2ZlibSpan
        | Role::PngImageSubAvgRows2ZlibSpan
        | Role::PngImageUpPaethRows2ZlibSpan
        | Role::PngImageSubPaethRows2ZlibSpan
        | Role::PngImageUpAvgRows2ZlibSpan
        | Role::PngImageAvgPaethRows2ZlibSpan
        | Role::PngImageSubSubRows2ZlibSpan
        | Role::PngImageAvgAvgRows2ZlibSpan
        | Role::PngImageUpSubRows2ZlibSpan
        | Role::PngImageAvgSubRows2ZlibSpan
        | Role::PngImageAvgUpRows2ZlibSpan
        | Role::PngImagePaethSubRows2ZlibSpan
        | Role::PngImagePaethUpRows2ZlibSpan
        | Role::PngImagePaethAvgRows2ZlibSpan
        | Role::PngImagePaethPaethRows2ZlibSpan => (&[Type::I32; 3], &[]),
        Role::AvgSpan
        | Role::PaethSpan
        | Role::Avg4Span
        | Role::Paeth4Span
        | Role::UpSpan
        | Role::UpCommit => (&[Type::I32; 4], &[]),
        Role::Start | Role::WasiStart => (&[], &[]),
        Role::UpRequirements => (&[], &[I32]),
        Role::UpInit => (&[I32, I32, I64], &[I32]),
        Role::UpStep => (&[I32; 6], &[I32]),
        Role::UpReset => (&[I32], &[I32]),
        Role::Custom(name) => match crate::registry::entry(name).map(|entry| entry.abi()) {
            // Custom span entries use the scalar SysV-shaped core Wasm ABI:
            // pointer parameters are I32 linear-memory offsets, the length is
            // the final I32 parameter, and there are no results.
            Some(crate::spec::Abi::OutputInputLen) => (&[Type::I32; 3], &[]),
            Some(crate::spec::Abi::OutputInputPreviousLen) => (&[Type::I32; 4], &[]),
            // Integer-returning entries take (input, len) and produce an
            // i32 result - the wasm shape of the eax contract.
            Some(crate::spec::Abi::InputLen) => (&[Type::I32; 2], &[I32]),
            None => (&[], &[]),
        },
    }
}

fn body(
    mut reader: Reader<'_>,
    role: Role,
    roles: &[Role],
    imported_functions: usize,
) -> Answer<Code> {
    require(reader.data.len() <= 4096, "unsupported Wasm body size")?;
    let declared: Vec<u8> = match role {
        Role::Custom(_) => {
            // Custom entries declare their own locals in the artifact: parse
            // the groups generically (bounded count, i32 and i64 only) and
            // let the validation stack check every use against them.  The
            // encoder infers the same declarations deterministically, so an
            // artifact whose body disagrees with its header fails typing.
            let start = reader.pos;
            let groups = reader.number()?;
            require(groups <= 16, "unsupported Wasm local group count")?;
            let mut total = 0u32;
            for _ in 0..groups {
                let count = reader.number()?;
                let ty = reader.byte()?;
                require(ty == 0x7f || ty == 0x7e, "unsupported Wasm local type")?;
                total = total
                    .checked_add(count)
                    .ok_or("unsupported Wasm local count")?;
            }
            require(total <= 16, "custom entries are limited to 16 locals")?;
            reader.data[start..reader.pos].to_vec()
        }
        _ => {
            let declared = local_declarations(role);
            require(
                reader.take(declared.len())? == declared,
                "unsupported Wasm locals",
            )?;
            declared.to_vec()
        }
    };
    let (parameters, result) = signature(role);
    let mut locals = parameters.to_vec();
    locals.extend(declared_locals(&declared)?);
    let mut validation = ValidationStack::new();
    let mut code: Code = Vec::new();
    while !reader.done() {
        let offset = reader.offset();
        let opcode = reader.byte()?;
        let op = match opcode {
            0x20..=0x22 => {
                let local = reader.number()? as usize;
                let ty = *locals
                    .get(local)
                    .ok_or_else(|| format!("invalid local at byte {offset}"))?;
                match opcode {
                    0x20 => {
                        validation.push(ty);
                        Op::Get(local)
                    }
                    0x21 => {
                        validation.pop(ty, offset)?;
                        Op::Set(local)
                    }
                    _ => {
                        validation.pop(ty, offset)?;
                        validation.push(ty);
                        Op::Tee(local)
                    }
                }
            }
            0x41 if role.is_stream() => Op::I32Const({
                validation.push(I32);
                reader.signed(32)? as u32
            }),
            0x42 if role.is_stream() => {
                validation.push(I64);
                Op::Const64(reader.signed(64)? as u64)
            }
            0x41 => {
                validation.push(Type::I32);
                Op::I32Const(reader.signed(32)? as u32)
            }
            0x6a | 0x6b | 0x7c | 0x7d => {
                let ty = if opcode < 0x7c { Type::I32 } else { Type::I64 };
                validation.pop(ty, offset)?;
                validation.pop(ty, offset)?;
                validation.push(ty);
                match opcode {
                    0x6a => Op::I32Add,
                    0x6b => Op::I32Sub,
                    0x7c => Op::I64Add,
                    _ => Op::I64Sub,
                }
            }
            0x45 => {
                validation.pop(Type::I32, offset)?;
                validation.push(Type::I32);
                Op::I32Eqz
            }
            0x71 | 0x73
                if role.is_crc32()
                    || (role.is_png_idat() || role.is_png_zlib_family())
                    || custom_form(role, if opcode == 0x71 { "i32.and" } else { "i32.xor" }) =>
            {
                validation.pop(Type::I32, offset)?;
                validation.pop(Type::I32, offset)?;
                validation.push(Type::I32);
                if opcode == 0x71 {
                    Op::I32And
                } else {
                    Op::I32Xor
                }
            }
            0x76 if role.is_crc32()
                || role.is_png_average()
                || role.is_zlib_stored()
                || (role.is_png_idat() || role.is_png_zlib_family())
                || custom_form(role, "i32.shr_u") =>
            {
                validation.pop(Type::I32, offset)?;
                validation.pop(Type::I32, offset)?;
                validation.push(Type::I32);
                Op::I32ShrU
            }
            0x4d if role.is_png_paeth()
                || role.is_zlib_stored()
                || (role.is_png_idat() || role.is_png_zlib_family())
                || custom_form(role, "i32.le_u") =>
            {
                validation.pop(Type::I32, offset)?;
                validation.pop(Type::I32, offset)?;
                validation.push(Type::I32);
                Op::I32LeU
            }
            0x49 if matches!(role, Role::Custom(_)) && custom_form(role, "i32.lt_u") => {
                validation.pop(Type::I32, offset)?;
                validation.pop(Type::I32, offset)?;
                validation.push(Type::I32);
                Op::I32LtU
            }
            0x1b if role.is_png_paeth()
                || role.is_zlib_stored()
                || (role.is_png_idat() || role.is_png_zlib_family())
                || custom_form(role, "select") =>
            {
                validation.pop(Type::I32, offset)?;
                validation.pop(Type::I32, offset)?;
                validation.pop(Type::I32, offset)?;
                validation.push(Type::I32);
                Op::Select
            }
            0x29 | 0x37 if role.is_stream() => {
                require(
                    reader.number()? == 0,
                    format!("unsupported i64 alignment at byte {offset}"),
                )?;
                let store = opcode == 0x37;
                let displacement = reader.number()?;
                if store {
                    validation.pop(I64, offset)?;
                }
                validation.pop(I32, offset)?;
                if !store {
                    validation.push(I64);
                }
                Op::WordMemory {
                    offset: displacement,
                    store,
                }
            }
            0x2d | 0x3a => {
                require(
                    reader.number()? == 0,
                    format!("unsupported memory alignment at byte {offset}"),
                )?;
                let disp = reader.number()?;
                validation.pop(Type::I32, offset)?;
                if opcode == 0x2d {
                    validation.push(Type::I32);
                    Op::Load8(disp)
                } else {
                    validation.pop(Type::I32, offset)?;
                    Op::Store8(disp)
                }
            }
            0x03 | 0x04 => {
                require(
                    reader.byte()? == 0x40,
                    format!("only void block types at byte {offset}"),
                )?;
                if opcode == 0x04 {
                    validation.pop(Type::I32, offset)?;
                }
                let is_loop = opcode == 0x03;
                validation.push_frame(code.len(), is_loop);
                if is_loop { Op::Loop } else { Op::If(0) }
            }
            0x0d => {
                let depth = reader.number()? as usize;
                let index = validation
                    .frames
                    .len()
                    .checked_sub(depth + 1)
                    .ok_or("invalid Wasm label depth")?;
                let target = validation.frames[index];
                validation.pop(Type::I32, offset)?;
                require(
                    target.is_loop && validation.values.len() == target.height,
                    format!("unsupported branch shape at byte {offset}"),
                )?;
                Op::BrIf(target.entry + 1)
            }
            0x10 => {
                let to = reader.number()? as usize;
                if to < imported_functions {
                    require(
                        role == Role::WasiStart && to == 0,
                        format!("unapproved WASI import call at file byte {offset}"),
                    )?;
                    for _ in 0..4 {
                        validation.pop(Type::I32, offset)?;
                    }
                    validation.push(Type::I32);
                    Op::CallImport(HostImport::FdWrite)
                } else {
                    let index = to - imported_functions;
                    let callee = *roles.get(index).ok_or("invalid Wasm function index")?;
                    require(
                        matches!(
                            (role, callee),
                            (Role::UpCommit, Role::UpSpan | Role::Copy)
                                | (Role::UpStep, Role::UpCommit)
                                | (Role::Png2Span, Role::SubSpan | Role::PaethSpan)
                        ),
                        format!("unapproved Wasm call target at file byte {offset}"),
                    )?;
                    let (inputs, outputs) = signature(callee);
                    for ty in inputs.iter().rev() {
                        validation.pop(*ty, offset)?;
                    }
                    for ty in outputs {
                        validation.push(*ty);
                    }
                    Op::Call(callee)
                }
            }
            0x1a if role == Role::WasiStart => {
                validation.pop_any(offset)?;
                Op::Drop
            }
            0x0b => {
                if let Some(frame) = validation.pop_frame(offset)? {
                    let next = code.len() + 1;
                    if !frame.is_loop {
                        code[frame.entry].op = Op::If(next);
                    }
                    Op::End
                } else {
                    require(
                        reader.done(),
                        "invalid Wasm function result or trailing bytes",
                    )?;
                    validation.finish(result, offset)?;
                    code.push(Instruction {
                        offset,
                        op: Op::Return,
                    });
                    return Ok(code);
                }
            }
            0x0f => {
                // A return may discard enclosing operands, so validation consumes only the
                // explicit ABI results before the remainder of the frame becomes
                // stack-polymorphic.
                for ty in result.iter().rev() {
                    validation.pop(*ty, offset)?;
                }
                validation.unreachable();
                Op::Return
            }
            0x00 if role == Role::WasiStart => {
                validation.unreachable();
                Op::Unreachable
            }
            0x01 => Op::Nop,
            _ => {
                if role.is_stream()
                    && let Some(number) = STREAM_NUMBERS.iter().find(|number| number.code == opcode)
                {
                    for ty in number.operands {
                        validation.pop(*ty, offset)?;
                    }
                    validation.push(number.output);
                    code.push(Instruction {
                        offset,
                        op: Op::StreamNumber(opcode),
                    });
                    continue;
                }
                return Err(format!(
                    "unsupported Wasm opcode 0x{opcode:02x} at file byte {offset}"
                ));
            }
        };
        code.push(Instruction { offset, op });
    }
    Err("Wasm function has no terminating end".into())
}

fn validate_wasi_imports(reader: Reader<'_>) -> Answer<()> {
    let mut reader = reader;
    require(
        reader.number()? == 1,
        "WASI profile requires exactly one import",
    )?;
    require(
        reader.vector()?.data == wasi::IMPORT_MODULE.as_bytes(),
        "WASI import module must be wasi_snapshot_preview1",
    )?;
    require(
        reader.vector()?.data == wasi::IMPORT_FIELD.as_bytes(),
        "WASI import field must be fd_write",
    )?;
    require(
        reader.byte()? == 0 && reader.number()? == 0,
        "WASI fd_write import must be a function of type 0",
    )?;
    require(reader.done(), "trailing bytes in WASI import section")
}

fn validate_wasi_functions(reader: Reader<'_>) -> Answer<()> {
    let mut reader = reader;
    require(
        reader.number()? == 1 && reader.number()? == 1 && reader.done(),
        "WASI profile requires one defined function of type 1",
    )
}

fn validate_wasi_memory(reader: Reader<'_>) -> Answer<()> {
    let mut reader = reader;
    require(
        reader.number()? == 1
            && reader.byte()? == 1
            && reader.number()? == 1
            && reader.number()? == 1
            && reader.done(),
        "WASI profile requires one memory with min=max=1 page",
    )
}

fn validate_wasi_exports(reader: Reader<'_>) -> Answer<()> {
    let mut reader = reader;
    require(
        reader.number()? == 2,
        "WASI profile requires exactly two exports",
    )?;
    require(
        reader.vector()?.data == b"_start" && reader.byte()? == 0 && reader.number()? == 1,
        "WASI _start export must be function index 1",
    )?;
    require(
        reader.vector()?.data == b"memory" && reader.byte()? == 2 && reader.number()? == 0,
        "WASI memory export must be memory index 0",
    )?;
    require(reader.done(), "trailing bytes in WASI export section")
}

fn validate_wasi_data(reader: Reader<'_>) -> Answer<()> {
    let mut reader = reader;
    require(
        reader.number()? == 1,
        "WASI profile requires exactly one data segment",
    )?;
    require(
        reader.number()? == 0,
        "WASI data segment must be active; passive data is unsupported",
    )?;
    require(
        reader.byte()? == 0x41 && reader.signed(32)? == 0 && reader.byte()? == 0x0b,
        "WASI active data segment must have constant offset 0",
    )?;
    require(
        reader.vector()?.data == wasi::DATA_IMAGE,
        "WASI data image differs from the fixed ABI layout and payload",
    )?;
    require(reader.done(), "trailing bytes in WASI data section")
}

pub fn inspect(bytes: &[u8], stage: Stage) -> Answer<BTreeMap<Role, Code>> {
    let mut reader = Reader::new(bytes, 0);
    require(reader.take(8)? == MAGIC, "invalid Wasm magic or version")?;
    let shape = profile(stage);
    match shape {
        ModuleProfile::Core(core) => {
            for (id, expected) in [1, 3, 5, 7].into_iter().zip(core.sections()) {
                // The loader profile fixes the signatures, exports and a single one-page memory.
                require(
                    reader.section(id)?.data == expected,
                    format!("unsupported Wasm section {id} shape"),
                )?;
            }
        }
        ModuleProfile::WasiStdout => {
            require(
                reader.section(1)?.data == WASI_TYPES,
                "WASI type section must contain exactly fd_write and _start types",
            )?;
            validate_wasi_imports(reader.section(2)?)?;
            validate_wasi_functions(reader.section(3)?)?;
            validate_wasi_memory(reader.section(5)?)?;
            validate_wasi_exports(reader.section(7)?)?;
        }
    }
    let mut code = reader.section(10)?;
    let roles = stage.roles(Target::Wasm);
    require(
        code.number()? as usize == roles.len(),
        "wrong Wasm function count",
    )?;
    let imported_functions = shape.imported_functions();
    let mut result = BTreeMap::new();
    for &role in &roles {
        result.insert(
            role,
            body(code.vector()?, role, &roles, imported_functions)?,
        );
    }
    require(code.done(), "unsupported trailing Wasm function data")?;
    if shape == ModuleProfile::WasiStdout {
        validate_wasi_data(reader.section(11)?)?;
    }
    require(reader.done(), "unsupported trailing Wasm sections")?;
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Parameter-only bodies need no additional locals: wasm parameters are
    /// ordinary low local indices, so a highest reference below the
    /// parameter count is the normal case rather than an overlap error.
    #[test]
    fn infer_custom_locals_accepts_parameter_only_bodies() {
        let line = |text: &str| crate::source::Line {
            number: 0,
            text: text.to_string(),
            exact: None,
        };
        // The follow-up review's reproduction shape: two parameters copied
        // with no scratch locals at all.
        let body = [
            line("local.get 0"),
            line("local.get 1"),
            line("i32.load8_u 0"),
            line("i32.store8 0"),
        ];
        let locals = infer_custom_locals(&body, 3).expect("parameter-only body infers");
        assert_eq!(locals, vec![0], "no additional locals: {locals:?}");
        // Scratch locals still count from the parameter boundary.
        let body = [line("local.get 0"), line("local.set 3")];
        let locals = infer_custom_locals(&body, 2).expect("scratch body infers");
        assert_eq!(
            locals,
            vec![1, 2, 0x7f],
            "locals 2 and 3 beyond 2 parameters"
        );
    }

    fn section_ids(bytes: &[u8]) -> Vec<u8> {
        let mut ids = Vec::new();
        let mut at = 8;
        while at < bytes.len() {
            let id = bytes[at];
            at += 1;
            let mut shift = 0;
            let mut size = 0usize;
            loop {
                let byte = bytes[at];
                at += 1;
                size |= usize::from(byte & 0x7f) << shift;
                if byte < 0x80 {
                    break;
                }
                shift += 7;
            }
            ids.push(id);
            at += size;
        }
        assert_eq!(at, bytes.len());
        ids
    }

    fn wasi_module(expression: &[u8]) -> Vec<u8> {
        let mut function = vec![0];
        function.extend(expression);
        let mut code = vec![1];
        code.extend(leb(function.len() as u32));
        code.extend(function);
        let mut file = MAGIC.to_vec();
        for (id, contents) in [
            (1, WASI_TYPES),
            (2, WASI_IMPORTS),
            (3, WASI_FUNCTIONS),
            (5, MEMORY),
            (7, WASI_EXPORTS),
        ] {
            file.push(id);
            sized(&mut file, contents);
        }
        file.push(10);
        sized(&mut file, &code);
        file.push(11);
        sized(&mut file, &wasi_data_section());
        file
    }

    fn validate_wasi_expression(expression: &[u8]) -> Answer<Vec<Op>> {
        let bytes = wasi_module(expression);
        inspect(&bytes, Stage::WasiStdout).map(|decoded| {
            decoded[&Role::WasiStart]
                .iter()
                .map(|instruction| instruction.op)
                .collect()
        })
    }

    fn validate_role_expression(role: Role, expression: &[u8]) -> Answer<Vec<Op>> {
        let mut bytes = local_declarations(role).to_vec();
        bytes.extend(expression);
        let roles = Stage::P0.roles(Target::Wasm);
        body(Reader::new(&bytes, 0), role, &roles, 0)
            .map(|code| code.iter().map(|instruction| instruction.op).collect())
    }

    #[test]
    fn operand_before_unreachable_is_purged_inside_the_guard() {
        let ops = validate_wasi_expression(&[
            0x41, 1, // guard condition
            0x04, 0x40, // if
            0x41, 7,    // operand discarded by the unconditional trap
            0x00, // unreachable
            0x0b, // end if
            0x0b, // end function
        ])
        .unwrap();
        assert_eq!(
            ops,
            [
                Op::I32Const(1),
                Op::If(5),
                Op::I32Const(7),
                Op::Unreachable,
                Op::End,
                Op::Return,
            ]
        );
    }

    #[test]
    fn arithmetic_after_unreachable_uses_stack_polymorphic_operands_without_decode_pruning() {
        let ops = validate_wasi_expression(&[
            0x41, 1, // guard condition
            0x04, 0x40, // if
            0x00, // unreachable
            0x6a, // dead i32.add with two bottom operands
            0x1a, // drop the concrete dead i32 result
            0x0b, // end if
            0x0b, // end function
        ])
        .unwrap();
        assert_eq!(
            ops,
            [
                Op::I32Const(1),
                Op::If(6),
                Op::Unreachable,
                Op::I32Add,
                Op::Drop,
                Op::End,
                Op::Return,
            ]
        );
    }

    #[test]
    fn nested_dead_if_has_its_own_reachable_frame_until_unreachable() {
        let ops = validate_wasi_expression(&[
            0x41, 1, // guard condition
            0x04, 0x40, // outer if
            0x00, // outer unreachable
            0x04, 0x40, // nested if; its condition is bottom in the dead outer frame
            0x00, // nested unreachable makes the nested frame polymorphic
            0x6a, // dead i32.add
            0x1a, // drop
            0x0b, // end nested if
            0x0b, // end outer if
            0x0b, // end function
        ])
        .unwrap();
        assert_eq!(
            ops,
            [
                Op::I32Const(1),
                Op::If(9),
                Op::Unreachable,
                Op::If(8),
                Op::Unreachable,
                Op::I32Add,
                Op::Drop,
                Op::End,
                Op::End,
                Op::Return,
            ]
        );
    }

    #[test]
    fn direct_eqz_return_guard_is_valid_wasi_control_flow() {
        let ops = validate_wasi_expression(&[
            0x41, 1, // fd
            0x41, 0, // iovs
            0x41, 1, // iovs_len
            0x41, 8, // nwritten
            0x10, 0,    // fd_write
            0x45, // i32.eqz: success enters the early return
            0x04, 0x40, // if
            0x0f, // return for errno zero
            0x0b, // end if
            0x00, // explicit trap for nonzero errno
            0x0b, // end function
        ])
        .unwrap();
        assert_eq!(
            ops,
            [
                Op::I32Const(1),
                Op::I32Const(0),
                Op::I32Const(1),
                Op::I32Const(8),
                Op::CallImport(HostImport::FdWrite),
                Op::I32Eqz,
                Op::If(9),
                Op::Return,
                Op::End,
                Op::Unreachable,
                Op::Return,
            ]
        );
    }

    #[test]
    fn return_marks_dead_code_stack_polymorphic() {
        let ops = validate_wasi_expression(&[
            0x41, 1,    // an operand that void return may discard
            0x0f, // return
            0x6a, // dead i32.add with bottom operands
            0x1a, // drop
            0x0b, // end function
        ])
        .unwrap();
        assert_eq!(
            ops,
            [
                Op::I32Const(1),
                Op::Return,
                Op::I32Add,
                Op::Drop,
                Op::Return,
            ]
        );

        let add = validate_role_expression(
            Role::Add,
            &[
                0x20, 0,    // first i64 parameter is the explicit return result
                0x0f, // return
                0x7c, // dead i64.add with bottom operands
                0x21, 0,    // local.set consumes the concrete dead i64 result
                0x0b, // end function
            ],
        )
        .unwrap();
        assert_eq!(
            add,
            [Op::Get(0), Op::Return, Op::I64Add, Op::Set(0), Op::Return,]
        );

        let extra_operands = validate_role_expression(
            Role::Add,
            &[
                0x20, 0, // discarded enclosing operand
                0x20, 0,    // explicit i64 return result
                0x0f, // return
                0x0b, // end function
            ],
        )
        .unwrap();
        assert_eq!(
            extra_operands,
            [Op::Get(0), Op::Get(0), Op::Return, Op::Return]
        );
    }

    #[test]
    fn approved_import_calls_in_dead_code_still_have_valid_signatures() {
        let ops = validate_wasi_expression(&[
            0x00, // unreachable
            0x10, 0,    // fd_write receives four bottom i32 operands
            0x1a, // drop the concrete errno result
            0x0b, // end function
        ])
        .unwrap();
        assert_eq!(
            ops,
            [
                Op::Unreachable,
                Op::CallImport(HostImport::FdWrite),
                Op::Drop,
                Op::Return,
            ]
        );
    }

    #[test]
    fn dead_code_is_still_decoded_and_validated() {
        for (name, expression, expected) in [
            (
                "noncanonical i32.const immediate",
                &[0x00, 0x41, 0x80, 0x00, 0x0b][..],
                "non-canonical Wasm signed LEB",
            ),
            (
                "invalid local index",
                &[0x00, 0x20, 0x00, 0x1a, 0x0b][..],
                "invalid local",
            ),
            (
                "invalid label depth",
                &[0x00, 0x0d, 0x02, 0x0b][..],
                "invalid Wasm label depth",
            ),
            (
                "unapproved opcode",
                &[0x00, 0x6c, 0x0b][..],
                "unsupported Wasm opcode 0x6c",
            ),
            (
                "unapproved memory alignment",
                &[0x00, 0x2d, 0x01, 0x00, 0x1a, 0x0b][..],
                "unsupported memory alignment",
            ),
            (
                "unapproved recursive function call",
                &[0x00, 0x10, 0x01, 0x0b][..],
                "unapproved Wasm call target",
            ),
            (
                "invalid function index",
                &[0x00, 0x10, 0x02, 0x0b][..],
                "invalid Wasm function index",
            ),
            (
                "concrete wrong-type arithmetic input",
                &[0x00, 0x41, 1, 0x7c, 0x1a, 0x0b][..],
                "Wasm operand type",
            ),
            (
                "unbalanced dead arithmetic result",
                &[0x00, 0x6a, 0x0b][..],
                "invalid Wasm function result",
            ),
            (
                "nested frame starts reachable",
                &[
                    0x41, 1, 0x04, 0x40, 0x00, 0x04, 0x40, 0x6a, 0x1a, 0x0b, 0x0b, 0x0b,
                ][..],
                "Wasm operand type",
            ),
            (
                "wrong concrete fd_write input type",
                &[0x00, 0x7c, 0x10, 0x00, 0x1a, 0x0b][..],
                "Wasm operand type",
            ),
        ] {
            let error = validate_wasi_expression(expression).unwrap_err();
            assert!(error.contains(expected), "{name}: {error}");
        }

        let error = validate_role_expression(
            Role::Add,
            &[
                0x20, 0,    // explicit i64 return result
                0x0f, // return
                0x41, 0,    // concrete wrong-type dead function result
                0x0b, // end function
            ],
        )
        .unwrap_err();
        assert!(error.contains("Wasm operand type"), "{error}");

        let error = validate_role_expression(Role::Add, &[0x00, 0x0b]).unwrap_err();
        assert!(error.contains("unsupported Wasm opcode 0x00"), "{error}");
    }

    #[test]
    fn validation_local_types_come_from_the_exact_declarations() {
        assert_eq!(
            declared_locals(local_declarations(Role::UpStep)).unwrap(),
            [I32, I32, I32, I64, I64]
        );
        assert_eq!(
            declared_locals(local_declarations(Role::PngZlibSplitSpan)).unwrap(),
            [I32; 12]
        );
        assert!(declared_locals(&[1, 1, 0x70]).is_err());
    }

    #[test]
    fn existing_core_profiles_keep_their_golden_bytes() {
        for (source, expected_len, expected_digest) in [
            (
                include_str!("../examples/p0.amber"),
                116,
                "947d19772045b2255c397a29c53bbf92db45bb504ed9269a36269a8f374f459b",
            ),
            (
                include_str!("../examples/p1-parts.amber"),
                228,
                "3c6a4efb00c28c6f524edca05066a8f86bca5140598eb5e9910b9bcc00c87520",
            ),
            (
                include_str!("../examples/p3-sub.amber"),
                2956,
                "4b5efd86f2b16fdaaae1599092571ae6c5a7842f268566d6d40fda3f355fd0db",
            ),
            (
                include_str!("../examples/up-stream.amber"),
                769,
                "b71c56b27c7cd95ef55bb6a993fc5165012cde8280869a8d3c0d7fecf93b2328",
            ),
        ] {
            let package = source::parse(source).unwrap();
            let (bytes, _) = link(&package).unwrap();
            assert_eq!(bytes.len(), expected_len);
            assert_eq!(digest(&bytes), expected_digest);
            inspect(&bytes, package.stage).unwrap();
        }
    }

    #[test]
    fn wasi_stdout_module_roundtrip_uses_the_imported_function_index_space() {
        let text = "package amber-wasi-stdout\n\
                    contract wasi.stdout-fd-write-2iov-errno-guard.v1 = wasi-preview1-fd-write-2iov-errno-guard\n\
                    require_target wasm32-core\n\
                    implementation wasm32-core wasi_start implements wasi.stdout-fd-write-2iov-errno-guard.v1 {\n\
                      i32.const 1 @ 4101\n\
                      i32.const 0 @ 4100\n\
                      i32.const 2 @ 4102\n\
                      i32.const 16 @ 4110\n\
                      call_import wasi_snapshot_preview1.fd_write @ 1000\n\
                      i32.eqz @ 45\n\
                      i32.eqz @ 45\n\
                      if @ 0440\n\
                      unreachable @ 00\n\
                      end @ 0b\n\
                      end @ 0b\n\
                    }\n";
        let package = source::parse(text).unwrap();
        let (bytes, _) = link(&package).unwrap();
        assert_eq!(section_ids(&bytes), [1, 2, 3, 5, 7, 10, 11]);
        let decoded = inspect(&bytes, Stage::WasiStdout).unwrap();
        let ops: Vec<_> = decoded[&Role::WasiStart]
            .iter()
            .map(|instruction| instruction.op)
            .collect();
        assert_eq!(
            ops,
            [
                Op::I32Const(1),
                Op::I32Const(0),
                Op::I32Const(2),
                Op::I32Const(16),
                Op::CallImport(HostImport::FdWrite),
                Op::I32Eqz,
                Op::I32Eqz,
                Op::If(10),
                Op::Unreachable,
                Op::End,
                Op::Return,
            ]
        );

        let mut mutated = bytes.clone();
        let payload = mutated
            .windows(wasi::PAYLOAD.len())
            .position(|window| window == wasi::PAYLOAD)
            .unwrap();
        mutated[payload] = b'X';
        let error = inspect(&mutated, Stage::WasiStdout).unwrap_err();
        assert!(error.contains("data image"), "{error}");

        let trailing = [bytes.as_slice(), &[0, 1, 0]].concat();
        let error = inspect(&trailing, Stage::WasiStdout).unwrap_err();
        assert!(error.contains("trailing"), "{error}");
    }
}
