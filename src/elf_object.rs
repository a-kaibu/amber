use crate::{
    common::{Answer, Role, Stage, Target, digest, parse_json, read, require},
    elf_component::{self, Spans},
    native,
    source::Package,
};
use serde::Deserialize;
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

pub const OBJECT_LOADER: &str = "elf64-amber-p2stream-relobj-pc32-v1";
pub const P3_OBJECT_LOADER: &str = "elf64-amber-p3sub-relobj-pc32-v1";
pub(crate) const COMPOSITION_SCHEMA: &str = "amber-object-composition-v1";
pub(crate) const COMPOSITION_SCHEMA_V2: &str = "amber-object-composition-v2";

/// Canonical role order for the closed P2 stream static-library world. This
/// is also the order of role bodies in the existing monolithic archive: the
/// P3-only roles ordered between `copy` and `up_span` in `Role` are not part
/// of this profile.
pub(crate) const LIBRARY_ROLES: [Role; 8] = [
    Role::Add,
    Role::Copy,
    Role::UpSpan,
    Role::UpCommit,
    Role::UpRequirements,
    Role::UpInit,
    Role::UpStep,
    Role::UpReset,
];

/// Canonical role order for the closed P3 fixed-RX executable world. This is
/// exactly `Stage::P3Sub.roles(Target::Native)`; a unit test pins that
/// correspondence because the object bytes themselves do not name a profile.
pub(crate) const EXECUTABLE_ROLES: [Role; 12] = [
    Role::Start,
    Role::Add,
    Role::Copy,
    Role::SubSpan,
    Role::Sub4Span,
    Role::AvgSpan,
    Role::PaethSpan,
    Role::Crc32Span,
    Role::Avg4Span,
    Role::Paeth4Span,
    Role::Png2Span,
    Role::Crc32ChunkSpan,
];

/// The explicitly selected closed-world object profile. Object bytes are
/// canonical but not self-describing: callers must choose this profile from
/// the source package stage or from a strict composition-plan combination.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum ObjectProfile {
    P2StreamStatic,
    P3SubExecutable,
}

impl ObjectProfile {
    pub fn for_stage(stage: Stage) -> Answer<Self> {
        match stage {
            Stage::P2Stream => Ok(Self::P2StreamStatic),
            Stage::P3Sub => Ok(Self::P3SubExecutable),
            _ => Err("relocatable objects require the P2 stream or P3 sub profile".into()),
        }
    }

    pub fn loader(self) -> &'static str {
        match self {
            Self::P2StreamStatic => OBJECT_LOADER,
            Self::P3SubExecutable => P3_OBJECT_LOADER,
        }
    }

    pub(crate) fn schema(self) -> &'static str {
        match self {
            Self::P2StreamStatic => COMPOSITION_SCHEMA,
            Self::P3SubExecutable => COMPOSITION_SCHEMA_V2,
        }
    }

    pub(crate) fn stage(self) -> Stage {
        match self {
            Self::P2StreamStatic => Stage::P2Stream,
            Self::P3SubExecutable => Stage::P3Sub,
        }
    }

    pub(crate) fn roles(self) -> &'static [Role] {
        match self {
            Self::P2StreamStatic => &LIBRARY_ROLES,
            Self::P3SubExecutable => &EXECUTABLE_ROLES,
        }
    }

    pub(crate) fn output_format(self) -> &'static str {
        match self {
            Self::P2StreamStatic => "static",
            Self::P3SubExecutable => "executable",
        }
    }

    pub(crate) fn output_component_format(self) -> Option<elf_component::Format> {
        match self {
            Self::P2StreamStatic => Some(elf_component::Format::Static),
            Self::P3SubExecutable => None,
        }
    }

    pub(crate) fn allows_start(self) -> bool {
        self == Self::P3SubExecutable
    }

    fn partition_name(self) -> &'static str {
        match self {
            Self::P2StreamStatic => "P2 stream object library",
            Self::P3SubExecutable => "P3 sub executable",
        }
    }

    fn role_count_name(self) -> &'static str {
        match self {
            Self::P2StreamStatic => "eight",
            Self::P3SubExecutable => "twelve",
        }
    }

    fn coverage_name(self) -> &'static str {
        match self {
            Self::P2StreamStatic => "P2 stream library",
            Self::P3SubExecutable => "P3 sub executable",
        }
    }
}

const ELF_HEADER: usize = 64;
const SECTION_HEADER: usize = 64;
const SYMBOL_SIZE: usize = 24;
const RELOCATION_SIZE: usize = 24;
const R_X86_64_PC32: u32 = 2;
const SECTIONS: usize = 7;
const TEXT_SECTION: u16 = 1;
const SYMTAB_SECTION: u32 = 2;
const STRTAB_SECTION: u32 = 3;
const RELA_SECTION: usize = 4;
const SHSTRTAB_SECTION: u16 = 6;
const SECTION_NAMES: [&str; 6] = [
    elf_component::TEXT_NAME,
    ".symtab",
    ".strtab",
    ".rela.amber.up",
    ".note.GNU-stack",
    ".shstrtab",
];

#[derive(Debug, Clone, Eq, PartialEq)]
pub(crate) struct Relocation {
    /// Section-relative offset of the four-byte PC32 displacement field.
    /// The opcode is the preceding byte, so this is not the call instruction's
    /// starting offset.
    pub offset: usize,
    pub target: Role,
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub(crate) struct Object {
    /// Explicitly selected profile used to interpret the canonical bytes. The
    /// profile is caller-supplied metadata and is deliberately not represented
    /// in the object file grammar.
    pub profile: ObjectProfile,
    /// Canonical `.amber.up` bytes. All call displacements are zero.
    pub text: Vec<u8>,
    /// Defined contiguous role spans, relative to the start of `.amber.up`.
    pub spans: BTreeMap<Role, (usize, usize)>,
    /// Sorted by displacement-field offset.
    pub relocations: Vec<Relocation>,
}

fn profile_index(profile: ObjectProfile, role: Role) -> Option<usize> {
    profile
        .roles()
        .iter()
        .position(|candidate| *candidate == role)
}

fn require_contiguous(indices: &[usize], what: &str) -> Answer<()> {
    require(!indices.is_empty(), format!("{what} must not be empty"))?;
    for pair in indices.windows(2) {
        require(
            pair[1] == pair[0] + 1,
            format!("{what} must be a contiguous canonical role subset"),
        )?;
    }
    Ok(())
}

fn canonical_order(profile: ObjectProfile, mut roles: Vec<Role>) -> Answer<Vec<Role>> {
    roles.sort_by_key(|role| profile_index(profile, *role).unwrap_or(usize::MAX));
    let indices: Answer<Vec<_>> = roles
        .iter()
        .map(|role| {
            profile_index(profile, *role).ok_or_else(|| {
                format!(
                    "role {} is outside the {} partition",
                    role.name(),
                    profile.partition_name()
                )
            })
        })
        .collect();
    let indices = indices?;
    require(
        indices
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len()
            == indices.len(),
        "duplicate object role",
    )?;
    require_contiguous(&indices, "object roles")?;
    Ok(roles)
}

pub(crate) fn canonical_subset(profile: ObjectProfile, roles: &[Role]) -> Answer<Vec<Role>> {
    canonical_order(profile, roles.to_vec())
}

pub fn parse_role_list_for_profile(text: &str, profile: ObjectProfile) -> Answer<Vec<Role>> {
    let roles: Answer<Vec<_>> = text
        .split(',')
        .map(|name| {
            require(!name.is_empty(), "empty role in comma-separated list")?;
            Role::parse(name)
        })
        .collect();
    canonical_subset(profile, &roles?)
}

/// Parse a role list for the original P2 stream static-library object
/// profile. Profile-aware callers should use `parse_role_list_for_profile`.
pub fn parse_role_list(text: &str) -> Answer<Vec<Role>> {
    parse_role_list_for_profile(text, ObjectProfile::P2StreamStatic)
}

fn u16out(out: &mut Vec<u8>, value: u16) {
    out.extend(value.to_le_bytes());
}

fn u32out(out: &mut Vec<u8>, value: u32) {
    out.extend(value.to_le_bytes());
}

fn u64out(out: &mut Vec<u8>, value: usize) {
    out.extend((value as u64).to_le_bytes());
}

fn align(out: &mut Vec<u8>, alignment: usize) {
    out.resize(out.len().next_multiple_of(alignment), 0);
}

fn string(table: &mut Vec<u8>, value: &str) -> usize {
    let start = table.len();
    table.extend(value.as_bytes());
    table.push(0);
    start
}

fn section_name_table() -> (Vec<u8>, [usize; 6]) {
    let mut table = vec![0];
    let mut offsets = [0; 6];
    for (index, name) in SECTION_NAMES.iter().enumerate() {
        offsets[index] = string(&mut table, name);
    }
    (table, offsets)
}

fn elf_header(shoff: usize) -> Vec<u8> {
    let mut bytes = b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0".to_vec();
    for value in [1u16, 62] {
        u16out(&mut bytes, value);
    }
    u32out(&mut bytes, 1);
    u64out(&mut bytes, 0); // entry
    u64out(&mut bytes, 0); // no program headers
    u64out(&mut bytes, shoff);
    u32out(&mut bytes, 0);
    for value in [
        ELF_HEADER as u16,
        0, // no program-header entry size when none are present
        0,
        SECTION_HEADER as u16,
        SECTIONS as u16,
        SHSTRTAB_SECTION,
    ] {
        u16out(&mut bytes, value);
    }
    bytes
}

fn emit_section(
    bytes: &mut Vec<u8>,
    name: usize,
    kind: u32,
    flags: usize,
    off: usize,
    length: usize,
    link: u32,
    info: u32,
    alignment: usize,
    entry: usize,
) {
    u32out(bytes, name as u32);
    u32out(bytes, kind);
    for value in [flags, 0, off, length] {
        u64out(bytes, value);
    }
    u32out(bytes, link);
    u32out(bytes, info);
    u64out(bytes, alignment);
    u64out(bytes, entry);
}

fn needed_roles(object: &Object) -> Vec<Role> {
    let profile = object.profile;
    let mut needed = vec![false; profile.roles().len()];
    for role in object.spans.keys().chain(
        object
            .relocations
            .iter()
            .map(|relocation| &relocation.target),
    ) {
        if let Some(index) = profile_index(profile, *role) {
            needed[index] = true;
        }
    }
    profile
        .roles()
        .iter()
        .copied()
        .enumerate()
        .filter_map(|(index, role)| needed[index].then_some(role))
        .collect()
}

/// Emit the canonical byte representation. The format deliberately has one
/// representation for each accepted fragment in its explicitly selected
/// profile: fixed section order, fixed strings, zero padding bytes, no
/// trailing bytes, and role symbols ordered by the canonical profile order.
pub(crate) fn emit(object: &Object) -> Vec<u8> {
    let roles = needed_roles(object);
    let mut strings = vec![0];
    let mut symbol_names = BTreeMap::new();
    for role in &roles {
        symbol_names.insert(
            *role,
            string(&mut strings, &format!("amber_role_{}", role.name())),
        );
    }

    let mut symbols = vec![0; SYMBOL_SIZE];
    let mut symbol_index = BTreeMap::new();
    for (index, role) in roles.iter().enumerate() {
        symbol_index.insert(*role, index + 1);
        u32out(&mut symbols, symbol_names[role] as u32);
        symbols.extend([0x12, 2]); // STB_GLOBAL | STT_FUNC, STV_HIDDEN.
        let defined = object.spans.get(role).copied();
        u16out(
            &mut symbols,
            if defined.is_some() { TEXT_SECTION } else { 0 },
        );
        u64out(&mut symbols, defined.map_or(0, |(start, _)| start));
        u64out(&mut symbols, defined.map_or(0, |(start, end)| end - start));
    }

    let mut relocations = Vec::new();
    for relocation in &object.relocations {
        u64out(&mut relocations, relocation.offset);
        let index = symbol_index[&relocation.target] as u64;
        relocations.extend(((index << 32) | u64::from(R_X86_64_PC32)).to_le_bytes());
        relocations.extend((-4i64).to_le_bytes());
    }

    let mut bytes = vec![0; ELF_HEADER];
    bytes.extend(&object.text);
    align(&mut bytes, 8);
    let symtab = bytes.len();
    bytes.extend(&symbols);
    let strtab = bytes.len();
    bytes.extend(&strings);
    align(&mut bytes, 8);
    let rela = bytes.len();
    bytes.extend(&relocations);
    let (shstrings, shnames) = section_name_table();
    let shstrtab = bytes.len();
    bytes.extend(&shstrings);
    align(&mut bytes, 8);
    let shoff = bytes.len();

    bytes.extend([0; SECTION_HEADER]);
    emit_section(
        &mut bytes,
        shnames[0],
        1,
        6,
        ELF_HEADER,
        object.text.len(),
        0,
        0,
        16,
        0,
    );
    emit_section(
        &mut bytes,
        shnames[1],
        2,
        0,
        symtab,
        symbols.len(),
        STRTAB_SECTION,
        1,
        8,
        SYMBOL_SIZE,
    );
    emit_section(
        &mut bytes,
        shnames[2],
        3,
        0,
        strtab,
        strings.len(),
        0,
        0,
        1,
        0,
    );
    emit_section(
        &mut bytes,
        shnames[3],
        4,
        0,
        rela,
        relocations.len(),
        SYMTAB_SECTION,
        u32::from(TEXT_SECTION),
        8,
        RELOCATION_SIZE,
    );
    emit_section(&mut bytes, shnames[4], 1, 0, 0, 0, 0, 0, 1, 0);
    emit_section(
        &mut bytes,
        shnames[5],
        3,
        0,
        shstrtab,
        shstrings.len(),
        0,
        0,
        1,
        0,
    );
    bytes[..ELF_HEADER].copy_from_slice(&elf_header(shoff));
    bytes
}

fn slice(bytes: &[u8], at: usize, length: usize) -> Answer<&[u8]> {
    let end = at.checked_add(length).ok_or("ELF range overflow")?;
    bytes
        .get(at..end)
        .ok_or_else(|| "ELF data outside the file".into())
}

fn u16_at(bytes: &[u8], at: usize) -> Answer<u16> {
    Ok(u16::from_le_bytes(slice(bytes, at, 2)?.try_into().unwrap()))
}

fn u32_at(bytes: &[u8], at: usize) -> Answer<u32> {
    Ok(u32::from_le_bytes(slice(bytes, at, 4)?.try_into().unwrap()))
}

fn u64_at(bytes: &[u8], at: usize) -> Answer<u64> {
    Ok(u64::from_le_bytes(slice(bytes, at, 8)?.try_into().unwrap()))
}

fn usize_at(bytes: &[u8], at: usize) -> Answer<usize> {
    usize::try_from(u64_at(bytes, at)?).map_err(|_| "ELF word too large for host".into())
}

fn i64_at(bytes: &[u8], at: usize) -> Answer<i64> {
    Ok(i64::from_le_bytes(slice(bytes, at, 8)?.try_into().unwrap()))
}

#[derive(Debug, Clone, Copy, Default, Eq, PartialEq)]
struct RawSection {
    name: u32,
    kind: u32,
    flags: usize,
    address: usize,
    off: usize,
    length: usize,
    link: u32,
    info: u32,
    alignment: usize,
    entry: usize,
}

fn raw_section(bytes: &[u8], shoff: usize, index: usize) -> Answer<RawSection> {
    let at = shoff
        .checked_add(
            index
                .checked_mul(SECTION_HEADER)
                .ok_or("ELF section overflow")?,
        )
        .ok_or("ELF section overflow")?;
    Ok(RawSection {
        name: u32_at(bytes, at)?,
        kind: u32_at(bytes, at + 4)?,
        flags: usize_at(bytes, at + 8)?,
        address: usize_at(bytes, at + 16)?,
        off: usize_at(bytes, at + 24)?,
        length: usize_at(bytes, at + 32)?,
        link: u32_at(bytes, at + 40)?,
        info: u32_at(bytes, at + 44)?,
        alignment: usize_at(bytes, at + 48)?,
        entry: usize_at(bytes, at + 56)?,
    })
}

fn validate_section_table(bytes: &[u8], shoff: usize) -> Answer<[RawSection; SECTIONS]> {
    slice(bytes, shoff, SECTIONS * SECTION_HEADER)?;
    let mut sections = [RawSection::default(); SECTIONS];
    for (index, section) in sections.iter_mut().enumerate().skip(1) {
        *section = raw_section(bytes, shoff, index)?;
    }
    require(
        raw_section(bytes, shoff, 0)? == RawSection::default(),
        "ELF null section must be zero",
    )?;

    let (names, name_offsets) = section_name_table();
    let shstr = sections[6];
    require(
        shstr.kind == 3
            && shstr.flags == 0
            && shstr.address == 0
            && shstr.link == 0
            && shstr.info == 0
            && shstr.alignment == 1
            && shstr.entry == 0
            && slice(bytes, shstr.off, shstr.length)? == names.as_slice(),
        "canonical section-name string table mismatch",
    )?;
    for (index, section) in sections.iter().enumerate().skip(1) {
        require(
            section.name as usize == name_offsets[index - 1] && section.address == 0,
            "canonical section order or flags mismatch",
        )?;
    }

    let [_, text, symtab, strtab, rela, note, _] = sections;
    require(
        text.kind == 1
            && text.flags == 6
            && text.link == 0
            && text.info == 0
            && text.alignment == 16
            && text.entry == 0
            && text.length > 0,
        "canonical .amber.up section mismatch",
    )?;
    require(
        symtab.kind == 2
            && symtab.flags == 0
            && symtab.link == STRTAB_SECTION
            && symtab.info == 1
            && symtab.alignment == 8
            && symtab.entry == SYMBOL_SIZE,
        "canonical object symbol-table section mismatch",
    )?;
    require(
        strtab.kind == 3
            && strtab.flags == 0
            && strtab.link == 0
            && strtab.info == 0
            && strtab.alignment == 1
            && strtab.entry == 0,
        "canonical object string-table section mismatch",
    )?;
    require(
        rela.kind == 4
            && rela.flags == 0
            && rela.link == SYMTAB_SECTION
            && rela.info == u32::from(TEXT_SECTION)
            && rela.alignment == 8
            && rela.entry == RELOCATION_SIZE,
        "canonical object relocation section mismatch",
    )?;
    require(
        note.kind == 1
            && note.flags == 0
            && note.off == 0
            && note.length == 0
            && note.link == 0
            && note.info == 0
            && note.alignment == 1
            && note.entry == 0,
        "canonical empty GNU-stack note mismatch",
    )?;
    for section in [text, symtab, strtab, rela] {
        slice(bytes, section.off, section.length)?;
    }
    Ok(sections)
}

fn c_string<'a>(table: &'a [u8], at: usize) -> Answer<&'a [u8]> {
    let data = table.get(at..).ok_or("ELF string index outside table")?;
    let end = data
        .iter()
        .position(|byte| *byte == 0)
        .ok_or("unterminated ELF string")?;
    Ok(&data[..end])
}

fn parse_role_symbol(name: &[u8], profile: ObjectProfile) -> Answer<Role> {
    let name = std::str::from_utf8(name).map_err(|_| "non-UTF8 object symbol name")?;
    let local = name
        .strip_prefix("amber_role_")
        .ok_or("object symbol is not an internal amber_role_* function")?;
    let role = Role::parse(local)?;
    require(
        profile_index(profile, role).is_some(),
        format!(
            "object symbol names a role outside the {} partition",
            profile.partition_name()
        ),
    )?;
    require(
        name == format!("amber_role_{}", role.name()),
        "non-canonical object symbol name",
    )?;
    Ok(role)
}

/// Strictly parse and validate one canonical relocatable fragment under the
/// explicitly selected profile. Successful parsing includes byte-for-byte
/// canonical regeneration, so malformed padding, section ordering, symbol
/// ordering, or trailing data cannot be accepted.
pub(crate) fn parse(bytes: &[u8], profile: ObjectProfile) -> Answer<Object> {
    require(bytes.len() >= ELF_HEADER, "truncated ELF object")?;
    require(
        &bytes[..16] == b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0"
            && u16_at(bytes, 16)? == 1
            && u16_at(bytes, 18)? == 62
            && u32_at(bytes, 20)? == 1
            && u64_at(bytes, 24)? == 0
            && u64_at(bytes, 32)? == 0
            && u32_at(bytes, 48)? == 0
            && u16_at(bytes, 52)? as usize == ELF_HEADER
            && u16_at(bytes, 54)? == 0
            && u16_at(bytes, 56)? == 0
            && u16_at(bytes, 58)? as usize == SECTION_HEADER
            && u16_at(bytes, 60)? as usize == SECTIONS
            && u16_at(bytes, 62)? == SHSTRTAB_SECTION,
        "unsupported relocatable object ELF header",
    )?;
    let sections = validate_section_table(bytes, usize_at(bytes, 40)?)?;
    let text_header = sections[1];
    let symtab_header = sections[2];
    let strtab_header = sections[3];
    let rela_header = sections[RELA_SECTION];
    let text = slice(bytes, text_header.off, text_header.length)?.to_vec();
    let symtab = slice(bytes, symtab_header.off, symtab_header.length)?;
    let strings = slice(bytes, strtab_header.off, strtab_header.length)?;
    let rela = slice(bytes, rela_header.off, rela_header.length)?;
    require(
        !strings.is_empty() && strings[0] == 0 && strings.last() == Some(&0),
        "invalid object string table",
    )?;
    require(
        symtab.len() >= 2 * SYMBOL_SIZE && symtab.len() % SYMBOL_SIZE == 0,
        "invalid object symbol-table length",
    )?;
    require(
        symtab[..SYMBOL_SIZE].iter().all(|byte| *byte == 0),
        "object null symbol must be zero",
    )?;

    let count = symtab.len() / SYMBOL_SIZE;
    let mut symbol_roles = vec![None];
    let mut spans = BTreeMap::new();
    let mut defined_roles = Vec::new();
    let mut previous_index = None;
    for index in 1..count {
        let at = index * SYMBOL_SIZE;
        let name = c_string(strings, u32_at(symtab, at)? as usize)?;
        let role = parse_role_symbol(name, profile)?;
        let role_index = profile_index(profile, role).unwrap();
        if let Some(previous) = previous_index {
            require(
                role_index > previous,
                "object role symbols are not unique or canonically ordered",
            )?;
        }
        previous_index = Some(role_index);
        require(
            symtab[at + 4] == 0x12 && symtab[at + 5] == 2,
            "object symbols must be hidden global functions",
        )?;
        let shndx = u16_at(symtab, at + 6)?;
        let value = usize_at(symtab, at + 8)?;
        let size = usize_at(symtab, at + 16)?;
        match shndx {
            0 => require(
                value == 0 && size == 0,
                "undefined object role symbol must be empty",
            )?,
            TEXT_SECTION => {
                require(
                    size > 0
                        && size <= 4096
                        && value.checked_add(size).is_some_and(|end| end <= text.len()),
                    "defined object role span outside .amber.up",
                )?;
                spans.insert(role, (value, value + size));
                defined_roles.push(role);
            }
            _ => return Err("object role symbol uses a non-text section".into()),
        }
        symbol_roles.push(Some(role));
    }

    let defined_indices: Vec<_> = defined_roles
        .iter()
        .filter_map(|role| profile_index(profile, *role))
        .collect();
    require_contiguous(&defined_indices, "defined object roles")?;
    let mut cursor = 0;
    for role in &defined_roles {
        let (start, end) = spans[role];
        require(
            start == cursor && end > start,
            "defined object role spans must cover .amber.up consecutively",
        )?;
        cursor = end;
    }
    require(
        cursor == text.len(),
        "defined object role spans must cover all .amber.up bytes",
    )?;

    require(
        rela.len() % RELOCATION_SIZE == 0,
        "truncated object relocation table",
    )?;
    let mut relocations = Vec::new();
    let mut previous_offset = None;
    for entry in rela.chunks_exact(RELOCATION_SIZE) {
        let offset = usize_at(entry, 0)?;
        let info = u64_at(entry, 8)?;
        let addend = i64_at(entry, 16)?;
        let kind = info as u32;
        let symbol =
            usize::try_from(info >> 32).map_err(|_| "object relocation symbol index too large")?;
        require(
            kind == R_X86_64_PC32 && addend == -4,
            "object relocation must be R_X86_64_PC32 with addend -4",
        )?;
        require(
            symbol > 0 && symbol < symbol_roles.len(),
            "object relocation has an invalid symbol index",
        )?;
        require(
            offset >= 1 && offset.checked_add(4).is_some_and(|end| end <= text.len()),
            "object PC32 relocation field outside .amber.up",
        )?;
        if let Some(previous) = previous_offset {
            require(
                offset > previous,
                "object relocation offsets must be sorted and unique",
            )?;
        }
        previous_offset = Some(offset);
        relocations.push(Relocation {
            offset,
            target: symbol_roles[symbol].unwrap(),
        });
    }

    let object = Object {
        profile,
        text,
        spans,
        relocations,
    };
    for index in 1..symbol_roles.len() {
        let role = symbol_roles[index].unwrap();
        if !object.spans.contains_key(&role) {
            require(
                object
                    .relocations
                    .iter()
                    .any(|relocation| relocation.target == role),
                "unused undefined object role symbol",
            )?;
        }
    }
    let calls = native::unresolved_call_fields(&object.text, &object.spans, profile.stage())?;
    let relocation_offsets: Vec<_> = object
        .relocations
        .iter()
        .map(|relocation| relocation.offset)
        .collect();
    require(
        calls == relocation_offsets,
        "object PC32 relocations and zero-displacement call instructions differ",
    )?;
    require(
        emit(&object) == bytes,
        "relocatable object is not in canonical byte form",
    )?;
    Ok(object)
}

/// Encode selected contiguous profile roles as one canonical open fragment.
/// The fragment carries no proof scope and is not a verifiable final artifact.
pub fn encode(package: &Package, roles: &[Role]) -> Answer<Vec<u8>> {
    let profile = ObjectProfile::for_stage(package.stage)?;
    let roles = canonical_subset(profile, roles)?;
    let fragment = native::encode_fragment(package, &roles, profile.allows_start())?;
    for relocation in &fragment.relocations {
        require(
            profile_index(profile, relocation.target).is_some(),
            format!(
                "fragment call target {} is outside the {} partition",
                relocation.target.name(),
                profile.partition_name()
            ),
        )?;
    }
    let object = Object {
        profile,
        text: fragment.text,
        spans: fragment.spans,
        relocations: fragment
            .relocations
            .into_iter()
            .map(|relocation| Relocation {
                offset: relocation.offset,
                target: relocation.target,
            })
            .collect(),
    };
    let bytes = emit(&object);
    parse(&bytes, profile)?;
    Ok(bytes)
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct CompositionPlan {
    schema: String,
    stage: Stage,
    target: Target,
    object_loader: String,
    output_format: String,
    #[serde(default)]
    workspace: Option<String>,
    objects: Vec<PlanObject>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct PlanObject {
    path: String,
    digest: String,
    roles: Vec<Role>,
}

#[derive(Debug)]
pub struct Composition {
    pub bytes: Vec<u8>,
    pub spans: Spans,
    pub workspace: Option<String>,
    pub objects: usize,
    pub stage: Stage,
    pub format: Option<elf_component::Format>,
    pub object_loader: &'static str,
    pub output_format: &'static str,
}

fn valid_digest(text: &str) -> bool {
    text.len() == 64
        && text
            .bytes()
            .all(|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase())
}

fn object_path(base: &Path, value: &str) -> Answer<PathBuf> {
    require(
        !value.is_empty() && !value.contains(['\\', ':', '\0']),
        format!("expected a plan-relative object path: {value}"),
    )?;
    let path = PathBuf::from(value);
    require(
        !path.is_absolute()
            && path
                .components()
                .all(|component| matches!(component, std::path::Component::Normal(_))),
        format!("object path escapes the composition plan directory: {value}"),
    )?;
    Ok(base.join(path))
}

fn actual_roles(object: &Object) -> Vec<Role> {
    object.spans.keys().copied().collect()
}

fn composition_profile(plan: &CompositionPlan) -> Answer<ObjectProfile> {
    let p2_profile = ObjectProfile::P2StreamStatic;
    let p3_profile = ObjectProfile::P3SubExecutable;
    let p2 = plan.schema == p2_profile.schema()
        && plan.stage == p2_profile.stage()
        && plan.target == Target::Native
        && plan.object_loader == p2_profile.loader()
        && plan.output_format == p2_profile.output_format();
    let p3 = plan.schema == p3_profile.schema()
        && plan.stage == p3_profile.stage()
        && plan.target == Target::Native
        && plan.object_loader == p3_profile.loader()
        && plan.output_format == p3_profile.output_format();
    match (p2, p3) {
        (true, false) => Ok(ObjectProfile::P2StreamStatic),
        (false, true) => Ok(ObjectProfile::P3SubExecutable),
        _ => Err(
            "unsupported object composition schema, stage, target, loader or output format".into(),
        ),
    }
}

/// Compose canonical fragments into the closed final-artifact format selected
/// by the strict plan profile. The composition inputs are open and unproven.
/// This function therefore runs the same strict final-artifact inspection as a
/// sanity check before callers are allowed to write the resulting artifact.
pub fn compose(plan_path: &Path) -> Answer<Composition> {
    let plan_bytes = read(plan_path)?;
    let plan: CompositionPlan = parse_json(&plan_bytes)?;
    let profile = composition_profile(&plan)?;
    if let Some(workspace) = &plan.workspace {
        require(
            valid_digest(workspace),
            "workspace must be a lowercase sha256 digest",
        )?;
    }
    require(
        !plan.objects.is_empty() && plan.objects.len() <= profile.roles().len(),
        format!(
            "composition requires one to {} disjoint role objects",
            profile.role_count_name()
        ),
    )?;
    let base = plan_path.parent().unwrap_or_else(|| Path::new("."));
    let mut inputs = Vec::new();
    for spec in &plan.objects {
        require(
            valid_digest(&spec.digest),
            "object digest must be lowercase sha256",
        )?;
        let declared = canonical_subset(profile, &spec.roles)
            .map_err(|error| format!("{}: {error}", spec.path))?;
        let path = object_path(base, &spec.path)?;
        let bytes = read(&path)?;
        require(
            digest(&bytes) == spec.digest,
            format!("object digest mismatch: {}", spec.path),
        )?;
        let object = parse(&bytes, profile).map_err(|error| format!("{}: {error}", spec.path))?;
        require(
            actual_roles(&object) == declared,
            format!(
                "object defined roles differ from the composition plan: {}",
                spec.path
            ),
        )?;
        inputs.push(object);
    }

    let mut owner = vec![usize::MAX; profile.roles().len()];
    for (input_index, object) in inputs.iter().enumerate() {
        for role in object.spans.keys() {
            let index = profile_index(profile, *role).unwrap();
            require(
                owner[index] == usize::MAX,
                format!("duplicate composed role {}", role.name()),
            )?;
            owner[index] = input_index;
        }
    }
    require(
        owner.iter().all(|input| *input != usize::MAX),
        format!(
            "composed objects do not cover all {} {} roles",
            profile.role_count_name(),
            profile.coverage_name()
        ),
    )?;

    let mut text = Vec::new();
    let mut relative = BTreeMap::new();
    let mut object_bases = vec![None; inputs.len()];
    for (role_index, role) in profile.roles().iter().enumerate() {
        let input_index = owner[role_index];
        let object = &inputs[input_index];
        let (start, end) = object.spans[role];
        let base = match object_bases[input_index] {
            Some(base) => {
                require(
                    text.len() == base + start,
                    "object role spacing changed during canonical composition",
                )?;
                base
            }
            None => {
                require(start == 0, "object first role does not start .amber.up")?;
                object_bases[input_index] = Some(text.len());
                text.len()
            }
        };
        let bytes = &object.text[start..end];
        let begin = text.len();
        text.extend(bytes);
        relative.insert(*role, (begin, text.len()));
        debug_assert_eq!(begin, base + start);
    }

    for (input_index, object) in inputs.iter().enumerate() {
        let base = object_bases[input_index].expect("every input defines a role");
        for relocation in &object.relocations {
            let target = relative.get(&relocation.target).ok_or_else(|| {
                format!(
                    "unresolved composed relocation to {}",
                    relocation.target.name()
                )
            })?;
            let place = base + relocation.offset;
            require(place + 4 <= text.len(), "composed PC32 field outside text")?;
            let displacement = i64::try_from(target.0)
                .map_err(|_| "relocation target too large")?
                - 4
                - i64::try_from(place).map_err(|_| "relocation place too large")?;
            let displacement = i32::try_from(displacement)
                .map_err(|_| "composed PC32 relocation outside rel32 range")?;
            text[place..place + 4].copy_from_slice(&displacement.to_le_bytes());
        }
    }

    let origin = match profile {
        ObjectProfile::P2StreamStatic => elf_component::static_text_origin(),
        ObjectProfile::P3SubExecutable => native::TEXT,
    };
    let spans: Spans = relative
        .into_iter()
        .map(|(role, (start, end))| (role, (origin + start, origin + end)))
        .collect();
    let bytes = match profile {
        ObjectProfile::P2StreamStatic => {
            let bytes = elf_component::static_archive(&text, &spans);
            elf_component::inspect(
                &bytes,
                &spans,
                Stage::P2Stream,
                elf_component::Format::Static,
                &elf_component::EXPORTS,
            )?;
            bytes
        }
        ObjectProfile::P3SubExecutable => {
            let bytes = native::fixed_rx_executable(&text);
            native::inspect(&bytes, &spans, Stage::P3Sub)?;
            bytes
        }
    };
    Ok(Composition {
        bytes,
        spans,
        workspace: plan.workspace,
        objects: inputs.len(),
        stage: profile.stage(),
        format: profile.output_component_format(),
        object_loader: profile.loader(),
        output_format: profile.output_format(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{elf_component::Format, source};
    use serde_json::json;
    use std::{fs, process};

    fn package() -> Package {
        source::parse(include_str!("../examples/up-stream-sse2.amber")).unwrap()
    }

    fn p3_package() -> Package {
        source::parse(include_str!("../examples/p3-sub.amber")).unwrap()
    }

    fn test_dir(name: &str) -> PathBuf {
        let path =
            std::env::temp_dir().join(format!("amber-elf-object-test-{}-{name}", process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).unwrap();
        path
    }

    fn shoff(bytes: &[u8]) -> usize {
        u64_at(bytes, 40).unwrap() as usize
    }

    fn section_header_at(bytes: &[u8], index: usize) -> usize {
        shoff(bytes) + index * SECTION_HEADER
    }

    fn section_range(bytes: &[u8], index: usize) -> (usize, usize) {
        let at = section_header_at(bytes, index);
        (
            u64_at(bytes, at + 24).unwrap() as usize,
            u64_at(bytes, at + 32).unwrap() as usize,
        )
    }

    fn put_u16(bytes: &mut [u8], at: usize, value: u16) {
        bytes[at..at + 2].copy_from_slice(&value.to_le_bytes());
    }

    fn put_u32(bytes: &mut [u8], at: usize, value: u32) {
        bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }

    fn put_u64(bytes: &mut [u8], at: usize, value: u64) {
        bytes[at..at + 8].copy_from_slice(&value.to_le_bytes());
    }

    fn find(haystack: &[u8], needle: &[u8]) -> usize {
        haystack
            .windows(needle.len())
            .position(|window| window == needle)
            .unwrap()
    }

    #[test]
    fn object_roundtrip_is_canonical_and_uses_hidden_internal_role_symbols() {
        let package = package();
        let bytes = encode(&package, &[Role::UpStep, Role::UpReset]).unwrap();
        let object = parse(&bytes, ObjectProfile::P2StreamStatic).unwrap();
        assert_eq!(emit(&object), bytes);
        assert_eq!(actual_roles(&object), vec![Role::UpStep, Role::UpReset]);
        assert_eq!(object.relocations.len(), 2);
        assert!(
            object
                .relocations
                .iter()
                .all(|relocation| relocation.target == Role::UpCommit)
        );
        assert!(
            object
                .relocations
                .windows(2)
                .all(|pair| pair[0].offset < pair[1].offset)
        );
        assert!(find(&bytes, b"amber_role_up_commit") > 0);
        assert!(find(&bytes, b"amber_role_up_step") > 0);
        assert!(
            !bytes
                .windows(b"amber_up_".len())
                .any(|window| window == b"amber_up_"),
            "objects must not carry the public C ABI symbols"
        );
        let text_start = object.spans[&Role::UpStep].0;
        let text_end = object.spans[&Role::UpReset].1;
        assert_eq!(text_start, 0);
        assert_eq!(text_end, object.text.len());
    }

    #[test]
    fn object_role_selection_must_be_a_contiguous_library_subset() {
        let package = package();
        assert!(encode(&package, &[Role::Start]).is_err());
        assert!(encode(&package, &[Role::Add, Role::UpSpan]).is_err());
        assert!(encode(&package, &[Role::Add, Role::Add]).is_err());
        assert!(parse_role_list("copy,add").unwrap() == vec![Role::Add, Role::Copy]);
        assert!(parse_role_list("up_step").unwrap() == vec![Role::UpStep]);
        assert!(parse_role_list("up_requirements,up_step").is_err());
    }

    #[test]
    fn executable_profile_order_matches_stage_and_selection_is_contiguous() {
        assert_eq!(
            EXECUTABLE_ROLES.as_slice(),
            Stage::P3Sub.roles(Target::Native).as_slice()
        );
        let profile = ObjectProfile::P3SubExecutable;
        assert_eq!(
            parse_role_list_for_profile("add,start", profile).unwrap(),
            vec![Role::Start, Role::Add]
        );
        assert_eq!(
            parse_role_list_for_profile("png2_span", profile).unwrap(),
            vec![Role::Png2Span]
        );
        assert!(parse_role_list_for_profile("start,copy", profile).is_err());
        assert!(parse_role_list_for_profile("up_step", profile).is_err());
        assert!(canonical_subset(profile, &[]).is_err());
        assert!(parse_role_list("start").is_err());
        assert!(canonical_subset(ObjectProfile::P2StreamStatic, &[]).is_err());
    }

    #[test]
    fn p3_objects_carry_start_and_png2_relocations_and_reject_wrong_profile() {
        let p3 = p3_package();
        let start_bytes = encode(&p3, &[Role::Start]).unwrap();
        let start = parse(&start_bytes, ObjectProfile::P3SubExecutable).unwrap();
        assert_eq!(start.profile, ObjectProfile::P3SubExecutable);
        assert_eq!(actual_roles(&start), vec![Role::Start]);
        assert_eq!(start.relocations.len(), 1);
        assert_eq!(start.relocations[0].target, Role::Add);
        assert!(find(&start_bytes, b"amber_role_start") > 0);
        assert!(find(&start_bytes, b"amber_role_add") > 0);
        assert!(parse(&start_bytes, ObjectProfile::P2StreamStatic).is_err());

        let png2_bytes = encode(&p3, &[Role::Png2Span]).unwrap();
        let png2 = parse(&png2_bytes, ObjectProfile::P3SubExecutable).unwrap();
        assert_eq!(actual_roles(&png2), vec![Role::Png2Span]);
        let targets: Vec<_> = png2
            .relocations
            .iter()
            .map(|relocation| relocation.target)
            .collect();
        assert_eq!(targets, vec![Role::SubSpan, Role::PaethSpan]);
        assert!(parse(&png2_bytes, ObjectProfile::P2StreamStatic).is_err());

        let p2_bytes = encode(&package(), &[Role::UpStep, Role::UpReset]).unwrap();
        assert!(parse(&p2_bytes, ObjectProfile::P3SubExecutable).is_err());
        assert!(encode(&p3, &[Role::UpStep]).is_err());
        assert!(encode(&p3, &[Role::Start, Role::Copy]).is_err());
        assert!(encode(&package(), &[Role::Start]).is_err());
    }

    #[test]
    fn exact_annotations_apply_to_zero_object_call_bytes() {
        let original = include_str!("../examples/up-stream-sse2.amber");
        let needle = "  call up_span\n  pop rdx";
        assert!(original.contains(needle));
        let positive =
            source::parse(&original.replacen(needle, "  call up_span @ e800000000\n  pop rdx", 1))
                .unwrap();
        assert!(encode(&positive, &[Role::UpSpan, Role::UpCommit]).is_ok());

        let negative =
            source::parse(&original.replacen(needle, "  call up_span @ e801000000\n  pop rdx", 1))
                .unwrap();
        let error = encode(&negative, &[Role::UpSpan, Role::UpCommit]).unwrap_err();
        assert!(error.contains("exact encoding"), "{error}");
    }

    #[test]
    fn malformed_objects_are_rejected() {
        let package = package();
        let simple = encode(&package, &[Role::Add, Role::Copy]).unwrap();
        let calling = encode(&package, &[Role::UpStep, Role::UpReset]).unwrap();
        let cases: Vec<(String, Vec<u8>)> = vec![
            ("wrong ELF class".into(), {
                let mut bad = simple.clone();
                bad[4] = 1;
                bad
            }),
            ("wrong ELF type".into(), {
                let mut bad = simple.clone();
                put_u16(&mut bad, 16, 2);
                bad
            }),
            ("wrong machine".into(), {
                let mut bad = simple.clone();
                put_u16(&mut bad, 18, 0x28);
                bad
            }),
            ("wrong section count".into(), {
                let mut bad = simple.clone();
                put_u16(&mut bad, 60, 8);
                bad
            }),
            ("wrong section type".into(), {
                let mut bad = simple.clone();
                let at = section_header_at(&bad, 1) + 4;
                put_u32(&mut bad, at, 0);
                bad
            }),
            ("trailing data".into(), {
                let mut bad = simple.clone();
                bad.push(0);
                bad
            }),
            ("corrupt section names".into(), {
                let mut bad = simple.clone();
                let (off, _) = section_range(&bad, 6);
                bad[off + 1] = b'X';
                bad
            }),
            ("weak role symbol".into(), {
                let mut bad = simple.clone();
                let (symtab, _) = section_range(&bad, 2);
                bad[symtab + SYMBOL_SIZE + 4] = 0x22;
                bad
            }),
            ("local role symbol".into(), {
                let mut bad = simple.clone();
                let (symtab, _) = section_range(&bad, 2);
                bad[symtab + SYMBOL_SIZE + 4] = 0x02;
                bad
            }),
            ("default-visibility role symbol".into(), {
                let mut bad = simple.clone();
                let (symtab, _) = section_range(&bad, 2);
                bad[symtab + SYMBOL_SIZE + 5] = 0;
                bad
            }),
            ("internal-visibility role symbol".into(), {
                let mut bad = simple.clone();
                let (symtab, _) = section_range(&bad, 2);
                bad[symtab + SYMBOL_SIZE + 5] = 1;
                bad
            }),
            ("protected-visibility role symbol".into(), {
                let mut bad = simple.clone();
                let (symtab, _) = section_range(&bad, 2);
                bad[symtab + SYMBOL_SIZE + 5] = 3;
                bad
            }),
            ("absolute role symbol".into(), {
                let mut bad = simple.clone();
                let (symtab, _) = section_range(&bad, 2);
                put_u16(&mut bad, symtab + SYMBOL_SIZE + 6, 0xfff1);
                bad
            }),
            ("duplicate role symbols".into(), {
                let mut bad = simple.clone();
                let (symtab, _) = section_range(&bad, 2);
                let first_name = u32_at(&bad, symtab + SYMBOL_SIZE).unwrap();
                put_u32(&mut bad, symtab + 2 * SYMBOL_SIZE, first_name);
                bad
            }),
            ("non-role symbol name".into(), {
                let mut bad = simple.clone();
                let (strtab, length) = section_range(&bad, 3);
                let at = strtab + find(&bad[strtab..strtab + length], b"amber_role_add");
                bad[at] = b'X';
                bad
            }),
            ("span gap".into(), {
                let mut bad = simple.clone();
                let (symtab, _) = section_range(&bad, 2);
                let copy_value = symtab + 2 * SYMBOL_SIZE + 8;
                let value = u64_at(&bad, copy_value).unwrap();
                put_u64(&mut bad, copy_value, value + 1);
                bad
            }),
            ("span overlap".into(), {
                let mut bad = simple.clone();
                let (symtab, _) = section_range(&bad, 2);
                let copy_value = symtab + 2 * SYMBOL_SIZE + 8;
                let value = u64_at(&bad, copy_value).unwrap();
                put_u64(&mut bad, copy_value, value - 1);
                bad
            }),
            ("empty span".into(), {
                let mut bad = simple.clone();
                let (symtab, _) = section_range(&bad, 2);
                put_u64(&mut bad, symtab + SYMBOL_SIZE + 16, 0);
                bad
            }),
            ("wrong relocation type".into(), {
                let mut bad = calling.clone();
                let (rela, _) = section_range(&bad, RELA_SECTION);
                bad[rela + 8] = 3;
                bad
            }),
            ("wrong relocation addend".into(), {
                let mut bad = calling.clone();
                let (rela, _) = section_range(&bad, RELA_SECTION);
                put_u64(&mut bad, rela + 16, (-3i64) as u64);
                bad
            }),
            ("unresolved relocation symbol index".into(), {
                let mut bad = calling.clone();
                let (rela, _) = section_range(&bad, RELA_SECTION);
                put_u64(&mut bad, rela + 8, (99u64 << 32) | u64::from(R_X86_64_PC32));
                bad
            }),
            ("wrong relocation offset".into(), {
                let mut bad = calling.clone();
                let (rela, _) = section_range(&bad, RELA_SECTION);
                let offset = u64_at(&bad, rela).unwrap();
                put_u64(&mut bad, rela, offset + 1);
                bad
            }),
            ("huge relocation offset".into(), {
                let mut bad = calling.clone();
                let (rela, _) = section_range(&bad, RELA_SECTION);
                put_u64(&mut bad, rela, u64::MAX);
                bad
            }),
            ("missing relocation row".into(), {
                let mut bad = calling.clone();
                let at = section_header_at(&bad, RELA_SECTION) + 32;
                put_u64(&mut bad, at, 0);
                bad
            }),
            ("duplicate relocation offsets".into(), {
                let mut bad = calling.clone();
                let (rela, _) = section_range(&bad, RELA_SECTION);
                let first = u64_at(&bad, rela).unwrap();
                put_u64(&mut bad, rela + RELOCATION_SIZE, first);
                bad
            }),
            ("nonzero call displacement".into(), {
                let mut bad = calling.clone();
                let (rela, _) = section_range(&bad, RELA_SECTION);
                let relocation = u64_at(&bad, rela).unwrap() as usize;
                let (text, _) = section_range(&bad, 1);
                bad[text + relocation] = 1;
                bad
            }),
        ];
        assert_eq!(cases.len(), 26);
        for (name, bytes) in cases {
            assert!(
                parse(&bytes, ObjectProfile::P2StreamStatic).is_err(),
                "{name} unexpectedly parsed"
            );
        }
    }

    #[derive(Clone)]
    struct PlanEntry {
        path: String,
        digest: String,
        roles: Vec<Role>,
    }

    fn fragment_entries(directory: &Path, package: &Package) -> Vec<PlanEntry> {
        let groups: [(&str, &[Role]); 5] = [
            ("add-copy.o", &[Role::Add, Role::Copy]),
            ("span-commit.o", &[Role::UpSpan, Role::UpCommit]),
            ("requirements.o", &[Role::UpRequirements]),
            ("init.o", &[Role::UpInit]),
            ("step-reset.o", &[Role::UpStep, Role::UpReset]),
        ];
        groups
            .into_iter()
            .map(|(name, roles)| {
                let bytes = encode(package, roles).unwrap();
                fs::write(directory.join(name), &bytes).unwrap();
                PlanEntry {
                    path: name.into(),
                    digest: digest(&bytes),
                    roles: roles.to_vec(),
                }
            })
            .collect()
    }

    fn write_profile_plan(
        directory: &Path,
        name: &str,
        entries: &[PlanEntry],
        profile: ObjectProfile,
    ) -> PathBuf {
        let objects: Vec<_> = entries
            .iter()
            .map(|entry| {
                json!({
                    "path": entry.path,
                    "digest": entry.digest,
                    "roles": entry.roles,
                })
            })
            .collect();
        let plan = json!({
            "schema": profile.schema(),
            "stage": profile.stage(),
            "target": Target::Native,
            "object_loader": profile.loader(),
            "output_format": profile.output_format(),
            "objects": objects,
        });
        let path = directory.join(name);
        let mut bytes = serde_json::to_vec_pretty(&plan).unwrap();
        bytes.push(b'\n');
        fs::write(&path, bytes).unwrap();
        path
    }

    fn write_plan(directory: &Path, name: &str, entries: &[PlanEntry]) -> PathBuf {
        write_profile_plan(directory, name, entries, ObjectProfile::P2StreamStatic)
    }

    fn write_p3_plan(directory: &Path, name: &str, entries: &[PlanEntry]) -> PathBuf {
        write_profile_plan(directory, name, entries, ObjectProfile::P3SubExecutable)
    }

    fn edit_plan(
        source: &Path,
        directory: &Path,
        name: &str,
        change: impl FnOnce(&mut serde_json::Value),
    ) -> PathBuf {
        let mut plan: serde_json::Value =
            serde_json::from_slice(&fs::read(source).unwrap()).unwrap();
        change(&mut plan);
        let path = directory.join(name);
        let mut bytes = serde_json::to_vec_pretty(&plan).unwrap();
        bytes.push(b'\n');
        fs::write(&path, bytes).unwrap();
        path
    }

    fn composition_fixture(name: &str) -> (PathBuf, Vec<PlanEntry>, Vec<u8>, Spans) {
        let directory = test_dir(name);
        let package = package();
        let entries = fragment_entries(&directory, &package);
        let (monolithic, spans, _) =
            elf_component::link(&package, Format::Static, &elf_component::EXPORTS).unwrap();
        (directory, entries, monolithic, spans)
    }

    fn p3_fragment_entries(directory: &Path, package: &Package) -> Vec<PlanEntry> {
        // Seven nonempty contiguous intervals whose union is the complete
        // twelve-role closed executable partition. Keeping `start` and `png2`
        // in separate fragments exercises cross-object start->add and
        // png2->sub/paeth PC32 relocations.
        let groups: [(&str, &[Role]); 7] = [
            ("p3-start.o", &[Role::Start]),
            ("p3-add-copy.o", &[Role::Add, Role::Copy]),
            (
                "p3-row-filters.o",
                &[
                    Role::SubSpan,
                    Role::Sub4Span,
                    Role::AvgSpan,
                    Role::PaethSpan,
                ],
            ),
            ("p3-crc32.o", &[Role::Crc32Span]),
            ("p3-bpp4.o", &[Role::Avg4Span, Role::Paeth4Span]),
            ("p3-png2.o", &[Role::Png2Span]),
            ("p3-chunk.o", &[Role::Crc32ChunkSpan]),
        ];
        groups
            .into_iter()
            .map(|(name, roles)| {
                let bytes = encode(package, roles).unwrap();
                fs::write(directory.join(name), &bytes).unwrap();
                PlanEntry {
                    path: name.into(),
                    digest: digest(&bytes),
                    roles: roles.to_vec(),
                }
            })
            .collect()
    }

    fn p3_composition_fixture(name: &str) -> (PathBuf, Vec<PlanEntry>, Vec<u8>, Spans) {
        let directory = test_dir(name);
        let package = p3_package();
        let entries = p3_fragment_entries(&directory, &package);
        let (monolithic, spans, _) = native::link(&package).unwrap();
        (directory, entries, monolithic, spans)
    }

    #[test]
    fn composition_matches_monolithic_archive_and_input_order_is_irrelevant() {
        let (directory, entries, monolithic, monolithic_spans) = composition_fixture("positive");
        let forward = compose(&write_plan(&directory, "forward.json", &entries)).unwrap();
        assert_eq!(forward.stage, Stage::P2Stream);
        assert_eq!(forward.format, Some(Format::Static));
        assert_eq!(forward.output_format, "static");
        assert_eq!(forward.bytes, monolithic);
        assert_eq!(forward.spans, monolithic_spans);

        let mut reversed_entries = entries.clone();
        reversed_entries.reverse();
        let reversed =
            compose(&write_plan(&directory, "reversed.json", &reversed_entries)).unwrap();
        assert_eq!(reversed.bytes, forward.bytes);
        assert_eq!(reversed.spans, forward.spans);
    }

    #[test]
    fn p3_composition_matches_monolithic_executable_and_input_order_is_irrelevant() {
        let (directory, entries, monolithic, monolithic_spans) =
            p3_composition_fixture("p3-positive");
        let forward = compose(&write_p3_plan(&directory, "forward.json", &entries)).unwrap();
        assert_eq!(forward.stage, Stage::P3Sub);
        assert_eq!(forward.format, None);
        assert_eq!(forward.output_format, "executable");
        assert_eq!(forward.object_loader, P3_OBJECT_LOADER);
        assert_eq!(forward.bytes, monolithic);
        assert_eq!(forward.spans, monolithic_spans);

        let mut reversed_entries = entries.clone();
        reversed_entries.reverse();
        let reversed = compose(&write_p3_plan(
            &directory,
            "reversed.json",
            &reversed_entries,
        ))
        .unwrap();
        assert_eq!(reversed.bytes, forward.bytes);
        assert_eq!(reversed.spans, forward.spans);
    }

    #[test]
    fn composition_rejects_bad_partitions_digests_and_plan_fields() {
        let (directory, entries, _, _) = composition_fixture("negative-plan");

        let missing: Vec<_> = entries
            .iter()
            .filter(|entry| entry.path != "step-reset.o")
            .cloned()
            .collect();
        let error = compose(&write_plan(&directory, "missing.json", &missing)).unwrap_err();
        assert!(error.contains("cover all eight"), "{error}");

        let mut duplicate = entries.clone();
        duplicate.push(entries[0].clone());
        let error = compose(&write_plan(&directory, "duplicate.json", &duplicate)).unwrap_err();
        assert!(error.contains("duplicate composed role"), "{error}");

        let mut extra = entries.clone();
        extra[0].roles.push(Role::Start);
        assert!(compose(&write_plan(&directory, "extra.json", &extra)).is_err());

        let mut escaping = entries.clone();
        escaping[0].path = format!("../{}", escaping[0].path);
        let error = compose(&write_plan(&directory, "escaping.json", &escaping)).unwrap_err();
        assert!(error.contains("object path"), "{error}");

        let mut wrong_digest = entries.clone();
        let replacement = if wrong_digest[0].digest.starts_with('0') {
            "1"
        } else {
            "0"
        };
        wrong_digest[0].digest.replace_range(..1, replacement);
        let error = compose(&write_plan(&directory, "digest.json", &wrong_digest)).unwrap_err();
        assert!(error.contains("digest mismatch"), "{error}");

        let plan_path = write_plan(&directory, "unknown-field-base.json", &entries);
        let mut plan: serde_json::Value =
            serde_json::from_slice(&fs::read(&plan_path).unwrap()).unwrap();
        plan["unexpected"] = json!(true);
        fs::write(
            directory.join("unknown-field.json"),
            serde_json::to_vec_pretty(&plan).unwrap(),
        )
        .unwrap();
        assert!(compose(&directory.join("unknown-field.json")).is_err());

        // A relocation to a role omitted from the closed partition is never
        // resolvable; the partition check must reject it before output.
        let unresolved: Vec<_> = entries
            .iter()
            .filter(|entry| entry.path != "span-commit.o")
            .cloned()
            .collect();
        assert!(compose(&write_plan(&directory, "unresolved.json", &unresolved)).is_err());
    }

    #[test]
    fn p3_composition_rejects_missing_duplicate_and_inconsistent_plan_entries() {
        let (directory, entries, _, _) = p3_composition_fixture("p3-negative-plan");

        let missing: Vec<_> = entries
            .iter()
            .filter(|entry| entry.path != "p3-png2.o")
            .cloned()
            .collect();
        let error = compose(&write_p3_plan(&directory, "missing.json", &missing)).unwrap_err();
        assert!(error.contains("cover all twelve"), "{error}");

        let mut duplicate = entries.clone();
        duplicate.push(entries[0].clone());
        let error = compose(&write_p3_plan(&directory, "duplicate.json", &duplicate)).unwrap_err();
        assert!(error.contains("duplicate composed role"), "{error}");

        let mut wrong_roles = entries.clone();
        wrong_roles[0].roles = vec![Role::Add];
        let error =
            compose(&write_p3_plan(&directory, "wrong-roles.json", &wrong_roles)).unwrap_err();
        assert!(error.contains("defined roles differ"), "{error}");

        let mut wrong_digest = entries.clone();
        let replacement = if wrong_digest[0].digest.starts_with('0') {
            "1"
        } else {
            "0"
        };
        wrong_digest[0].digest.replace_range(..1, replacement);
        let error = compose(&write_p3_plan(
            &directory,
            "wrong-digest.json",
            &wrong_digest,
        ))
        .unwrap_err();
        assert!(error.contains("digest mismatch"), "{error}");
    }

    #[test]
    fn composition_profiles_are_strict_disjoint_combinations() {
        let (directory, entries, _, _) = p3_composition_fixture("strict-profiles");
        let valid = write_p3_plan(&directory, "valid.json", &entries);
        for (name, field, value) in [
            ("v1-schema", "schema", COMPOSITION_SCHEMA),
            ("p2-loader", "object_loader", OBJECT_LOADER),
            ("static-output", "output_format", "static"),
        ] {
            let bad = edit_plan(&valid, &directory, name, |plan| {
                plan[field] = json!(value);
            });
            let error = compose(&bad).unwrap_err();
            assert!(
                error.contains("unsupported object composition"),
                "{name}: {error}"
            );
        }
        let bad = edit_plan(&valid, &directory, "p2-stage.json", |plan| {
            plan["stage"] = json!(Stage::P2Stream);
        });
        assert!(compose(&bad).is_err());
        let bad = edit_plan(&valid, &directory, "wasm-target.json", |plan| {
            plan["target"] = json!(Target::Wasm);
        });
        assert!(compose(&bad).is_err());

        // Supplying every new-profile field except the v1 schema is still not
        // a valid cross-profile composition: the combinations are disjoint
        // rather than a set of independently negotiable extensions.
        let p2_valid = write_plan(&directory, "p2-valid.json", &entries);
        let bad = edit_plan(&p2_valid, &directory, "cross-profile.json", |plan| {
            plan["stage"] = json!(Stage::P3Sub);
            plan["object_loader"] = json!(P3_OBJECT_LOADER);
            plan["output_format"] = json!("executable");
        });
        let error = compose(&bad).unwrap_err();
        assert!(error.contains("unsupported object composition"), "{error}");
    }

    fn rewrite_object(directory: &Path, entry: &mut PlanEntry, bytes: Vec<u8>) {
        fs::write(directory.join(&entry.path), &bytes).unwrap();
        entry.digest = digest(&bytes);
    }

    #[test]
    fn composition_rejects_wrong_relocation_type_addend_and_offset() {
        let (directory, entries, _, _) = composition_fixture("negative-relocations");
        for (name, mutate) in [("type", 0usize), ("addend", 1usize), ("offset", 2usize)] {
            let mut changed = entries.clone();
            let target = changed
                .iter_mut()
                .find(|entry| entry.path == "step-reset.o")
                .unwrap();
            let mut bytes = fs::read(directory.join(&target.path)).unwrap();
            let (rela, _) = section_range(&bytes, RELA_SECTION);
            match mutate {
                0 => bytes[rela + 8] = 3,
                1 => put_u64(&mut bytes, rela + 16, (-3i64) as u64),
                2 => {
                    let offset = u64_at(&bytes, rela).unwrap();
                    put_u64(&mut bytes, rela, offset + 1);
                }
                _ => unreachable!(),
            }
            rewrite_object(&directory, target, bytes);
            assert!(
                compose(&write_plan(
                    &directory,
                    &format!("bad-{name}.json"),
                    &changed
                ))
                .is_err(),
                "wrong relocation {name} unexpectedly composed"
            );
        }
    }

    #[test]
    fn p3_composition_rejects_corrupted_png2_relocations() {
        let (directory, entries, _, _) = p3_composition_fixture("p3-negative-relocations");
        for (name, mutate) in [("type", 0usize), ("addend", 1usize), ("offset", 2usize)] {
            let mut changed = entries.clone();
            let target = changed
                .iter_mut()
                .find(|entry| entry.path == "p3-png2.o")
                .unwrap();
            let mut bytes = fs::read(directory.join(&target.path)).unwrap();
            let (rela, _) = section_range(&bytes, RELA_SECTION);
            match mutate {
                0 => bytes[rela + 8] = 3,
                1 => put_u64(&mut bytes, rela + 16, (-3i64) as u64),
                2 => {
                    let offset = u64_at(&bytes, rela).unwrap();
                    put_u64(&mut bytes, rela, offset + 1);
                }
                _ => unreachable!(),
            }
            rewrite_object(&directory, target, bytes);
            assert!(
                compose(&write_p3_plan(
                    &directory,
                    &format!("p3-bad-{name}.json"),
                    &changed
                ))
                .is_err(),
                "corrupted png2 relocation {name} unexpectedly composed"
            );
        }
    }

    #[test]
    fn composition_final_inspection_rejects_an_unapproved_relocation_target() {
        let (directory, entries, _, _) = composition_fixture("wrong-target");
        let mut changed = entries.clone();
        let target = changed
            .iter_mut()
            .find(|entry| entry.path == "step-reset.o")
            .unwrap();
        let original = fs::read(directory.join(&target.path)).unwrap();
        let mut object = parse(&original, ObjectProfile::P2StreamStatic).unwrap();
        object.relocations[0].target = Role::UpStep;
        rewrite_object(&directory, target, emit(&object));
        let error = compose(&write_plan(&directory, "wrong-target.json", &changed)).unwrap_err();
        assert!(error.contains("unapproved call target"), "{error}");
    }

    #[test]
    fn p3_composition_final_inspection_rejects_a_retargeted_png2_call() {
        let (directory, entries, _, _) = p3_composition_fixture("p3-wrong-target");
        let mut changed = entries.clone();
        let target = changed
            .iter_mut()
            .find(|entry| entry.path == "p3-png2.o")
            .unwrap();
        let original = fs::read(directory.join(&target.path)).unwrap();
        let mut object = parse(&original, ObjectProfile::P3SubExecutable).unwrap();
        assert_eq!(object.relocations[0].target, Role::SubSpan);
        object.relocations[0].target = Role::Copy;
        rewrite_object(&directory, target, emit(&object));
        let error =
            compose(&write_p3_plan(&directory, "p3-wrong-target.json", &changed)).unwrap_err();
        assert!(error.contains("unapproved call target"), "{error}");
    }
}
