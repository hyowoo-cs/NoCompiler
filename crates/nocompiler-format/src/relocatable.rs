//! Raw little-endian ELF relocatable functions. No relocations are applied here.
use std::ops::Range;

use crate::archive;

/// Supported object ABIs. RV64 functions may contain RVC.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Isa {
    /// 64-bit RISC-V, optionally with RVC.
    Rv64,
    /// 64-bit Arm.
    AArch64,
    /// 32-bit Thumb/Thumb-2.
    Thumb,
}

impl Isa {
    /// Minimum instruction alignment in bytes.
    pub fn alignment(self) -> usize {
        match self {
            Self::AArch64 => 4,
            Self::Rv64 | Self::Thumb => 2,
        }
    }

    /// Clang target triple for bare-metal assembly.
    pub fn triple(self) -> &'static str {
        match self {
            Self::Rv64 => "riscv64-unknown-elf",
            Self::AArch64 => "aarch64-none-elf",
            Self::Thumb => "thumbv7em-none-eabi",
        }
    }
}

#[derive(Clone, Debug)]
struct Section {
    kind: u32,
    flags: u64,
    file: Range<usize>,
    index: usize,
    link: usize,
    info: usize,
    stride: usize,
    align: u64,
}

/// An ELF relocation. The offset is relative to the affected input section.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Relocation {
    /// Offset within the input section.
    pub offset: u64,
    /// Architecture-specific ELF relocation number.
    pub kind: u32,
    /// Referenced symbol-table index.
    pub symbol: u64,
    /// The explicit addend of a RELA entry.
    pub addend: Option<i64>,
}

/// A defined executable function and the exact file bytes that form its body.
#[derive(Clone, Debug)]
pub struct Function<'a> {
    /// The defining symbol name.
    pub name: &'a str,
    /// Index of the executable input section.
    pub section: usize,
    /// Offset within the input section.
    pub offset: u64,
    /// Alignment requested by the ELF input section.
    pub section_align: u64,
    /// Function range within the object file.
    pub file: Range<usize>,
    /// Raw function bytes before linking.
    pub bytes: &'a [u8],
    /// All relocations of the containing section, including those outside the function.
    pub relocations: Vec<Relocation>,
}

/// An ELF relocatable object that borrows its input bytes.
pub struct Object<'a> {
    data: &'a [u8],
    /// Decoded ISA.
    pub isa: Isa,
    /// ELF flags, including the RISC-V compressed-instruction flag.
    pub flags: u32,
    wide: bool,
    headers: Range<usize>,
    sections: Vec<Section>,
}

fn read<const N: usize>(d: &[u8], at: usize) -> Result<[u8; N], String> {
    let end = at.checked_add(N).ok_or("ELF field offset overflow")?;
    d.get(at..end)
        .and_then(|b| b.try_into().ok())
        .ok_or_else(|| format!("truncated ELF at {at:#x}"))
}

fn u16_at(d: &[u8], at: usize) -> Result<u16, String> {
    read(d, at).map(u16::from_le_bytes)
}

fn u32_at(d: &[u8], at: usize) -> Result<u32, String> {
    read(d, at).map(u32::from_le_bytes)
}

fn u64_at(d: &[u8], at: usize) -> Result<u64, String> {
    read(d, at).map(u64::from_le_bytes)
}

fn size(value: u64) -> Result<usize, String> {
    usize::try_from(value).map_err(|_| "ELF value does not fit in a file offset".into())
}

fn cstr(data: &[u8], offset: usize) -> Result<&str, String> {
    let suffix = data.get(offset..).ok_or("invalid symbol name offset")?;
    let end = suffix
        .iter()
        .position(|b| *b == 0)
        .ok_or("unterminated symbol name")?;
    std::str::from_utf8(&suffix[..end]).map_err(|e| e.to_string())
}

fn intersects(a: &Range<usize>, b: &Range<usize>) -> bool {
    !a.is_empty() && !b.is_empty() && a.start < b.end && b.start < a.end
}

impl<'a> Object<'a> {
    /// Parse ET_REL directly, keeping section offsets and relocation records raw.
    pub fn parse(data: &'a [u8]) -> Result<Self, String> {
        if data.get(..4) != Some(b"\x7fELF")
            || data.get(5..7) != Some(&[1, 1])
            || u16_at(data, 16)? != 1
        {
            return Err("expected a little-endian ET_REL object".into());
        }
        let (isa, wide) = match (data[4], u16_at(data, 18)?) {
            (1, 40) => (Isa::Thumb, false),
            (2, 183) => (Isa::AArch64, true),
            (2, 243) => (Isa::Rv64, true),
            _ => return Err("unsupported class or machine for an object".into()),
        };
        let (start, stride, count, flags) = if wide {
            (
                size(u64_at(data, 40)?)?,
                usize::from(u16_at(data, 58)?),
                usize::from(u16_at(data, 60)?),
                u32_at(data, 48)?,
            )
        } else {
            (
                u32_at(data, 32)? as usize,
                usize::from(u16_at(data, 46)?),
                usize::from(u16_at(data, 48)?),
                u32_at(data, 36)?,
            )
        };
        if stride != if wide { 64 } else { 40 } || count == 0 {
            return Err("unsupported section header table".into());
        }
        let end = start
            .checked_add(stride * count)
            .filter(|end| *end <= data.len())
            .ok_or("section header table is outside the file")?;
        let mut sections = Vec::with_capacity(count);
        for (index, at) in (start..end).step_by(stride).enumerate() {
            let kind = u32_at(data, at + 4)?;
            let (flags, offset, length, link, info, align, entry) = if wide {
                (
                    u64_at(data, at + 8)?,
                    u64_at(data, at + 24)?,
                    u64_at(data, at + 32)?,
                    u32_at(data, at + 40)?,
                    u32_at(data, at + 44)?,
                    u64_at(data, at + 48)?,
                    u64_at(data, at + 56)?,
                )
            } else {
                (
                    u64::from(u32_at(data, at + 8)?),
                    u64::from(u32_at(data, at + 16)?),
                    u64::from(u32_at(data, at + 20)?),
                    u32_at(data, at + 24)?,
                    u32_at(data, at + 28)?,
                    u64::from(u32_at(data, at + 32)?),
                    u64::from(u32_at(data, at + 36)?),
                )
            };
            let offset = size(offset)?;
            let end = offset
                .checked_add(size(length)?)
                .ok_or("section size overflow")?;
            if kind != 8 && end > data.len() {
                return Err("file-backed section extends beyond the object".into());
            }
            sections.push(Section {
                kind,
                flags,
                file: offset..end,
                index,
                link: link as usize,
                info: info as usize,
                stride: size(entry)?,
                align,
            });
        }
        Ok(Self {
            data,
            isa,
            flags,
            wide,
            headers: start..end,
            sections,
        })
    }

    fn read_relocations(&self, index: usize) -> Result<Vec<Relocation>, String> {
        let mut relocations = Vec::new();
        for section in self
            .sections
            .iter()
            .filter(|s| matches!(s.kind, 4 | 9) && s.info == index)
        {
            let explicit = section.kind == 4;
            let stride = match (self.wide, explicit) {
                (false, false) => 8,
                (false, true) => 12,
                (true, false) => 16,
                (true, true) => 24,
            };
            if section.stride != stride || section.file.len() % stride != 0 {
                return Err("invalid entry size for a relocation table".into());
            }
            for at in section.file.clone().step_by(stride) {
                let (offset, kind, symbol, addend) = if self.wide {
                    let info = u64_at(self.data, at + 8)?;
                    let addend = if explicit {
                        Some(u64_at(self.data, at + 16)? as i64)
                    } else {
                        None
                    };
                    (u64_at(self.data, at)?, info as u32, info >> 32, addend)
                } else {
                    let info = u32_at(self.data, at + 4)?;
                    let addend = if explicit {
                        Some(i64::from(u32_at(self.data, at + 8)? as i32))
                    } else {
                        None
                    };
                    (
                        u64::from(u32_at(self.data, at)?),
                        info & 255,
                        u64::from(info >> 8),
                        addend,
                    )
                };
                relocations.push(Relocation {
                    offset,
                    kind,
                    symbol,
                    addend,
                });
            }
        }
        Ok(relocations)
    }

    /// Resolve an exact STT_FUNC name (including a named local function).
    pub fn function(&self, name: &str) -> Result<Option<Function<'a>>, String> {
        let mut found = None;
        let stride = if self.wide { 24 } else { 16 };
        for table in self.sections.iter().filter(|s| s.kind == 2) {
            let strings = self
                .sections
                .get(table.link)
                .filter(|s| s.kind == 3)
                .ok_or("invalid symbol string table")?;
            let strings = &self.data[strings.file.clone()];
            if table.stride != stride || table.file.len() % stride != 0 {
                return Err("invalid symbol entry size".into());
            }
            for at in table.file.clone().step_by(stride) {
                let (info, section, offset, length) = if self.wide {
                    (
                        self.data[at + 4],
                        u16_at(self.data, at + 6)?,
                        u64_at(self.data, at + 8)?,
                        u64_at(self.data, at + 16)?,
                    )
                } else {
                    (
                        self.data[at + 12],
                        u16_at(self.data, at + 14)?,
                        u64::from(u32_at(self.data, at + 4)?),
                        u64::from(u32_at(self.data, at + 8)?),
                    )
                };
                if info & 15 != 2
                    || section == 0
                    || cstr(strings, u32_at(self.data, at)? as usize)? != name
                {
                    continue;
                }
                let symbol_name = cstr(strings, u32_at(self.data, at)? as usize)?;
                let section = self
                    .sections
                    .get(usize::from(section))
                    .ok_or("invalid function section")?;
                if section.kind != 1 || section.flags & 4 == 0 || length == 0 {
                    return Err(format!(
                        "{name}: expected a nonempty executable PROGBITS function"
                    ));
                }
                let offset = if self.isa == Isa::Thumb {
                    if offset & 1 == 0 {
                        return Err(format!("{name}: expected a Thumb-mode function"));
                    }
                    offset & !1
                } else {
                    offset
                };
                let start = section
                    .file
                    .start
                    .checked_add(size(offset)?)
                    .ok_or("function offset overflow")?;
                let end = start
                    .checked_add(size(length)?)
                    .ok_or("function length overflow")?;
                let file = start..end;
                if end > section.file.end
                    || start < if self.wide { 64 } else { 52 }
                    || intersects(&file, &self.headers)
                    || self.sections.iter().any(|s| {
                        s.index != section.index && s.kind != 8 && intersects(&s.file, &file)
                    })
                {
                    return Err(format!(
                        "{name}: function overlaps metadata or exceeds its section"
                    ));
                }
                if size(offset)? % self.isa.alignment() != 0
                    || file.len() % self.isa.alignment() != 0
                {
                    return Err(format!("{name}: misaligned function offset or size"));
                }
                if found.is_some() {
                    return Err(format!("{name}: ambiguous defined symbol"));
                }
                found = Some(Function {
                    name: symbol_name,
                    section: section.index,
                    offset,
                    section_align: section.align,
                    bytes: &self.data[file.clone()],
                    file,
                    relocations: self.read_relocations(section.index)?,
                });
            }
        }
        Ok(found)
    }

    /// Reject writes to relocation fields and sections eligible for linker relaxation.
    pub fn check_patch(
        &self,
        f: &Function<'_>,
        offset: usize,
        length: usize,
    ) -> Result<(), String> {
        let end = offset
            .checked_add(length)
            .filter(|end| *end <= f.file.len())
            .ok_or("patch exceeds the function")?;
        if length == 0 || offset % self.isa.alignment() != 0 || end % self.isa.alignment() != 0 {
            return Err("patch must be nonempty and instruction-aligned".into());
        }
        if self.isa == Isa::Rv64 && f.relocations.iter().any(|r| matches!(r.kind, 43 | 51)) {
            return Err("RISC-V ALIGN/RELAX in the patched section".into());
        }
        let function = size(f.offset)?;
        let region = function + offset..function + end;
        for relocation in &f.relocations {
            let width = match (self.isa, relocation.kind) {
                (_, 0) => continue,
                (Isa::Rv64, 18 | 19) => 8,
                (Isa::Rv64, 44 | 45) => 2,
                (Isa::Rv64, 2) | (Isa::AArch64, 257) => 8,
                (Isa::AArch64, 259 | 262) => 2,
                (Isa::Rv64, 1 | 16 | 17 | 23..=28 | 57)
                | (Isa::AArch64, 258 | 261 | 273..=280 | 282..=286 | 299)
                | (Isa::Thumb, 2 | 3 | 10 | 28..=30 | 42..=51) => 4,
                (_, kind) => {
                    return Err(format!(
                        "unsupported relocation {kind} in the patched section"
                    ));
                }
            };
            let start = size(relocation.offset)?;
            let finish = start
                .checked_add(width)
                .ok_or("relocation field overflow")?;
            if finish > self.sections[f.section].file.len() {
                return Err("relocation field exceeds its section".into());
            }
            if intersects(&region, &(start..finish)) {
                return Err(format!(
                    "patch overlaps relocation {} at section offset {start:#x}",
                    relocation.kind
                ));
            }
        }
        Ok(())
    }
}

/// A function in an object or in one ordinary archive member.
pub struct Located<'a> {
    /// The object containing the selected function.
    pub object: Object<'a>,
    /// The selected function.
    pub function: Function<'a>,
    /// Member name when the object came from an archive.
    pub member: Option<String>,
    /// Start of the object within the file or archive.
    pub member_offset: usize,
}

/// Locate a named function in a single object or a unique archive member.
pub fn locate<'a>(
    bytes: &'a [u8],
    member: Option<&str>,
    name: &str,
) -> Result<Located<'a>, String> {
    if !archive::is_archive(bytes) {
        if member.is_some() {
            return Err("a member selector requires an archive".into());
        }
        let object = Object::parse(bytes)?;
        let function = object
            .function(name)?
            .ok_or_else(|| format!("undefined function {name}"))?;
        return Ok(Located {
            object,
            function,
            member: None,
            member_offset: 0,
        });
    }

    let archive = archive::open(bytes).map_err(|e| e.to_string())?;
    if archive.thin || !archive.warnings.is_empty() {
        return Err("expected an intact ordinary archive".into());
    }
    let mut found = None;
    for (_, part) in archive
        .objects()
        .filter(|(_, p)| member.is_none_or(|m| m == p.name))
    {
        let object = Object::parse(part.data()).map_err(|e| format!("{}: {e}", part.name))?;
        if let Some(function) = object.function(name)? {
            if found.is_some() {
                return Err(format!(
                    "ambiguous archive function {name}; select a member"
                ));
            }
            found = Some(Located {
                object,
                function,
                member: Some(part.name.clone()),
                member_offset: size(part.offset)?,
            });
        }
    }
    found.ok_or_else(|| format!("undefined archive function {name}"))
}
