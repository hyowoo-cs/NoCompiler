//! A minimal ELF64 little-endian reader: section headers, section names, the symbol table
//! and the program headers. That is all the verification side needs (`nocompiler-rv`,
//! `-typed`, `-rel`, `-cli`); it has no dependencies and builds none of the [`crate::elf`]
//! loader's analysis model. Reading only that keeps it short enough to review against the
//! gABI.
//!
//! Every offset and size is bounds-checked; a malformed file is an error, not
//! a panic.

use std::fmt;

/// A malformed or unsupported file, with the reason.
#[derive(Debug)]
pub struct Error(pub String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

fn err<T>(m: impl Into<String>) -> Result<T, Error> {
    Err(Error(m.into()))
}

/// `e_machine` of RISC-V.
pub const EM_RISCV: u16 = 243;
/// `sh_type`: bytes in the file.
pub const SHT_PROGBITS: u32 = 1;
/// `sh_type`: the symbol table.
pub const SHT_SYMTAB: u32 = 2;
/// `sh_type`: zero-filled, no bytes in the file (`.bss`).
pub const SHT_NOBITS: u32 = 8;
/// `sh_flags`: writable.
pub const SHF_WRITE: u64 = 1;
/// `sh_flags`: occupies memory at run time.
pub const SHF_ALLOC: u64 = 2;
/// `sh_flags`: executable.
pub const SHF_EXECINSTR: u64 = 4;
/// `st_info` type: a function.
pub const STT_FUNC: u8 = 2;

/// A section header (`Elf64_Shdr`) with its name resolved.
#[derive(Debug, Clone)]
pub struct Section {
    /// The name from `.shstrtab`.
    pub name: String,
    /// sh_type.
    pub kind: u32,
    /// sh_flags.
    pub flags: u64,
    /// sh_addr.
    pub addr: u64,
    /// sh_offset.
    pub offset: u64,
    /// sh_size.
    pub size: u64,
    /// sh_link.
    pub link: u32,
    /// sh_entsize.
    pub entsize: u64,
    /// sh_addralign.
    pub align: u64,
}

/// A symbol table entry (`Elf64_Sym`) with its name resolved.
#[derive(Debug, Clone)]
pub struct Symbol {
    /// The name from the linked string table.
    pub name: String,
    /// st_value.
    pub value: u64,
    /// st_size.
    pub size: u64,
    /// The type bits of st_info (`STT_*`).
    pub kind: u8,
    /// st_shndx.
    pub shndx: u16,
}

/// A parsed ELF64 little-endian file, borrowing its bytes.
#[derive(Debug)]
pub struct Elf<'a> {
    /// The whole file.
    pub data: &'a [u8],
    /// e_machine.
    pub machine: u16,
    /// e_entry.
    pub entry: u64,
    /// ELF header `e_flags`; for RISC-V, bit 0 is RVC (compressed code).
    pub flags: u32,
    /// The section headers, in file order.
    pub sections: Vec<Section>,
    /// `.symtab`, in file order (empty if there is none).
    pub symbols: Vec<Symbol>,
}

fn u16_at(d: &[u8], o: usize) -> Result<u16, Error> {
    d.get(o..o + 2)
        .map(|b| u16::from_le_bytes([b[0], b[1]]))
        .ok_or_else(|| Error(format!("truncated at {o:#x}")))
}

fn u32_at(d: &[u8], o: usize) -> Result<u32, Error> {
    d.get(o..o + 4)
        .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
        .ok_or_else(|| Error(format!("truncated at {o:#x}")))
}

fn u64_at(d: &[u8], o: usize) -> Result<u64, Error> {
    d.get(o..o + 8)
        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
        .ok_or_else(|| Error(format!("truncated at {o:#x}")))
}

fn cstr(d: &[u8], o: usize) -> Result<String, Error> {
    let tail = d
        .get(o..)
        .ok_or_else(|| Error(format!("string at {o:#x} out of range")))?;
    let end = tail
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| Error(format!("unterminated string at {o:#x}")))?;
    String::from_utf8(tail[..end].to_vec()).map_err(|_| Error(format!("non-UTF-8 name at {o:#x}")))
}

/// `PT_LOAD`.
/// `p_type`: a loadable segment.
pub const PT_LOAD: u32 = 1;

/// A program header (`Elf64_Phdr`), the fields the tools read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProgramHeader {
    /// p_type.
    pub kind: u32,
    /// p_flags.
    pub flags: u32,
    /// p_offset.
    pub offset: u64,
    /// p_vaddr.
    pub vaddr: u64,
    /// p_filesz.
    pub filesz: u64,
    /// p_memsz.
    pub memsz: u64,
}

/// The program header table of an ELF64 little-endian file (`e_phoff`, `e_phentsize`,
/// `e_phnum`), every entry in order. Entries smaller than `Elf64_Phdr` or a table past the end
/// of the file are errors.
pub fn program_headers(data: &[u8]) -> Result<Vec<ProgramHeader>, Error> {
    let phoff = usize::try_from(u64_at(data, 32)?)
        .map_err(|_| Error("program header offset overflows".into()))?;
    let entsize = usize::from(u16_at(data, 54)?);
    let count = usize::from(u16_at(data, 56)?);
    if count > 0 && entsize < 56 {
        return err("program header entries too small");
    }
    let table_end = entsize
        .checked_mul(count)
        .and_then(|n| phoff.checked_add(n))
        .ok_or_else(|| Error("program header table overflows".into()))?;
    let table = data
        .get(phoff..table_end)
        .ok_or_else(|| Error(format!("program header table at {phoff:#x} out of range")))?;
    if count == 0 {
        return Ok(Vec::new());
    }
    table
        .chunks_exact(entsize)
        .map(|h| {
            Ok(ProgramHeader {
                kind: u32_at(h, 0)?,
                flags: u32_at(h, 4)?,
                offset: u64_at(h, 8)?,
                vaddr: u64_at(h, 16)?,
                filesz: u64_at(h, 32)?,
                memsz: u64_at(h, 40)?,
            })
        })
        .collect()
}

impl<'a> Elf<'a> {
    /// Bytes backed by exactly one readable, non-writable PT_LOAD mapping.
    /// This records link-time contents, including in a shared object. Runtime
    /// byte equality after relocation is a separate proof premise.
    pub fn readonly_load_bytes(&self, address: u64, length: usize) -> Option<&'a [u8]> {
        self.load_bytes(address, length, 4, 2)
    }

    /// File bytes for a range backed by an executable PT_LOAD.
    pub fn executable_load_bytes(&self, address: u64, length: usize) -> Option<&'a [u8]> {
        self.load_bytes(address, length, 1, 0)
    }

    fn load_bytes(
        &self,
        address: u64,
        length: usize,
        required: u32,
        forbidden: u32,
    ) -> Option<&'a [u8]> {
        let end = address.checked_add(u64::try_from(length).ok()?)?;
        if end == address {
            return None;
        }
        let headers = program_headers(self.data).ok()?;
        if u16_at(self.data, 56).ok()? == 0xffff {
            return None;
        }
        let mut found = None;
        for header in &headers {
            if header.kind != PT_LOAD {
                continue;
            }
            let base = header.vaddr;
            let memory_size = header.memsz;
            let memory_end = base.checked_add(memory_size)?;
            if end <= base || memory_end <= address || memory_size == 0 {
                continue;
            }
            // Reject partial and competing mappings, even if one is read-only.
            let flags = header.flags;
            let file_size = header.filesz;
            if found.is_some()
                || flags & required != required
                || flags & forbidden != 0
                || file_size > memory_size
                || address < base
                || end > base.checked_add(file_size)?
            {
                return None;
            }
            let file_offset = header.offset;
            let file_end = usize::try_from(file_offset.checked_add(file_size)?).ok()?;
            if file_end > self.data.len() {
                return None;
            }
            let offset = usize::try_from(file_offset.checked_add(address - base)?).ok()?;
            found = Some(self.data.get(offset..offset.checked_add(length)?)?);
        }
        found
    }

    /// Parse the header, section headers, section names and symbol table.
    pub fn parse(data: &'a [u8]) -> Result<Self, Error> {
        if data.len() < 64 || &data[..4] != b"\x7fELF" {
            return err("not an ELF file");
        }
        if data[4] != 2 {
            return err("not ELF64");
        }
        if data[5] != 1 {
            return err("not little-endian");
        }
        let machine = u16_at(data, 18)?;
        let entry = u64_at(data, 24)?;
        let shoff = u64_at(data, 40)? as usize;
        let flags = u32_at(data, 48)?;
        let shentsize = u16_at(data, 58)? as usize;
        let shnum = u16_at(data, 60)? as usize;
        let shstrndx = u16_at(data, 62)? as usize;
        if shnum > 0 && shentsize < 64 {
            return err("section header entries too small");
        }
        let mut raw = Vec::with_capacity(shnum);
        for i in 0..shnum {
            let o = shoff
                .checked_add(
                    i.checked_mul(shentsize)
                        .ok_or_else(|| Error("overflow".into()))?,
                )
                .ok_or_else(|| Error("section header offset overflows".into()))?;
            raw.push((
                u32_at(data, o)?,
                u32_at(data, o + 4)?,
                u64_at(data, o + 8)?,
                u64_at(data, o + 16)?,
                u64_at(data, o + 24)?,
                u64_at(data, o + 32)?,
                u32_at(data, o + 40)?,
                u64_at(data, o + 56)?,
                u64_at(data, o + 48)?,
            ));
        }
        let strtab = raw.get(shstrndx).map(|r| r.4 as usize);
        let mut sections = Vec::with_capacity(shnum);
        for &(name, kind, flags, addr, offset, size, link, entsize, align) in &raw {
            let name = match strtab {
                Some(base) => cstr(data, base + name as usize)?,
                None => String::new(),
            };
            if kind != SHT_NOBITS && (offset as u128 + size as u128) > data.len() as u128 {
                return err(format!("section {name} extends past the end of the file"));
            }
            sections.push(Section {
                name,
                kind,
                flags,
                addr,
                offset,
                size,
                link,
                entsize,
                align,
            });
        }
        let mut symbols = Vec::new();
        if let Some(st) = sections.iter().find(|s| s.kind == SHT_SYMTAB) {
            let names = sections
                .get(st.link as usize)
                .ok_or_else(|| Error("symbol table has no string table".into()))?
                .offset as usize;
            let ent = if st.entsize == 0 {
                24
            } else {
                st.entsize as usize
            };
            if ent < 24 {
                return err("symbol entries too small");
            }
            for i in 0..(st.size as usize / ent) {
                let o = st.offset as usize + i * ent;
                let name = cstr(data, names + u32_at(data, o)? as usize)?;
                symbols.push(Symbol {
                    name,
                    kind: data[o + 4] & 0xf,
                    shndx: u16_at(data, o + 6)?,
                    value: u64_at(data, o + 8)?,
                    size: u64_at(data, o + 16)?,
                });
            }
        }
        Ok(Elf {
            data,
            machine,
            entry,
            flags,
            sections,
            symbols,
        })
    }

    /// The first section called `name`.
    pub fn section(&self, name: &str) -> Option<&Section> {
        self.sections.iter().find(|s| s.name == name)
    }

    /// The bytes of a section in the file (none for `SHT_NOBITS`).
    pub fn bytes(&self, s: &Section) -> &'a [u8] {
        if s.kind == SHT_NOBITS {
            return &[];
        }
        &self.data[s.offset as usize..(s.offset + s.size) as usize]
    }

    /// Function symbols, by address, one per address, each with its size. A
    /// function symbol of size 0 in an executable section (assembly without a
    /// `.size` directive: musl's `__set_thread_area`, `__syscall_cp_asm`) runs
    /// to the next function symbol or the end of its section, whichever is
    /// first; one with nothing after it is left out.
    pub fn functions(&self) -> Vec<Symbol> {
        let mut f: Vec<&Symbol> = self.symbols.iter().filter(|s| s.kind == STT_FUNC).collect();
        f.sort_by_key(|s| (s.value, s.name.clone()));
        // At one address, a sized symbol is preferred to an unsized one.
        f.sort_by_key(|s| (s.value, s.size == 0));
        f.dedup_by_key(|s| s.value);
        let starts: Vec<u64> = f.iter().map(|s| s.value).collect();
        f.iter()
            .enumerate()
            .filter_map(|(k, s)| {
                if s.size > 0 {
                    return Some((*s).clone());
                }
                let sec = self.sections.iter().find(|x| {
                    x.flags & SHF_EXECINSTR != 0
                        && x.kind != SHT_NOBITS
                        && s.value >= x.addr
                        && s.value < x.addr + x.size
                })?;
                let end = starts
                    .get(k + 1)
                    .copied()
                    .unwrap_or(u64::MAX)
                    .min(sec.addr + sec.size);
                (end > s.value).then(|| Symbol {
                    size: end - s.value,
                    ..(*s).clone()
                })
            })
            .collect()
    }
}

#[cfg(test)]
mod readonly_load_tests {
    use super::*;

    fn header(data: &mut [u8], index: usize, flags: u32, base: u64) {
        let start = 64 + 56 * index;
        data[start..start + 4].copy_from_slice(&1u32.to_le_bytes());
        data[start + 4..start + 8].copy_from_slice(&flags.to_le_bytes());
        data[start + 8..start + 16].copy_from_slice(&192u64.to_le_bytes());
        data[start + 16..start + 24].copy_from_slice(&base.to_le_bytes());
        data[start + 32..start + 40].copy_from_slice(&8u64.to_le_bytes());
        data[start + 40..start + 48].copy_from_slice(&16u64.to_le_bytes());
    }

    fn extract(data: &[u8], address: u64, length: usize) -> Option<&[u8]> {
        Elf {
            data,
            machine: EM_RISCV,
            entry: 0,
            flags: 0,
            sections: Vec::new(),
            symbols: Vec::new(),
        }
        .readonly_load_bytes(address, length)
    }

    #[test]
    fn only_unambiguous_file_backed_readonly_data() {
        let mut data = vec![0; 200];
        data[32..40].copy_from_slice(&64u64.to_le_bytes());
        data[54..56].copy_from_slice(&56u16.to_le_bytes());
        data[56..58].copy_from_slice(&1u16.to_le_bytes());
        data[192..].copy_from_slice(b"12345678");
        header(&mut data, 0, 4, 0x1000);
        assert_eq!(extract(&data, 0x1002, 3), Some(b"345".as_slice()));
        assert_eq!(extract(&data, 0x1006, 3), None); // spans into zero fill
        header(&mut data, 0, 6, 0x1000);
        assert_eq!(extract(&data, 0x1002, 3), None);
        header(&mut data, 0, 4, 0x1000);
        header(&mut data, 1, 6, 0x1004);
        data[56..58].copy_from_slice(&2u16.to_le_bytes());
        assert_eq!(extract(&data, 0x1002, 3), None); // overlaps writable mapping
    }
}
