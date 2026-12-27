//! Placement of an AArch64 candidate in a shared library (`ET_DYN`), for
//! `nocompiler equiv prove ORIG.so:FUNCTION CAND.s[:FN] --patched OUT.so`.
//!
//! The candidate is assembled and linked at its final address (internal labels and PC-relative
//! references resolved there; an undefined symbol the original defines is bound to its address).
//! It goes, in this order:
//!
//! * in place, when it fits the original function's bytes;
//! * in unused text: a run of zero or `nop` words of an executable `PT_LOAD` (or `--place HEX`)
//!   within `b` range of the entry, with a `b` at the entry;
//! * in a new segment: the file's `PT_NOTE` program header becomes a `PT_LOAD` (R E) at the next
//!   free aligned address past every segment (the same load bias as the others), its bytes
//!   appended to the file, with a `b` at the entry.
//!
//! The patched file differs from the original only in the set `Z` the placement reports (the
//! entry jump, the placed code, the converted program header's bytes where a segment maps them)
//! and, for a new segment, in that program header; `image::verify` proves it (`sameOutsideZ`)
//! together with the function theorem over the two ranges (`PlacedEquiv`).

use std::path::{Path, PathBuf};
use std::process::Command;

use nocompiler_format::elf64::{self, Elf};
use serde_json::{Value, json};

/// Where the candidate went, and what the patched file changes.
#[derive(Clone, Debug)]
pub struct Placed {
    /// `in-place`, `unused-text` or `new-segment`.
    pub kind: &'static str,
    /// The original function's entry.
    pub entry: u64,
    /// The placed code `[start, end)`.
    pub start: u64,
    pub end: u64,
    /// The `b` word at the entry (out of place).
    pub jump: Option<u32>,
    /// The ranges `[lo, hi)` the patched file may differ in.
    pub zone: Vec<(u64, u64)>,
    /// The index of the program header turned from `PT_NOTE` into `PT_LOAD`.
    pub note: Option<usize>,
    /// The patched file.
    pub patched: String,
    /// The linked candidate, `FILE.elf:FN` at `start` (the level-1 right side, with its labels).
    pub cand_spec: String,
    /// What the report says about the placement.
    pub report: Value,
}

fn hex(v: u64) -> String {
    format!("{v:#x}")
}

fn rd(b: &[u8], at: usize, n: usize) -> Result<u64, String> {
    let s = b.get(at..at + n).ok_or("truncated ELF")?;
    Ok(s.iter().rev().fold(0u64, |a, &x| (a << 8) | x as u64))
}

/// A program header with `p_align`.
struct Ph {
    kind: u32,
    flags: u32,
    offset: u64,
    vaddr: u64,
    filesz: u64,
    memsz: u64,
    align: u64,
}

fn phdrs(b: &[u8]) -> Result<Vec<Ph>, String> {
    let phoff = rd(b, 32, 8)? as usize;
    let n = rd(b, 56, 2)? as usize;
    (0..n)
        .map(|i| {
            let p = phoff + 56 * i;
            Ok(Ph {
                kind: rd(b, p, 4)? as u32,
                flags: rd(b, p + 4, 4)? as u32,
                offset: rd(b, p + 8, 8)?,
                vaddr: rd(b, p + 16, 8)?,
                filesz: rd(b, p + 32, 8)?,
                memsz: rd(b, p + 40, 8)?,
                align: rd(b, p + 48, 8)?,
            })
        })
        .collect()
}

/// The `b` from `from` to `to`, if in range.
fn branch(from: u64, to: u64) -> Result<u32, String> {
    let d = to as i128 - from as i128;
    if d % 4 != 0 || !(-(1i128 << 27)..(1i128 << 27)).contains(&d) {
        return Err(format!(
            "{} is not within ±128 MiB of the entry {} (a veneer is not supported)",
            hex(to),
            hex(from)
        ));
    }
    Ok(0x1400_0000 | (((d >> 2) as i64 as u32) & 0x03ff_ffff))
}

/// The direct targets of an AArch64 word at `pc` that read or run code: `b`, `bl`, `b.cond`,
/// `cbz`/`cbnz`, `tbz`/`tbnz`, `adr`, `ldr` (literal).
fn word_target(w: u32, pc: u64) -> Option<u64> {
    let sx = |v: u64, bits: u32| ((v << (64 - bits)) as i64 >> (64 - bits)) as u64;
    let off = if w & 0x7c00_0000 == 0x1400_0000 {
        sx((w & 0x03ff_ffff) as u64, 26) << 2
    } else if w & 0xff00_0010 == 0x5400_0000
        || w & 0x7e00_0000 == 0x3400_0000
        || w & 0x3b00_0000 == 0x1800_0000
    {
        sx(((w >> 5) & 0x7_ffff) as u64, 19) << 2
    } else if w & 0x7e00_0000 == 0x3600_0000 {
        sx(((w >> 5) & 0x3fff) as u64, 14) << 2
    } else if w & 0x9f00_0000 == 0x1000_0000 {
        sx(((((w >> 5) & 0x7_ffff) << 2) | ((w >> 29) & 3)) as u64, 21)
    } else {
        return None;
    };
    Some(pc.wrapping_add(off))
}

/// Direct references (branches, `adr`, literal loads) from executable code, and relative
/// relocations (`R_AARCH64_RELATIVE` addends), into `[lo, hi)`: the places that would run or read
/// the bytes the placement overwrites.
fn references(b: &[u8], ph: &[Ph], lo: u64, hi: u64, skip: (u64, u64)) -> Vec<String> {
    let mut out = Vec::new();
    for p in ph.iter().filter(|p| p.kind == 1 && p.flags & 1 != 0) {
        for k in 0..p.filesz / 4 {
            let pc = p.vaddr + 4 * k;
            if (skip.0..skip.1).contains(&pc) || (lo..hi).contains(&pc) {
                continue;
            }
            let Ok(w) = rd(b, (p.offset + 4 * k) as usize, 4) else {
                break;
            };
            if let Some(t) = word_target(w as u32, pc)
                && (lo..hi).contains(&t)
            {
                out.push(format!("{} at {}", hex(t), hex(pc)));
            }
        }
    }
    if let Ok(e) = Elf::parse(b) {
        for s in e.sections.iter().filter(|s| s.kind == 4 && s.entsize == 24) {
            for r in 0..s.size / 24 {
                let at = (s.offset + 24 * r) as usize;
                let (Ok(info), Ok(add)) = (rd(b, at + 8, 8), rd(b, at + 16, 8)) else {
                    break;
                };
                if info & 0xffff_ffff == 1027 && (lo..hi).contains(&add) {
                    out.push(format!("R_AARCH64_RELATIVE addend {}", hex(add)));
                }
            }
        }
    }
    out
}

/// Runs of zero or `nop` words in executable segments, at least `need` bytes, within `b` range
/// of `entry`, outside the function.
fn caves(b: &[u8], ph: &[Ph], need: u64, entry: u64, size: u64) -> Vec<(u64, u64)> {
    let mut out = Vec::new();
    for p in ph.iter().filter(|p| p.kind == 1 && p.flags & 1 != 0) {
        let mut cur: Option<u64> = None;
        let words = p.filesz / 4;
        for k in 0..=words {
            let pc = p.vaddr + 4 * k;
            let pad = k < words
                && !(entry..entry + size).contains(&pc)
                && matches!(rd(b, (p.offset + 4 * k) as usize, 4), Ok(0 | 0xd503_201f));
            match (cur, pad) {
                (None, true) => cur = Some(pc),
                (Some(s), false) => {
                    // keep the first word: it may end the code before it (a literal or `udf`)
                    let s = s + 4;
                    let s = s.div_ceil(16) * 16;
                    if pc >= s + need && branch(entry, s).is_ok() {
                        out.push((s, pc));
                    }
                    cur = None;
                }
                _ => {}
            }
        }
    }
    out.sort_by_key(|&(s, e)| (e - s, s));
    out
}

/// Link the candidate at `at`: its `.text` bytes and the function's address and size.
fn link_at(
    src: &str,
    func: &str,
    at: u64,
    orig: &Elf,
    dir: &Path,
) -> Result<(Vec<u8>, PathBuf), String> {
    let text = std::fs::read_to_string(src).map_err(|e| format!("{src}: {e}"))?;
    // each assembler-local label (.Lxxx) gets a local symbol, as for an assembly side
    let mut local = String::new();
    for l in text.lines() {
        local.push_str(l);
        local.push('\n');
        if let Some(lab) = l
            .trim_start()
            .strip_prefix(".L")
            .and_then(|r| r.strip_suffix(':'))
            && lab
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || "_.$".contains(c))
        {
            local.push_str(&format!("__rl_L{lab}:\n"));
        }
    }
    let tag = format!("placed-{at:x}");
    let s = dir.join(format!("{tag}.s"));
    std::fs::write(&s, &local).map_err(|e| e.to_string())?;
    let obj = dir.join(format!("{tag}.o"));
    let out = Command::new(nocompiler_typed::toolchain::clang())
        .args(nocompiler_typed::toolchain::cflags_for(&text))
        .arg(&s)
        .arg("-o")
        .arg(&obj)
        .output()
        .map_err(|e| format!("clang: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "{src}: assembly failed\n{}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let ob = std::fs::read(&obj).map_err(|e| e.to_string())?;
    let o = Elf::parse(&ob).map_err(|e| e.0)?;
    let mut defsym = Vec::new();
    for u in o
        .symbols
        .iter()
        .filter(|s| s.shndx == 0 && !s.name.is_empty())
    {
        // `orig_0x<HEX>`: an address in the original's code (a region's exit back into the
        // function it was cut from); an absolute `b 0x…` would assemble to a fixed offset
        if let Some(h) = u.name.strip_prefix("orig_0x") {
            let a = u64::from_str_radix(h, 16)
                .map_err(|_| format!("{src}: {}: not a hexadecimal address", u.name))?;
            if !orig
                .sections
                .iter()
                .any(|s| s.flags & 4 != 0 && s.addr <= a && a < s.addr + s.size)
            {
                return Err(format!(
                    "{src}: {}: {} is not in the original's code",
                    u.name,
                    hex(a)
                ));
            }
            defsym.push(format!("--defsym={}={}", u.name, hex(a)));
            continue;
        }
        let Some(d) = orig
            .symbols
            .iter()
            .find(|d| d.name == u.name && d.shndx != 0 && d.value != 0)
        else {
            return Err(format!(
                "{src}: {} is not defined in the candidate or the original",
                u.name
            ));
        };
        defsym.push(format!("--defsym={}={}", u.name, hex(d.value)));
    }
    for sec in &o.sections {
        if sec.flags & 2 != 0 && sec.size > 0 && sec.name != ".text" {
            return Err(format!(
                "{src}: section {} ({} bytes): only code is placed (put constants in .text)",
                sec.name, sec.size
            ));
        }
    }
    let elf = dir.join(format!("{tag}.elf"));
    let out = Command::new(nocompiler_typed::toolchain::ld_lld())
        .args(nocompiler_typed::toolchain::ldflags_for(&text))
        // ET_DYN text can lie below LLD's default executable base (2 MiB).
        // The temporary link must use the shared object's addresses verbatim.
        .arg("--image-base=0")
        .arg(format!("-Ttext={}", hex(at)))
        .arg("--entry=0")
        .args(&defsym)
        .arg(&obj)
        .arg("-o")
        .arg(&elf)
        .output()
        .map_err(|e| format!("ld.lld: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "{src}: link failed\n{}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let lb = std::fs::read(&elf).map_err(|e| e.to_string())?;
    let le = Elf::parse(&lb).map_err(|e| e.0)?;
    let t = le.section(".text").ok_or("linked candidate: no .text")?;
    if t.addr != at {
        return Err(format!(
            "linked candidate: .text at {} not {}",
            hex(t.addr),
            hex(at)
        ));
    }
    let f = le
        .symbols
        .iter()
        .find(|s| s.name == func && s.shndx != 0)
        .ok_or(format!("{func}: not in {src}"))?;
    if f.value != at {
        return Err(format!(
            "{src}: {func} must be the first code of the file (it is at +{:#x})",
            f.value - at
        ));
    }
    Ok((le.bytes(t).to_vec(), elf))
}

/// Place `cand` (`FILE.s[:FN]`) for the function `orig` (`FILE.so:FUNCTION` or
/// `FILE.so:START:END`) and write the patched file to `out`.
pub fn place(
    orig: &str,
    cand: &str,
    out: &Path,
    explicit: Option<u64>,
    force_segment: bool,
    dir: &Path,
) -> Result<Placed, String> {
    let left =
        crate::deployment::image::elf_side(orig).ok_or(format!("{orig}: not an ELF file"))??;
    let bytes = std::fs::read(&left.elf).map_err(|e| format!("{}: {e}", left.elf))?;
    let e = Elf::parse(&bytes).map_err(|e| format!("{}: {}", left.elf, e.0))?;
    if rd(&bytes, 16, 2)? != 3 || e.machine != 183 {
        return Err(format!(
            "{}: placement is for AArch64 shared libraries (ET_DYN); static executables go \
             through ORIG.elf CAND.s --function F",
            left.elf
        ));
    }
    let (src, func) = crate::equivalence::source_spec(cand);
    let text = std::fs::read_to_string(&src).map_err(|e| format!("{src}: {e}"))?;
    let func = func
        .or_else(|| crate::equivalence::default_fn(&text))
        .ok_or(format!("{src}: name the function (FILE.s:fn)"))?;
    let (entry, size) = (left.entry, left.size);
    let ph = phdrs(&bytes)?;
    // first at the entry: the size, and in place when it fits
    let (code0, linked0) = link_at(&src, &func, entry, &e, dir)?;
    let need = code0.len() as u64;
    let mut patched = bytes.clone();
    let write = |p: &mut Vec<u8>, at: u64, code: &[u8]| -> Result<(), String> {
        let seg = ph
            .iter()
            .find(|q| {
                q.kind == 1
                    && q.flags & 1 != 0
                    && q.vaddr <= at
                    && at + code.len() as u64 <= q.vaddr + q.filesz
            })
            .ok_or(format!(
                "{}: not in the file part of an executable segment",
                hex(at)
            ))?;
        let fo = (seg.offset + at - seg.vaddr) as usize;
        p[fo..fo + code.len()].copy_from_slice(code);
        Ok(())
    };
    let (kind, start, jump, zone, note, seg_report, refs, linked) = if need <= size
        && explicit.is_none()
        && !force_segment
    {
        write(&mut patched, entry, &code0)?;
        (
            "in-place",
            entry,
            None,
            vec![(entry, entry + size)],
            None,
            Value::Null,
            Vec::new(),
            linked0,
        )
    } else {
        let unused = match explicit {
            Some(at) => Some(at),
            None if force_segment => None,
            None => caves(&bytes, &ph, need, entry, size).first().map(|c| c.0),
        };
        if let Some(at) = unused {
            if at % 4 != 0 || (at < entry + size && entry < at + need) {
                return Err(format!(
                    "--place {}: unaligned or overlapping the function",
                    hex(at)
                ));
            }
            let fo = ph
                .iter()
                .find(|q| {
                    q.kind == 1
                        && q.flags & 1 != 0
                        && q.vaddr <= at
                        && at + need <= q.vaddr + q.filesz
                })
                .map(|q| (q.offset + at - q.vaddr) as usize)
                .ok_or(format!(
                    "{}: not in the file part of an executable segment",
                    hex(at)
                ))?;
            if bytes[fo..fo + need as usize].chunks_exact(4).any(|c| {
                !matches!(
                    u32::from_le_bytes([c[0], c[1], c[2], c[3]]),
                    0 | 0xd503_201f
                )
            }) {
                return Err(format!(
                    "--place {}: the {need} bytes there are not all zero or nop words",
                    hex(at)
                ));
            }
            let j = branch(entry, at)?;
            let (code, linked) = link_at(&src, &func, at, &e, dir)?;
            write(&mut patched, at, &code)?;
            write(&mut patched, entry, &j.to_le_bytes())?;
            let refs = references(
                &bytes,
                &ph,
                at,
                at + code.len() as u64,
                (entry, entry + size),
            );
            (
                "unused-text",
                at,
                Some(j),
                vec![(entry, entry + 4), (at, at + code.len() as u64)],
                None,
                Value::Null,
                refs,
                linked,
            )
        } else {
            let k = ph.iter().position(|p| p.kind == 4).ok_or(
                "no unused text holds the candidate and the file has no PT_NOTE program header",
            )?;
            if ph[k + 1..].iter().any(|p| p.kind == 1) {
                return Err(format!(
                    "the PT_NOTE program header ({k}) precedes a PT_LOAD: the new segment would \
                     break the loader's ascending order"
                ));
            }
            let loads: Vec<&Ph> = ph.iter().filter(|p| p.kind == 1).collect();
            let align = loads
                .iter()
                .map(|p| p.align)
                .max()
                .unwrap_or(0x1000)
                .max(0x1000);
            let top = loads
                .iter()
                .map(|p| p.vaddr + p.memsz)
                .max()
                .ok_or("no PT_LOAD")?;
            let vaddr = top.div_ceil(align) * align;
            let offset = (bytes.len() as u64).div_ceil(align) * align + vaddr % align;
            let j = branch(entry, vaddr)?;
            let (code, linked) = link_at(&src, &func, vaddr, &e, dir)?;
            let len = code.len() as u64;
            patched.resize(offset as usize, 0);
            patched.extend_from_slice(&code);
            let phoff = rd(&bytes, 32, 8)?;
            let p = (phoff + 56 * k as u64) as usize;
            let mut h = Vec::with_capacity(56);
            h.extend_from_slice(&1u32.to_le_bytes());
            h.extend_from_slice(&5u32.to_le_bytes());
            for v in [offset, vaddr, vaddr, len, len, align] {
                h.extend_from_slice(&v.to_le_bytes());
            }
            patched[p..p + 56].copy_from_slice(&h);
            write(&mut patched, entry, &j.to_le_bytes())?;
            let mut zone = vec![(entry, entry + 4), (vaddr, vaddr + len)];
            // the header's bytes, where a segment maps the program header table
            if let Some(q) = loads
                .iter()
                .find(|q| q.offset <= p as u64 && p as u64 + 56 <= q.offset + q.filesz)
            {
                let a = q.vaddr + p as u64 - q.offset;
                zone.push((a, a + 56));
            }
            zone.sort();
            (
                "new-segment",
                vaddr,
                Some(j),
                zone,
                Some(k),
                json!({
                    "vaddr": hex(vaddr),
                    "file_offset": hex(offset),
                    "align": hex(align),
                    "program_header": k,
                    "replaces": "PT_NOTE",
                }),
                Vec::new(),
                linked,
            )
        }
    };
    let end = start + need;
    std::fs::write(out, &patched).map_err(|e| format!("{}: {e}", out.display()))?;
    // the patched file must still parse
    elf64::program_headers(&patched).map_err(|e| format!("patched file: {}", e.0))?;
    let patched_path = out.to_string_lossy().into_owned();
    let mut report = json!({
        "kind": kind,
        "entry": hex(entry),
        "start": hex(start),
        "end": hex(end),
        "code_bytes": need,
        "function_bytes": size,
        "zone": zone.iter().map(|(a, b)| [hex(*a), hex(*b)]).collect::<Vec<_>>(),
        "patched": patched_path,
    });
    if let Some(j) = jump {
        report["jump"] = json!(format!("{j:#010x}"));
    }
    if !seg_report.is_null() {
        report["segment"] = seg_report;
    }
    if kind == "unused-text" {
        report["references"] = json!(refs);
    }
    Ok(Placed {
        kind,
        entry,
        start,
        end,
        jump,
        zone,
        note,
        patched: patched_path,
        cand_spec: format!("{}:{func}", linked.display()),
        report,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn branch_and_targets() {
        assert_eq!(branch(0x1000, 0x1010), Ok(0x1400_0004));
        assert_eq!(branch(0x1010, 0x1000), Ok(0x17ff_fffc));
        assert!(branch(0, 1 << 28).is_err());
        assert_eq!(word_target(0x1400_0004, 0x1000), Some(0x1010));
        assert_eq!(word_target(0x9400_0004, 0x1000), Some(0x1010)); // bl
        assert_eq!(word_target(0x5400_0040, 0x1000), Some(0x1008)); // b.eq
        assert_eq!(word_target(0xb400_0040, 0x1000), Some(0x1008)); // cbz x0
        assert_eq!(word_target(0x1000_0040, 0x1000), Some(0x1008)); // adr x0
        assert_eq!(word_target(0xd65f_03c0, 0x1000), None); // ret
    }
}
