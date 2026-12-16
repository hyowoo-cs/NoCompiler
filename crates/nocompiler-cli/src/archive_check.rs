//! Bind Thumb firmware ranges to relocation-free archive ranges, optionally replaying L2 proofs.
use std::{
    fs,
    ops::Range,
    path::PathBuf,
    process::{Command, ExitCode},
};

use clap::Args;
use nocompiler_format::archive;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

#[derive(Args, Debug)]
pub struct ArchiveCheck {
    baseline: PathBuf,
    candidate: PathBuf,
    firmware: PathBuf,
    patched_firmware: PathBuf,
    verdict: PathBuf,
    /// Write the byte-exact candidate archive before comparing it.
    #[arg(long)]
    write: bool,
    /// Omit an explicitly selected region when its bytes cannot be carried into an object.
    #[arg(long, value_parser = region_address)]
    exclude_start: Vec<u32>,
    /// Re-run the L2 Lean proofs for the receipt's regions before binding the archive.
    #[arg(long)]
    replay_proof: bool,
    /// Certificate mapping for the replay, in equiv prove's RANGE=FILE syntax.
    #[arg(long, requires = "replay_proof")]
    cert: Option<String>,
    /// Proved goals for the replay, in equiv prove's RANGE=FILE syntax.
    #[arg(long, requires = "replay_proof")]
    lemmas: Option<String>,
    /// Explicit Thumb observations for the replay, in equiv prove's RANGE=REGS syntax.
    #[arg(long, requires = "replay_proof")]
    outs: Option<String>,
    /// Emit Lean statements binding the object bytes at arbitrary placements.
    #[arg(long)]
    emit_binding: Option<PathBuf>,
}

#[derive(Deserialize)]
struct Image {
    sha256: String,
}

#[derive(Deserialize)]
struct Images {
    left: Image,
    right: Image,
}

#[derive(Deserialize)]
struct Verdict {
    status: String,
    level: String,
    images: Images,
    in_place: InPlace,
    run: Run,
    functions: Vec<ProvedRegion>,
}

#[derive(Deserialize)]
struct InPlace {
    theorem: String,
    zone: Vec<[String; 2]>,
}

#[derive(Deserialize)]
struct Run {
    exit_code: u8,
}

#[derive(Deserialize, PartialEq, Eq)]
struct ProvedRegion {
    status: String,
    theorem: String,
    region: [String; 2],
    #[serde(default)]
    function: Option<String>,
    #[serde(default)]
    precondition: Vec<String>,
    #[serde(default)]
    requested_outputs: Option<String>,
}

#[derive(Clone)]
struct Section {
    kind: u32,
    flags: u32,
    address: u32,
    range: Range<usize>,
    link: usize,
    info: usize,
    entry_size: usize,
}

struct Symbol<'a> {
    name: &'a str,
    address: u32,
    size: u32,
    section: usize,
}

struct Elf<'a> {
    bytes: &'a [u8],
    sections: Vec<Section>,
    headers: Range<usize>,
}

fn bytes_at<const N: usize>(bytes: &[u8], offset: usize) -> Result<[u8; N], String> {
    let end = offset.checked_add(N).ok_or("ELF offset overflow")?;
    bytes
        .get(offset..end)
        .and_then(|field| field.try_into().ok())
        .ok_or_else(|| format!("truncated ELF at {offset:#x}"))
}

fn u16_at(bytes: &[u8], offset: usize) -> Result<u16, String> {
    bytes_at(bytes, offset).map(u16::from_le_bytes)
}

fn u32_at(bytes: &[u8], offset: usize) -> Result<u32, String> {
    bytes_at(bytes, offset).map(u32::from_le_bytes)
}

fn overlap<T: Ord>(a: &Range<T>, b: &Range<T>) -> bool {
    a.start < b.end && b.start < a.end
}

impl<'a> Elf<'a> {
    fn parse(bytes: &'a [u8], kind: u16) -> Result<Self, String> {
        if bytes.get(..7) != Some(b"\x7fELF\x01\x01\x01")
            || u16_at(bytes, 16)? != kind
            || u16_at(bytes, 18)? != 40
        {
            return Err("expected a little-endian ARM ELF32 of the requested type".into());
        }
        let start = u32_at(bytes, 32)? as usize;
        let stride = usize::from(u16_at(bytes, 46)?);
        let count = usize::from(u16_at(bytes, 48)?);
        if stride != 40
            || count == 0
            || start
                .checked_add(stride * count)
                .is_none_or(|end| end > bytes.len())
        {
            return Err("invalid ELF32 section header table".into());
        }
        let mut sections = Vec::with_capacity(count);
        for at in (start..start + stride * count).step_by(stride) {
            let kind = u32_at(bytes, at + 4)?;
            let offset = u32_at(bytes, at + 16)? as usize;
            let end = offset
                .checked_add(u32_at(bytes, at + 20)? as usize)
                .ok_or("section size overflow")?;
            if kind != 8 && end > bytes.len() {
                return Err("section extends beyond its file".into());
            }
            sections.push(Section {
                kind,
                flags: u32_at(bytes, at + 8)?,
                address: u32_at(bytes, at + 12)?,
                range: offset..end,
                link: u32_at(bytes, at + 24)? as usize,
                info: u32_at(bytes, at + 28)? as usize,
                entry_size: u32_at(bytes, at + 36)? as usize,
            });
        }
        Ok(Self {
            bytes,
            sections,
            headers: start..start + stride * count,
        })
    }

    fn functions(&self) -> Result<Vec<Symbol<'a>>, String> {
        let mut functions = Vec::new();
        for table in self.sections.iter().filter(|s| s.kind == 2) {
            let strings = self
                .sections
                .get(table.link)
                .filter(|s| s.kind == 3)
                .ok_or("invalid symbol string table")?;
            let strings = &self.bytes[strings.range.clone()];
            if table.entry_size != 16 || table.range.len() % 16 != 0 {
                return Err("invalid ELF32 symbol table".into());
            }
            for at in table.range.clone().step_by(16) {
                let section = usize::from(u16_at(self.bytes, at + 14)?);
                if self.bytes[at + 12] & 15 != 2 || section == 0 || section >= self.sections.len() {
                    continue;
                }
                let offset = u32_at(self.bytes, at)? as usize;
                let suffix = strings.get(offset..).ok_or("invalid symbol name offset")?;
                let end = suffix
                    .iter()
                    .position(|&ch| ch == 0)
                    .ok_or("unterminated symbol name")?;
                let name = std::str::from_utf8(&suffix[..end]).map_err(|e| e.to_string())?;
                functions.push(Symbol {
                    name,
                    address: u32_at(self.bytes, at + 4)? & !1,
                    size: u32_at(self.bytes, at + 8)?,
                    section,
                });
            }
        }
        Ok(functions)
    }

    fn code_range(&self, section: usize, address: u32, size: u32) -> Result<Range<usize>, String> {
        let index = section;
        let section = &self.sections[index];
        if section.kind != 1 || section.flags & 4 == 0 {
            return Err("function section is not executable PROGBITS".into());
        }
        let offset = address
            .checked_sub(section.address)
            .ok_or("code precedes its section")? as usize;
        let end = offset
            .checked_add(size as usize)
            .ok_or("code size overflow")?;
        if end > section.range.len() {
            return Err("code exceeds its section".into());
        }
        let range = section.range.start + offset..section.range.start + end;
        if range.start < 52
            || overlap(&range, &self.headers)
            || self.sections.iter().enumerate().any(|(other, part)| {
                other != index
                    && part.kind != 8
                    && !part.range.is_empty()
                    && overlap(&range, &part.range)
            })
        {
            return Err("code overlaps ELF metadata or another section".into());
        }
        Ok(range)
    }

    fn check_relocations(&self, index: usize, code: &Range<usize>) -> Result<(), String> {
        let section = &self.sections[index];
        let region = code.start - section.range.start..code.end - section.range.start;
        for table in self
            .sections
            .iter()
            .filter(|s| matches!(s.kind, 4 | 9) && s.info == index)
        {
            let stride = if table.kind == 4 { 12 } else { 8 };
            if table.entry_size != stride || table.range.len() % stride != 0 {
                return Err("invalid ELF32 relocation table".into());
            }
            for at in table.range.clone().step_by(stride) {
                let offset = u32_at(self.bytes, at)? as usize;
                let kind = u32_at(self.bytes, at + 4)? & 255;
                let width = match kind {
                    0 => continue,
                    // R_ARM_ABS32, REL32, (THM_)CALL/JUMP24, PREL31,
                    // MOV[WT], and THM_JUMP19 operate on a 4-byte field.
                    2 | 3 | 10 | 28..=30 | 42..=51 => 4,
                    _ => return Err(format!("unsupported relocation {kind} in patched section")),
                };
                if offset + width > section.range.len() {
                    return Err("relocation field exceeds its section".into());
                }
                if overlap(&region, &(offset..offset + width)) {
                    return Err(format!(
                        "relocation {kind} at section offset {offset:#x} overlaps the patch"
                    ));
                }
            }
        }
        Ok(())
    }
}

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn region_address(value: &str) -> Result<u32, String> {
    let value = value
        .strip_prefix("0x")
        .ok_or("expected hexadecimal region address")?;
    u32::from_str_radix(value, 16).map_err(|e| e.to_string())
}

#[derive(Serialize)]
struct Binding {
    member: String,
    function: String,
    scope: &'static str,
    member_file_offset: usize,
    section_index: usize,
    section_offset: u32,
    size: usize,
    firmware_start: u32,
}

fn read(path: &PathBuf) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|err| format!("{}: {err}", path.display()))
}

fn emit_binding(
    path: &PathBuf,
    bindings: &[Binding],
    older: &archive::Archive<'_>,
    candidate: &[u8],
) -> Result<(), String> {
    use std::io::Write as _;

    let newer = archive::open(candidate).map_err(|e| e.to_string())?;
    let mut output = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(|e| e.to_string())?;
    let write = |result: std::io::Result<()>| result.map_err(|err| err.to_string());
    write(writeln!(
        output,
        "import NoCompiler.Deployment.Binding.ThumbObject\n"
    ))?;
    write(writeln!(
        output,
        "open NoCompiler.Deployment.Binding NoCompiler.ISA.Armv7EM"
    ))?;
    write(writeln!(
        output,
        "namespace ArchiveBinding\nset_option maxRecDepth 4096\n"
    ))?;
    let mut emitted = std::collections::BTreeMap::new();
    for (region, binding) in bindings.iter().enumerate() {
        let key = (binding.member.as_str(), binding.section_index);
        let old = older
            .member(&binding.member)
            .ok_or("missing original member")?;
        let new = newer
            .member(&binding.member)
            .ok_or("missing patched member")?;
        let index = emitted.len();
        let index = match emitted.entry(key) {
            std::collections::btree_map::Entry::Occupied(entry) => *entry.get(),
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(index);
                for (side, bytes) in [("old", old.data()), ("new", new.data())] {
                    use std::fmt::Write as _;
                    let mut bytes_hex = String::with_capacity(2 * bytes.len());
                    for byte in bytes {
                        let _ = write!(bytes_hex, "{byte:02x}");
                    }
                    write(writeln!(
                        output,
                        "private def file_{side}_{index} : ByteArray := Relocatable.hexBytes \"{bytes_hex}\""
                    ))?;
                    write(writeln!(
                        output,
                        "private def section_{side}_{index} : ThumbObject.Section :="
                    ))?;
                    write(writeln!(
                        output,
                        "  (ThumbObject.parse file_{side}_{index} {}).getD ⟨#[], []⟩",
                        binding.section_index
                    ))?;
                    write(writeln!(
                        output,
                        "private theorem parsed_{side}_{index} : ThumbObject.parse file_{side}_{index} {} = some section_{side}_{index} := by native_decide",
                        binding.section_index
                    ))?;
                }
                index
            }
        };
        for (side, bytes) in [("old", old.data()), ("new", new.data())] {
            let slice =
                &bytes[binding.member_file_offset..binding.member_file_offset + binding.size];
            if slice.len() % 2 != 0 {
                return Err("Thumb binding slice has an odd byte length".into());
            }
            let halfwords = slice
                .chunks_exact(2)
                .map(|p| format!("0x{:04x}#16", u16::from_le_bytes([p[0], p[1]])))
                .collect::<Vec<_>>()
                .join(", ");
            let offset = binding.section_offset;
            let code = format!("⟨BitVec.ofNat 32 (base + {offset}), #[{halfwords}]⟩");
            write(writeln!(
                output,
                "def code_{side}_{region} (base : Nat) : Code := {code}"
            ))?;
            write(writeln!(
                output,
                "private theorem bound_{side}_{region} : ThumbObject.check section_{side}_{index} {offset} (thumbBytes {offset} (code_{side}_{region} 0)).bytes = true := by native_decide"
            ))?;
            write(writeln!(
                output,
                "theorem loaded_{side}_{region} (base : Nat) (mem : Addr32 → Byte)"
            ))?;
            write(writeln!(
                output,
                "    (placed : ThumbObject.Holds section_{side}_{index} base mem) : (code_{side}_{region} base).Loaded mem :="
            ))?;
            write(writeln!(
                output,
                "  ThumbObject.loaded parsed_{side}_{index} bound_{side}_{region} placed rfl\n"
            ))?;
        }
    }
    write(writeln!(output, "end ArchiveBinding"))
}

impl ArchiveCheck {
    fn replay(&self, verdict: &Verdict) -> Result<serde_json::Value, String> {
        let mut ranges = Vec::new();
        for item in &verdict.functions {
            let [start, end] = [
                region_address(&item.region[0])?,
                region_address(&item.region[1])?,
            ];
            if start >= end {
                return Err("empty or inverted replay region".into());
            }
            ranges.push(
                item.function
                    .clone()
                    .unwrap_or_else(|| format!("{start:#x}:{end:#x}")),
            );
        }
        let mut command = Command::new(std::env::current_exe().map_err(|e| e.to_string())?);
        command
            .args(["equiv", "prove"])
            .arg(&self.firmware)
            .arg(&self.patched_firmware)
            .args([
                "--in-place",
                "--scope",
                "region",
                "--function",
                &ranges.join(","),
            ]);
        for (flag, value) in [
            ("--cert", &self.cert),
            ("--lemmas", &self.lemmas),
            ("--outs", &self.outs),
        ] {
            if let Some(value) = value {
                command.args([flag, value]);
            }
        }
        let output = command
            .output()
            .map_err(|e| format!("Lean proof replay: {e}"))?;
        if !output.status.success() {
            return Err(format!(
                "Lean proof replay failed: {}{}",
                String::from_utf8_lossy(&output.stderr),
                String::from_utf8_lossy(&output.stdout)
            ));
        }
        let report: serde_json::Value = serde_json::from_slice(&output.stdout)
            .map_err(|e| format!("Lean proof replay report: {e}"))?;
        let fresh: Verdict = serde_json::from_value(report.clone())
            .map_err(|e| format!("Lean proof replay report: {e}"))?;
        if fresh.status != verdict.status
            || fresh.level != verdict.level
            || fresh.run.exit_code != 0
            || fresh.in_place.theorem != verdict.in_place.theorem
            || fresh.images.left.sha256 != verdict.images.left.sha256
            || fresh.images.right.sha256 != verdict.images.right.sha256
            || fresh.functions.len() != verdict.functions.len()
            || fresh
                .functions
                .iter()
                .zip(&verdict.functions)
                .any(|(a, b)| {
                    a.status != b.status
                        || a.theorem != b.theorem
                        || a.region != b.region
                        || a.precondition != b.precondition
                        || b.requested_outputs
                            .as_ref()
                            .is_some_and(|outs| Some(outs) != a.requested_outputs.as_ref())
                })
            || fresh.in_place.zone != verdict.in_place.zone
        {
            return Err(
                "Lean proof replay does not match the receipt's images, theorems and ranges".into(),
            );
        }
        Ok(report)
    }

    fn check(self) -> Result<(), String> {
        let baseline = read(&self.baseline)?;
        let firmware = read(&self.firmware)?;
        let patched = read(&self.patched_firmware)?;
        let verdict: Verdict =
            serde_json::from_slice(&read(&self.verdict)?).map_err(|err| err.to_string())?;
        if verdict.status != "proved"
            || verdict.level != "L2"
            || verdict.run.exit_code != 0
            || verdict.in_place.theorem != "RelCheck.in_place"
            || verdict.images.left.sha256 != sha(&firmware)
            || verdict.images.right.sha256 != sha(&patched)
            || verdict.functions.is_empty()
        {
            return Err(
                "verdict must be a successful L2 in-place proof for these firmware files".into(),
            );
        }
        let old = Elf::parse(&firmware, 2)?;
        let new = Elf::parse(&patched, 2)?;
        let linked = old.functions()?;
        let linked_new = new.functions()?;
        let ar = archive::open(&baseline).map_err(|e| e.to_string())?;
        if ar.thin || !ar.warnings.is_empty() {
            return Err("expected an intact ordinary archive".into());
        }
        let mut objects = Vec::new();
        for (_, member) in ar.objects() {
            let object =
                Elf::parse(member.data(), 1).map_err(|e| format!("{}: {e}", member.name))?;
            let functions = object.functions()?;
            objects.push((member, object, functions));
        }
        let mut expected = baseline.clone();
        let mut bindings = Vec::new();
        let mut written = Vec::new();
        let mut excluded = Vec::new();
        for region in &verdict.functions {
            if region.status != "verified-l2"
                || region.theorem != "RelCheck.deployed_equiv"
                || !verdict.in_place.zone.contains(&region.region)
            {
                return Err(format!("unproved or unbound region {:?}", region.region));
            }
            let start = region_address(&region.region[0])?;
            let end = region_address(&region.region[1])?;
            if self.exclude_start.contains(&start) {
                excluded.push(start);
                continue;
            }
            let size = end
                .checked_sub(start)
                .filter(|n| *n > 0)
                .ok_or("empty or inverted range")?;
            let contains = |s: &&Symbol<'_>| {
                s.address <= start
                    && s.address
                        .checked_add(s.size)
                        .is_some_and(|limit| end <= limit)
            };
            let mut matches = linked.iter().filter(contains).flat_map(|linked| {
                objects.iter().flat_map(move |(member, obj, funcs)| {
                    funcs
                        .iter()
                        .filter(move |symbol| {
                            symbol.name == linked.name && symbol.size == linked.size
                        })
                        .map(move |symbol| (linked, member, obj, symbol))
                })
            });
            let (func, member, obj, symbol) = matches
                .next()
                .ok_or_else(|| format!("no matching archive symbol for {start:#x}..{end:#x}"))?;
            if matches.next().is_some() {
                return Err(format!("ambiguous archive symbol for {start:#x}..{end:#x}"));
            }
            let candidate_func = linked_new
                .iter()
                .find(|s| s.name == func.name && s.address == func.address && s.size == func.size)
                .ok_or("patched firmware symbol differs")?;
            let linked_old = old.code_range(func.section, start, size)?;
            let linked_patch = new.code_range(candidate_func.section, start, size)?;
            let object_address = symbol
                .address
                .checked_add(start - func.address)
                .ok_or("object address overflow")?;
            let local = obj.code_range(symbol.section, object_address, size)?;
            obj.check_relocations(symbol.section, &local)
                .map_err(|e| format!("{}: {}: {e}", member.name, func.name))?;
            if obj.bytes[local.clone()] != firmware[linked_old] {
                return Err(format!(
                    "original object bytes differ from firmware for {} at {start:#x}",
                    func.name
                ));
            }
            let member_offset = usize::try_from(member.offset).map_err(|e| e.to_string())?;
            let absolute = member_offset + local.start..member_offset + local.end;
            if written.iter().any(|previous| overlap(previous, &absolute)) {
                return Err("archive patch ranges overlap".into());
            }
            expected[absolute.clone()].copy_from_slice(&patched[linked_patch]);
            written.push(absolute);
            bindings.push(Binding {
                member: member.name.clone(),
                function: func.name.into(),
                scope: if size == func.size {
                    "whole-function"
                } else {
                    "region"
                },
                member_file_offset: local.start,
                section_index: symbol.section,
                section_offset: object_address,
                size: size as usize,
                firmware_start: start,
            });
        }
        if bindings.is_empty()
            || self
                .exclude_start
                .iter()
                .any(|address| !excluded.contains(address))
        {
            return Err("no bound regions or an unknown excluded address".into());
        }
        let replay = self
            .replay_proof
            .then(|| self.replay(&verdict))
            .transpose()?;
        if self.write {
            let mut output = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&self.candidate)
                .map_err(|e| format!("{}: {e}", self.candidate.display()))?;
            std::io::Write::write_all(&mut output, &expected).map_err(|e| e.to_string())?;
        }
        let candidate = read(&self.candidate)?;
        if candidate != expected {
            return Err("candidate archive differs from the expected byte-exact patch".into());
        }
        if let Some(path) = &self.emit_binding {
            emit_binding(path, &bindings, &ar, &candidate)?;
        }
        println!(
            "{}",
            serde_json::json!({
                "status": "tool-checked",
                "firmware_proof_replayed": replay.is_some(),
                "firmware_proof": replay,
                "redistribution_verified": false,
                "baseline_sha256": sha(&baseline),
                "candidate_sha256": sha(&candidate),
                "firmware_sha256": verdict.images.right.sha256,
                "regions": bindings,
                "excluded_starts": excluded,
            })
        );
        Ok(())
    }

    pub fn run(self) -> ExitCode {
        match self.check() {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("archive-check: {err}");
                ExitCode::from(1)
            }
        }
    }
}
