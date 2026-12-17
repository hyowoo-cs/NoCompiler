//! Inspect and patch relocatable ELF objects and ordinary archives.
mod window;

use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

use clap::{Args, Subcommand};
use nocompiler_format::relocatable::{self, Isa, Located};
use serde_json::json;
use sha2::{Digest, Sha256};

#[derive(Subcommand)]
pub enum ObjectCommand {
    /// Read bytes, symbols, and relocations without applying a layout.
    Inspect {
        /// FILE.o:FUNCTION, FILE.a:FUNCTION, or FILE.a:MEMBER:FUNCTION.
        input: String,
    },
    /// Write an in-place object/archive patch after checking its relocation fields.
    Patch(Patch),
    /// Prove an object slice with the section placement left arbitrary.
    #[command(hide = true)]
    Prove(ObjectProof),
}

#[derive(Args)]
pub struct Patch {
    /// FILE.o:FUNCTION, FILE.a:FUNCTION, or FILE.a:MEMBER:FUNCTION.
    original: String,
    /// FILE.o:FUNCTION, FILE.a[:MEMBER]:FUNCTION, or FILE.s[:FUNCTION].
    candidate: String,
    /// Byte offset within the original function.
    #[arg(long, default_value_t = 0)]
    offset: usize,
    /// Length of the region being replaced. Defaults to the rest of the function.
    #[arg(long)]
    size: Option<usize>,
    /// Write to a new file. The archive index and all other members are preserved.
    #[arg(long)]
    patched: PathBuf,
}

pub(super) struct Selector<'a> {
    pub(super) file: &'a str,
    pub(super) member: Option<&'a str>,
    pub(super) function: &'a str,
}

pub(super) fn selector(input: &str) -> Option<Selector<'_>> {
    let (file, rest) = input.split_once(':')?;
    let path = Path::new(file);
    if !matches!(path.extension().and_then(|e| e.to_str()), Some("o" | "a")) {
        return None;
    }
    let (member, function) = match rest.split_once(':') {
        Some((m, f)) if path.extension().is_some_and(|ext| ext == "a") => (Some(m), f),
        Some(_) => return None,
        None => (None, rest),
    };
    (!function.is_empty() && member.is_none_or(|m| !m.is_empty())).then_some(Selector {
        file,
        member,
        function,
    })
}

pub(super) fn read(file: &str) -> Result<Vec<u8>, String> {
    fs::read(file).map_err(|e| format!("{file}: {e}"))
}

pub(super) fn locate<'a>(data: &'a [u8], selector: &Selector<'_>) -> Result<Located<'a>, String> {
    relocatable::locate(data, selector.member, selector.function)
        .map_err(|e| format!("{}: {e}", selector.file))
}

fn inspect(input: &str) -> Result<(), String> {
    let src = selector(input).ok_or("expected FILE.o:FUNCTION or FILE.a[:MEMBER]:FUNCTION")?;
    let bytes = read(src.file)?;
    let found = locate(&bytes, &src)?;
    let f = found.function;
    println!(
        "{}",
        json!({
            "file": src.file, "member": found.member, "isa": format!("{:?}", found.object.isa),
            "name": f.name, "section": f.section, "section_offset": f.offset, "size": f.file.len(),
            "section_alignment": f.section_align, "member_file_offset": f.file.start,
            "code": hex(f.bytes),
            "relocations": f.relocations.iter().map(|r| json!({
                "offset": r.offset, "kind": r.kind, "symbol": r.symbol, "addend": r.addend,
            })).collect::<Vec<_>>(),
        })
    );
    Ok(())
}

fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

pub(super) fn assemble(source: &str, isa: Isa, flags: u32) -> Result<Vec<u8>, String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let output = dir.path().join("candidate.o");
    let mut clang = Command::new(std::env::var_os("CLANG").unwrap_or_else(|| "clang".into()));
    clang.arg(format!("--target={}", isa.triple()));
    match isa {
        Isa::Thumb => {
            clang.arg("-mcpu=cortex-m7");
        }
        Isa::Rv64 => {
            clang.args([
                if flags & 1 == 0 {
                    "-march=rv64g"
                } else {
                    "-march=rv64gc"
                },
                "-mno-relax",
            ]);
        }
        Isa::AArch64 => {}
    }
    let result = clang
        .args(["-x", "assembler", "-c"])
        .arg(source)
        .arg("-o")
        .arg(&output)
        .output()
        .map_err(|e| format!("cannot run clang: {e}"))?;
    if !result.status.success() {
        return Err(format!(
            "assembling {source}: {}",
            String::from_utf8_lossy(&result.stderr).trim()
        ));
    }
    fs::read(output).map_err(|e| e.to_string())
}

pub(super) fn read_candidate(
    specification: &str,
    original: &Selector<'_>,
    isa: Isa,
    flags: u32,
) -> Result<Vec<u8>, String> {
    if let Some(src) = selector(specification) {
        let bytes = read(src.file)?;
        let found = locate(&bytes, &src)?;
        if found.object.isa != isa {
            return Err("candidate and original target different ISAs".into());
        }
        if isa == Isa::Rv64 && flags & 1 == 0 && found.object.flags & 1 != 0 {
            return Err("compressed candidate requires RVC on the original object".into());
        }
        found
            .object
            .check_patch(&found.function, 0, found.function.bytes.len())?;
        return Ok(found.function.bytes.to_vec());
    }
    let explicit = specification.split_once(':');
    let (file, name) = explicit.unwrap_or((specification, original.function));
    if Path::new(file).extension().and_then(|s| s.to_str()) != Some("s") {
        return Err(
            "expected FILE.o:FUNCTION, FILE.a[:MEMBER]:FUNCTION or FILE.s[:FUNCTION]".into(),
        );
    }
    let bytes = assemble(file, isa, flags)?;
    let object = relocatable::Object::parse(&bytes)?;
    if let Some(function) = object.function(name)? {
        object.check_patch(&function, 0, function.bytes.len())?;
        return Ok(function.bytes.to_vec());
    }
    if explicit.is_some() {
        return Err(format!("{file}: no defined function {name}"));
    }
    // Plain assembly snippets need no function declarations at the call site.
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let source = dir.path().join("snippet.s");
    let body = fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
    let mode = if isa == Isa::Thumb {
        ".syntax unified\n.thumb\n.thumb_func\n"
    } else {
        ""
    };
    let wrapped = format!(
        ".text\n.globl nc_patch_snippet\n.type nc_patch_snippet, %function\n{mode}\
         nc_patch_snippet:\n{body}\n.size nc_patch_snippet, .-nc_patch_snippet\n"
    );
    fs::write(&source, wrapped).map_err(|e| e.to_string())?;
    let bytes = assemble(source.to_str().ok_or("invalid temporary path")?, isa, flags)?;
    let selected = relocatable::locate(&bytes, None, "nc_patch_snippet")?;
    selected
        .object
        .check_patch(&selected.function, 0, selected.function.bytes.len())?;
    Ok(selected.function.bytes.to_vec())
}

pub(super) fn padded(
    mut code: Vec<u8>,
    size: usize,
    isa: Isa,
    flags: u32,
) -> Result<Vec<u8>, String> {
    if code.len() > size {
        return Err("candidate is larger than the selected region".into());
    }
    let nop: &[u8] = match isa {
        Isa::AArch64 => &[0x1f, 0x20, 0x03, 0xd5],
        Isa::Thumb => &[0x00, 0xbf],
        Isa::Rv64 if flags & 1 != 0 => &[0x01, 0x00],
        Isa::Rv64 => &[0x13, 0x00, 0x00, 0x00],
    };
    if (size - code.len()) % nop.len() != 0 {
        return Err("the replacement cannot be padded to the selected size".into());
    }
    while code.len() < size {
        code.extend_from_slice(nop);
    }
    Ok(code)
}

fn write_new(path: &Path, data: &[u8]) -> Result<(), String> {
    let parent = path
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let result = (|| -> std::io::Result<()> {
        let mut temporary = tempfile::NamedTempFile::new_in(parent)?;
        temporary.write_all(data)?;
        temporary.persist_noclobber(path)?;
        Ok(())
    })();
    result.map_err(|e| format!("{}: {e}", path.display()))
}

fn patch(args: &Patch) -> Result<(), String> {
    let selector = selector(&args.original).ok_or("invalid original object selector")?;
    let mut original = read(selector.file)?;
    let found = locate(&original, &selector)?;
    let size = args
        .size
        .unwrap_or_else(|| found.function.bytes.len().saturating_sub(args.offset));
    found
        .object
        .check_patch(&found.function, args.offset, size)?;
    window::check(&found, args.offset..args.offset + size)?;
    let candidate = padded(
        read_candidate(
            &args.candidate,
            &selector,
            found.object.isa,
            found.object.flags,
        )?,
        size,
        found.object.isa,
        found.object.flags,
    )?;
    let base = found.member_offset + found.function.file.start + args.offset;
    let member = found.member.clone();
    original[base..base + size].copy_from_slice(&candidate);
    window::check(
        &locate(&original, &selector)?,
        args.offset..args.offset + size,
    )?;
    write_new(&args.patched, &original)?;
    println!(
        "{}",
        json!({
            "status": "tool-checked", "member": member, "function": selector.function,
            "file_offset": base, "size": size, "sha256": format!("{:x}", Sha256::digest(&original)),
        })
    );
    Ok(())
}

impl ObjectCommand {
    pub fn run(self) -> ExitCode {
        let result = match self {
            Self::Inspect { input } => inspect(&input),
            Self::Patch(args) => patch(&args),
            Self::Prove(args) => return args.run(),
        };
        match result {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("equiv object: {err}");
                ExitCode::from(3)
            }
        }
    }
}

/// Options for a file-bound object proof. This path never reports ordinary
/// fixed-address equivalence as a placement-independent result.
#[derive(Args)]
pub struct ObjectProof {
    /// The public route sets this only for an explicit function claim.
    #[arg(skip)]
    pub function_scope: bool,
    pub original: String,
    pub candidate: String,
    #[arg(long, default_value_t = 0)]
    pub offset: usize,
    #[arg(long)]
    pub size: Option<usize>,
    #[arg(long)]
    pub patched: Option<PathBuf>,
    #[arg(long)]
    pub keep: Option<PathBuf>,
    #[arg(long)]
    pub lean_dir: Option<PathBuf>,
    /// Existing path-checker certificate with addresses relative to the selected slice.
    #[arg(long)]
    pub cert: Option<PathBuf>,
    /// Hand-proved Thumb path-checker goals.
    #[arg(long)]
    pub lemmas: Option<PathBuf>,
}

fn words(code: &[u8], length: usize) -> String {
    code.chunks_exact(length)
        .map(|word| {
            let value = word
                .iter()
                .enumerate()
                .fold(0_u32, |acc, (i, b)| acc | (u32::from(*b) << (8 * i)));
            format!("{value}#{}", length * 8)
        })
        .collect::<Vec<_>>()
        .join(",")
}

enum RelocationBinding {
    Plain,
    LocalBranch,
    TerminalCall,
    TerminalData,
}

fn bind_object(
    original: &[u8],
    patched: &[u8],
    member: &std::ops::Range<usize>,
    window: &std::ops::Range<usize>,
    code_region: &std::ops::Range<usize>,
    isa: Isa,
    section: (usize, u64, RelocationBinding),
) -> String {
    let (index, offset, binding) = section;
    let machine = match isa {
        Isa::Thumb => "thumb",
        Isa::Rv64 => "rv64",
        Isa::AArch64 => "aarch64",
    };
    let byte_array = |data: &[u8]| {
        if nocompiler_proof::axioms::kernel_only() {
            let bytes = data
                .iter()
                .map(|byte| byte.to_string())
                .collect::<Vec<_>>()
                .join(", ");
            format!("ByteArray.mk #[{bytes}]")
        } else {
            format!("hexBytes \"{}\"", hex(data))
        }
    };
    let start = member.start;
    let stop = member.end;
    let window_start = window.start;
    let edit_size = window.len();
    let window_size = code_region.len();
    let (files, outside) = if nocompiler_proof::axioms::kernel_only() {
        let header = byte_array(&original[..window.start]);
        let trailer = byte_array(&original[window.end..]);
        let left = byte_array(&original[window.clone()]);
        let right = byte_array(&patched[window.clone()]);
        (
            format!(
                r#"
def fileHeader : ByteArray := {header}
def fileTrailer : ByteArray := {trailer}
def leftWindow : ByteArray := {left}
def rightWindow : ByteArray := {right}
def originalFile : ByteArray := fileHeader ++ (leftWindow ++ fileTrailer)
def patchedFile : ByteArray := fileHeader ++ (rightWindow ++ fileTrailer)

private theorem sameOutsideConcat (header left right trailer : ByteArray)
    (length : left.size = right.size) :
    sameOutside (header ++ (left ++ trailer)) (header ++ (right ++ trailer))
      header.size left.size = true := by
  have suffix (middle : ByteArray) :
      (header ++ (middle ++ trailer)).extract (header.size + middle.size)
        (header ++ (middle ++ trailer)).size = trailer := by
    rw [ByteArray.size_append, ByteArray.extract_append_size_add]
    exact ByteArray.extract_append_eq_right rfl ByteArray.size_append
  rw [sameOutside, suffix, length, suffix]
  simp [ByteArray.extract_append_eq_left, length]
"#
            ),
            "sameOutsideConcat fileHeader leftWindow rightWindow fileTrailer rfl",
        )
    } else {
        (
            format!(
                "def originalFile : ByteArray := {}\ndef patchedFile : ByteArray := {}",
                byte_array(original),
                byte_array(patched)
            ),
            "by native_decide",
        )
    };
    let file_section_start = code_region.start - start - offset as usize;
    let (imports, rules, constraints) = match binding {
        RelocationBinding::LocalBranch => (
            "import NoCompiler.Deployment.Binding.LocalBranch",
            format!(
                "def localL := (LocalBranch.resolve originalMember .{machine} {index} sectionOffset {window_size}).getD []\n\
                 def localR := (LocalBranch.resolve patchedMember .{machine} {index} sectionOffset {window_size}).getD []"
            ),
            format!(
                " ∧\n    LocalBranch.resolve originalMember .{machine} {index} sectionOffset {window_size} = some localL ∧\n    \
                 LocalBranch.resolve patchedMember .{machine} {index} sectionOffset {window_size} = some localR ∧\n    \
                 LocalBranch.preserves localL localR = true"
            ),
        ),
        RelocationBinding::TerminalCall => {
            let (module, fields, imports) = match isa {
                Isa::AArch64 => (
                    "AArch64Call",
                    "0, 0, 0, 0, 0",
                    "import NoCompiler.Deployment.Binding.AArch64Call",
                ),
                Isa::Rv64 => (
                    "RV64CallPair",
                    "0, 0, 0, 0, 0, 0, 0",
                    "import NoCompiler.Deployment.Binding.RV64CallPair",
                ),
                Isa::Thumb => (
                    "ThumbCall",
                    "0, 0, 0, 0",
                    "import NoCompiler.Deployment.Binding.ThumbCall",
                ),
            };
            (
                imports,
                format!(
                    "def callL := ({module}.resolve originalMember {index} sectionOffset {window_size}).getD ⟨{fields}⟩\n\
                     def callR := ({module}.resolve patchedMember {index} sectionOffset {window_size}).getD ⟨{fields}⟩"
                ),
                format!(
                    " ∧\n    {module}.resolve originalMember {index} sectionOffset {window_size} = some callL ∧\n    \
                     {module}.resolve patchedMember {index} sectionOffset {window_size} = some callR ∧\n    \
                     {module}.preserves callL callR = true"
                ),
            )
        }
        RelocationBinding::TerminalData => {
            let (imports, module, fields) = match isa {
                Isa::AArch64 => (
                    "import NoCompiler.Deployment.Binding.AArch64DataPair",
                    "AArch64DataPair",
                    "0, 0, 0, 0, 0, 0",
                ),
                Isa::Rv64 => (
                    "import NoCompiler.Deployment.Binding.RV64DataPair",
                    "RV64DataPair",
                    "0, 0, 0, 0, 0, 0, 0, 0",
                ),
                Isa::Thumb => (
                    "import NoCompiler.Deployment.Binding.ThumbData",
                    "ThumbData",
                    "0, 0, 0, 0",
                ),
            };
            (
                imports,
                format!(
                    "def dataL := ({module}.resolve originalMember {index} sectionOffset {window_size}).getD ⟨{fields}⟩\n\
                     def dataR := ({module}.resolve patchedMember {index} sectionOffset {window_size}).getD ⟨{fields}⟩"
                ),
                format!(
                    " ∧\n    {module}.resolve originalMember {index} sectionOffset {window_size} = some dataL ∧\n    \
                     {module}.resolve patchedMember {index} sectionOffset {window_size} = some dataR ∧\n    \
                     {module}.preserves dataL dataR = true"
                ),
            )
        }
        RelocationBinding::Plain => ("", String::new(), String::new()),
    };
    format!(
        r#"import NoCompiler.Deployment.Binding.ObjectCode
import NoCompiler.Core.Equiv
{imports}

open NoCompiler
open NoCompiler.Deployment.Binding
open NoCompiler.Deployment.Binding.Relocatable

namespace ObjectProof
set_option maxRecDepth 4096

{files}
def originalMember : ByteArray := originalFile.extract {start} {stop}
def patchedMember : ByteArray := patchedFile.extract {start} {stop}
def originalSection : Section := (parse originalMember .{machine} {index}).getD ⟨#[], []⟩
def patchedSection : Section := (parse patchedMember .{machine} {index}).getD ⟨#[], []⟩

def sectionOffset : Nat := {offset}
{rules}

def FileMatches : Prop :=
    sameOutside originalFile patchedFile {window_start} {edit_size} = true ∧
    parseAt originalMember .{machine} {index} = some ({file_section_start}, originalSection) ∧
    parseAt patchedMember .{machine} {index} = some ({file_section_start}, patchedSection){constraints}

private theorem parsedSection (file : ByteArray) (isa : Relocatable.Isa) (index offset : Nat)
    (checked : (Relocatable.parseAt file isa index).map Prod.fst = some offset) :
    Relocatable.parseAt file isa index = some (offset, (Relocatable.parse file isa index).getD ⟨#[], []⟩) := by
  unfold Relocatable.parse
  cases result : Relocatable.parseAt file isa index with
  | none => simp [result] at checked
  | some pair =>
    obtain ⟨found, sec⟩ := pair
    have offsetEq : found = offset := by simpa [result] using checked
    simp [offsetEq]

theorem in_place : FileMatches := by
  refine ⟨{outside}, parsedSection _ _ _ _ (by native_decide), ?_⟩
  first
  | exact parsedSection _ _ _ _ (by native_decide)
  | exact ⟨parsedSection _ _ _ _ (by native_decide), by native_decide⟩

"#
    )
}

const RV64_CERT_IMPORTS: &str = "import NoCompiler.Deployment.Binding.RV64Canonical\n\
                                 import NoCompiler.ISA.RV64.Rel.Checker.Soundness\n";

const AARCH64_CERT_IMPORTS: &str = "import NoCompiler.Deployment.Binding.AArch64Canonical\n\
                                    import NoCompiler.ISA.AArch64.Rel.Main\n";

const THUMB_CERT_IMPORTS: &str = "import NoCompiler.Deployment.Binding.ThumbCanonical\n\
                                 import NoCompiler.ISA.Armv7EM.Rel.Main\n";

fn canonical_certificate_proof(
    isa: Isa,
    code_l: &[u8],
    code_r: &[u8],
    cert: Option<&Path>,
    has_hand: bool,
    function_scope: bool,
) -> Result<String, String> {
    use crate::certificate::Target;
    let (target, arch, state, shift, pre, obs, sound, placement) = match isa {
        Isa::Rv64 => (
            Target::Riscv64,
            "RV64",
            "State",
            "Mixed.shiftPc",
            "certificate.Pre",
            "certificate.obs",
            "check_sound certificateOK (by native_decide)",
            "placed (placeBase p) align wordsL wordsR canonical",
        ),
        Isa::AArch64 => (
            Target::Aarch64,
            "AArch64",
            "Arm64.State",
            "shiftPc",
            "(Pre certificate)",
            "(obsOf certificate)",
            "check_sound certificateOK",
            "placed (placeBase p) wordsL wordsR canonical",
        ),
        Isa::Thumb => (
            Target::Thumb,
            "Armv7EM",
            "NoCompiler.ISA.Armv7EM.State",
            "shiftPc",
            "(Pre .withDsp certificate)",
            "(obsOf certificate)",
            "check_sound certificateOK",
            "placed .withDsp (placeBase p) align wordsL wordsR canonical",
        ),
    };
    let (
        bridge,
        code,
        domain,
        address,
        address_width,
        word_size,
        register_count,
        bytes,
        profile,
        zone,
    ) = if isa == Isa::Thumb {
        (
            "ThumbCanonical",
            "NoCompiler.ISA.Armv7EM.Code",
            "Dom32",
            "Addr32",
            32,
            2,
            15,
            "thumbBytes",
            ".withDsp ",
            "(obsOf certificate).zone ",
        )
    } else {
        (
            if isa == Isa::AArch64 {
                "AArch64Canonical"
            } else {
                "RV64Canonical"
            },
            "Code",
            "Dom",
            "Word",
            64,
            4,
            32,
            "rvBytes",
            "",
            "",
        )
    };
    let units = if isa == Isa::Thumb {
        "halfwords"
    } else {
        "words"
    };
    let alignment = if isa == Isa::Thumb {
        "(-(placeBase p)).getLsbD 0 = false"
    } else {
        "aligned (-(placeBase p)) 4"
    };
    let mut certificate = cert
        .map(|cert| fs::read_to_string(cert).map_err(|e| format!("{}: {e}", cert.display())))
        .transpose()?
        .unwrap_or_default();
    certificate.push_str(&format!("\nexit {:#x}\n", code_l.len()));
    let certificate = crate::certificate::parse_certificate(
        &certificate,
        target,
        Some((0..register_count).collect()),
        None,
        None,
        None,
    )?;
    if certificate.frame.is_some()
        || !certificate.reorders.is_empty()
        || !certificate.sums.is_empty()
        || !certificate.raw.calls.is_empty()
        || !certificate.raw.contracts.is_empty()
        || !certificate.raw.contract_pre.is_empty()
    {
        return Err("relocatable certificates require the unframed path checker".into());
    }
    let parsed = certificate.cert;
    let return_style = match isa {
        Isa::Rv64 => (
            &[0x67, 0x80, 0, 0][..],
            "s.reg NoCompiler.Reg.ra",
            "placedReturns (placeBase p) align wordsL wordsR (by native_decide) (by native_decide) canonical",
        ),
        Isa::AArch64 => (
            &[0xc0, 0x03, 0x5f, 0xd6][..],
            "NoCompiler.ISA.AArch64.reg s NoCompiler.ISA.AArch64.Reg.x30",
            "placedReturns (placeBase p) wordsL wordsR (by native_decide) (by native_decide) canonical",
        ),
        Isa::Thumb => (
            &[0x70, 0x47][..],
            "returnPc (s.reg NoCompiler.ISA.Armv7EM.Reg4.lr)",
            "placedReturns .withDsp (placeBase p) align wordsL wordsR (by native_decide) (by native_decide) canonical",
        ),
    };
    let (encoding, link, goal) = return_style;
    let has_return = |code: &[u8]| code.chunks_exact(word_size).any(|insn| insn == encoding);
    let returning = has_return(code_l) && has_return(code_r);
    if function_scope && !returning {
        return Err("function replay requires a supported leaf return on both sides".into());
    }
    let (shape_check, ret_premises, placement) = if returning {
        (
            "checkedReturns",
            format!(
                "¬ (dom (placeBase p) canonicalL.{units}).mem ({link}) →\n      \
                 ¬ (dom (placeBase p) canonicalR.{units}).mem ({link}) →\n      "
            ),
            goal,
        )
    } else {
        ("checkedWords", String::new(), placement)
    };
    let (check, hand, sound) = if has_hand {
        ("checkH", " hand", "checkH_sound certificateOK hand_ok")
    } else {
        ("check", "", sound)
    };
    // Keep the contract check in the audited theorem. A supplied certificate
    // may guide alignment, but may neither restrict inputs nor hide outputs.
    let (fixed, fixed_fact) = if function_scope {
        (
            format!(
                "(certificate.pre.isEmpty = true ∧ certificate.zone = 0 ∧ certificate.entryZone = 0 ∧ certificate.entryMemR = 0 ∧ (List.range {register_count}).all (fun n => certificate.outs.any (fun r => r.val == n)) = true) ∧\n    "
            ),
            "(by native_decide), ",
        )
    } else {
        (String::new(), "")
    };
    let left = words(code_l, word_size);
    let right = words(code_r, word_size);
    Ok(format!(
        r#"
open NoCompiler.ISA.{arch} NoCompiler.ISA.{arch}.Rel NoCompiler.Rel
open NoCompiler.Deployment.Binding.{bridge}

def canonicalL : {code} := ⟨0, #[{left}]⟩
def canonicalR : {code} := ⟨0, #[{right}]⟩
def certificate : Cert := {parsed}
def domainL : {domain} := dom 0 canonicalL.{units}
def domainR : {domain} := dom 0 canonicalR.{units}

theorem certificateOK : NoCompiler.ISA.{arch}.Rel.{check} {profile}canonicalL domainL 0
    canonicalR domainR 0 certificate{hand} = true := by native_decide

theorem canonical : PartialEquiv {profile}canonicalL domainL 0 canonicalR domainR 0
    {pre} {obs} :=
  {sound}

theorem wordsL : {shape_check} canonicalL.{units} = true := by native_decide
theorem wordsR : {shape_check} canonicalR.{units} = true := by native_decide
def bytesL : CodeBytes := {bytes} sectionOffset canonicalL
def bytesR : CodeBytes := {bytes} sectionOffset canonicalR
theorem boundL : Relocatable.check originalSection sectionOffset bytesL.bytes = true := by native_decide
theorem boundR : Relocatable.check patchedSection sectionOffset bytesR.bytes = true := by native_decide
def placeBase (p : Nat) : {address} := BitVec.ofNat {address_width} (p + sectionOffset)

theorem deployed_equiv (p : Nat) (mL mR : {address} → NoCompiler.Machine.Byte)
    (loadedL : Relocatable.Holds originalSection p mL)
    (loadedR : Relocatable.Holds patchedSection p mR)
    (align : {alignment}) :
    FileMatches ∧ {fixed}InMem bytesL p mL ∧ InMem bytesR p mR ∧
    (∀ (s l r : {state}), s.pc = placeBase p →
      RelEntry domainL domainR {zone}({shift} (-(placeBase p)) s) →
      {ret_premises}{pre} ({shift} (-(placeBase p)) s) →
      Run {profile}⟨placeBase p, canonicalL.{units}⟩ (dom (placeBase p) canonicalL.{units}) s l →
      Run {profile}⟨placeBase p, canonicalR.{units}⟩ (dom (placeBase p) canonicalR.{units}) s r →
      {obs}.Eq s l r) :=
  ⟨in_place, {fixed_fact}Relocatable.inMem boundL loadedL, Relocatable.inMem boundR loadedR,
    {placement}⟩

end ObjectProof
"#
    ))
}

fn terminal_call_proof(
    isa: Isa,
    code_l: &[u8],
    code_r: &[u8],
    cert: Option<&Path>,
    has_hand: bool,
) -> Result<String, String> {
    let generated = canonical_certificate_proof(isa, code_l, code_r, cert, has_hand, false)?;
    let (prefix, _) = generated
        .split_once("\ntheorem deployed_equiv")
        .ok_or("missing terminal call prefix proof")?;
    let (addr, addr_width, unit, unit_bytes, bias, profile, zone, bytes) = match isa {
        Isa::Thumb => (
            "Addr32",
            32,
            "halfwords",
            2,
            " + 4",
            ".withDsp ",
            "(obsOf certificate).zone ",
            "thumbBytes",
        ),
        _ => ("Word", 64, "words", 4, "", "", "", "rvBytes"),
    };
    let (binding, displacement, state, pre, obs, shift, premise, opcode, field, args) = match isa {
        Isa::AArch64 => (
            "AArch64Call",
            28,
            "Arm64.State",
            "Pre certificate",
            "(obsOf certificate)",
            "shiftPc",
            "    (alignedCall : delta &&& 3 = 0)\n",
            "theorem callOpcode : callL.instruction &&& 0xfc000000 = 0x94000000 := by native_decide",
            "#[NoCompiler.Deployment.Link.Relocatable.patchWord .a64Call26 0x94000000 (delta.signExtend 64)]",
            (
                "callOpcode",
                "outside alignedCall reaches",
                "wordsL wordsR canonical",
            ),
        ),
        Isa::Rv64 => (
            "RV64CallPair",
            32,
            "State",
            "certificate.Pre",
            "certificate.obs",
            "Mixed.shiftPc",
            "    (range : delta.slt 0x7ffff800#32)\n    (alignedCall : aligned (callL.target symbols) 4)\n    (align : aligned (-(placeBase p)) 4)\n",
            "theorem auipcOpcode : callL.auipc &&& 0xfff = 0x97 := by native_decide\n\
             theorem jalrOpcode : callL.jalr &&& 0xfffff = 0x000080e7 := by native_decide",
            "RV64CallPair.callWords delta",
            (
                "auipcOpcode jalrOpcode",
                "outside range alignedCall reaches atEntry (by native_decide) (by native_decide)",
                "align wordsL wordsR canonical",
            ),
        ),
        Isa::Thumb => (
            "ThumbCall",
            25,
            "NoCompiler.ISA.Armv7EM.State",
            "Pre .withDsp certificate",
            "(obsOf certificate)",
            "shiftPc",
            "    (alignedCall : delta &&& 1 = 0)\n    (evenTarget : (callL.target symbols).getLsbD 0 = false)\n    (align : (-(placeBase p)).getLsbD 0 = false)\n",
            "theorem callOpcode : callL.instruction &&& 0xd000f800 = 0xd000f000 := by native_decide",
            "ThumbCall.callHalfwords delta",
            (
                "callOpcode",
                "outside align evenTarget alignedCall reaches atEntry entry.itClear (by native_decide) (by native_decide) (by native_decide) (by native_decide)",
                "align wordsL wordsR canonical",
            ),
        ),
    };
    let register_count = if isa == Isa::Thumb { 15 } else { 32 };
    let (vector_observation, finish) = if isa == Isa::AArch64 {
        (
            " ∧ l.vregs = r.vregs ∧ l.fpsr = r.fpsr",
            r#"  have observedL := AArch64Call.terminalPreservesVector wordsL
    (by native_decide) outside alignedCall reaches runL
  have sameSize : canonicalL.words.size = canonicalR.words.size := by native_decide
  rw [sameSize] at outside reaches runR
  have observedR := AArch64Call.terminalPreservesVector wordsR
    (by native_decide) outside alignedCall reaches runR
  exact ⟨result, observedL.1.trans observedR.1.symm, observedL.2.trans observedR.2.symm⟩"#,
        )
    } else {
        ("", "  exact result")
    };
    let (word_proof, terminal_args, prefix_args) = args;
    Ok(format!(
        r#"{prefix}
theorem callSites : callL = callR := by native_decide
theorem callOffset : callL.offset = sectionOffset + canonicalL.{unit}.size * {unit_bytes} := by native_decide
{opcode}

def CallObservations : Prop :=
    (List.range {register_count}).all (fun n => certificate.outs.any (fun r => r.val == n)) = true ∧
      certificate.zone = 0 ∧ certificate.entryZone = 0 ∧ certificate.entryMemR = 0
theorem call_observations : CallObservations := by
  unfold CallObservations
  first | native_decide | fail "external call observations require all general registers and zero memory zones"

theorem deployed_equiv (p : Nat) (mL mR : {addr} → NoCompiler.Machine.Byte)
    (symbols : Nat → Nat → {addr}) (delta : BitVec {displacement})
    (loadedL : {binding}.Holds originalSection callL p symbols mL)
    (loadedR : {binding}.Holds patchedSection callR p symbols mR)
{premise}    (reaches : {binding}.callAddress (placeBase p) canonicalL.{unit}.size{bias} + delta.signExtend {addr_width} =
      callL.target symbols)
    (outside : ¬ ({binding}.callDomain (placeBase p) canonicalL.{unit}.size).mem (callL.target symbols)) :
    FileMatches ∧ CallObservations ∧ InMem bytesL p mL ∧ InMem bytesR p mR ∧
    InMem ({bytes} callL.offset ⟨0, {field}⟩) p mL ∧
    InMem ({bytes} callL.offset ⟨0, {field}⟩) p mR ∧
    (∀ (s l r : {state}), s.pc = placeBase p →
      RelEntry domainL domainR {zone}({shift} (-(placeBase p)) s) →
      {pre} ({shift} (-(placeBase p)) s) →
      Run {profile}({binding}.callImage (placeBase p) canonicalL.{unit} delta)
        ({binding}.callDomain (placeBase p) canonicalL.{unit}.size) s l →
      Run {profile}({binding}.callImage (placeBase p) canonicalR.{unit} delta)
        ({binding}.callDomain (placeBase p) canonicalL.{unit}.size) s r →
      {obs}.Eq s l r{vector_observation}) := by
  have pc : BitVec.ofNat {addr_width} (p + callL.offset) =
      {binding}.callAddress (placeBase p) canonicalL.{unit}.size := by
    rw [callOffset, ← Nat.add_assoc, BitVec.ofNat_add]
    rfl
  rw [← callSites] at loadedR
  obtain ⟨inL, callInL⟩ := {binding}.inMemThroughCall boundL loadedL {word_proof} (pc ▸ reaches)
  obtain ⟨inR, callInR⟩ := {binding}.inMemThroughCall boundR loadedR {word_proof} (pc ▸ reaches)
  refine ⟨in_place, call_observations, inL, inR, callInL, callInR, ?_⟩
  intro s l r atEntry entry pre runL runR
  have result := {binding}.placedTerminal (by native_decide) (by native_decide) {terminal_args}
    (fun u v => placed {profile}(placeBase p) {prefix_args} s u v atEntry entry pre) runL runR
{finish}

end ObjectProof
"#
    ))
}

fn terminal_data_proof(
    isa: Isa,
    code_l: &[u8],
    code_r: &[u8],
    cert: Option<&Path>,
    has_hand: bool,
) -> Result<String, String> {
    let generated = canonical_certificate_proof(isa, code_l, code_r, cert, has_hand, false)?;
    let (prefix, _) = generated
        .split_once("\ntheorem deployed_equiv")
        .ok_or("missing terminal data prefix proof")?;
    if isa == Isa::Thumb {
        return Ok(format!(
            r#"{prefix}
theorem dataSites : dataL = dataR := by native_decide
theorem dataOffset : dataL.offset = sectionOffset + canonicalL.halfwords.size * 2 := by native_decide

def dataBytes (symbols : Nat → Nat → Addr32) : CodeBytes :=
  thumbBytes dataL.offset ⟨0, NoCompiler.Deployment.Link.ThumbData.halfwords dataL.dest (dataL.target symbols)⟩

theorem deployed_equiv (p : Nat) (mL mR : Addr32 → NoCompiler.Machine.Byte)
    (symbols : Nat → Nat → Addr32)
    (loadedL : ThumbData.Holds originalSection dataL p symbols mL)
    (loadedR : ThumbData.Holds patchedSection dataR p symbols mR)
    (align : (-(placeBase p)).getLsbD 0 = false) :
    FileMatches ∧ InMem bytesL p mL ∧ InMem bytesR p mR ∧
    InMem (dataBytes symbols) p mL ∧ InMem (dataBytes symbols) p mR ∧
    (∀ (s l r : NoCompiler.ISA.Armv7EM.State), s.pc = placeBase p →
      RelEntry domainL domainR (obsOf certificate).zone (shiftPc (-(placeBase p)) s) →
      Pre .withDsp certificate (shiftPc (-(placeBase p)) s) →
      Run .withDsp (ThumbData.dataImage (placeBase p) canonicalL.halfwords dataL.dest (dataL.target symbols))
        (ThumbData.dataDomain (placeBase p) canonicalL.halfwords.size) s l →
      Run .withDsp (ThumbData.dataImage (placeBase p) canonicalR.halfwords dataL.dest (dataL.target symbols))
        (ThumbData.dataDomain (placeBase p) canonicalL.halfwords.size) s r →
      (obsOf certificate).Eq s l r) := by
  rw [← dataSites] at loadedR
  obtain ⟨inL, dataInL⟩ := ThumbData.inMemThroughData boundL loadedL
  obtain ⟨inR, dataInR⟩ := ThumbData.inMemThroughData boundR loadedR
  refine ⟨in_place, inL, inR, dataInL, dataInR, ?_⟩
  intro s l r atEntry entry pre runL runR
  exact ThumbData.placedTerminal (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    align atEntry entry.itClear (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (fun u v => placed .withDsp (placeBase p) align wordsL wordsR canonical s u v atEntry entry pre) runL runR

end ObjectProof
"#
        ));
    }
    let (
        binding,
        state,
        pre,
        obs,
        shift,
        width,
        opcodes,
        words,
        assumptions,
        reaches,
        image_args,
        placed_args,
        prefix_args,
    ) = match isa {
        Isa::AArch64 => (
            "AArch64DataPair",
            "Arm64.State",
            "Pre certificate",
            "(obsOf certificate)",
            "shiftPc",
            21,
            "theorem highOpcode : dataL.high &&& 0x9f00001f#32 = 0x90000000#32 ||| dataL.dest.setWidth 32 := by native_decide\n\
                 theorem lowOpcode : dataL.low &&& 0xffc003ff#32 = 0x91000000#32 ||| dataL.dest.setWidth 32 ||| (dataL.dest.setWidth 32 <<< 5) := by native_decide",
            "AArch64DataPair.dataWords dataL.dest disp ((dataL.target symbols).extractLsb' 0 12)",
            "",
            "(dataL.target symbols >>> 12) - (AArch64DataPair.dataAddress (placeBase p) canonicalL.words.size >>> 12) = disp.signExtend 64",
            "dataL.dest disp (dataL.target symbols)",
            "reaches",
            "wordsL wordsR canonical",
        ),
        Isa::Rv64 => (
            "RV64DataPair",
            "State",
            "certificate.Pre",
            "certificate.obs",
            "Mixed.shiftPc",
            32,
            "theorem highOpcode : dataL.high &&& 0xfff#32 = 0x17#32 ||| (dataL.dest.setWidth 32 <<< 7) := by native_decide\n\
                 theorem lowOpcode : dataL.low &&& 0xfffff#32 = 0x13#32 ||| (dataL.dest.setWidth 32 <<< 7) ||| (dataL.dest.setWidth 32 <<< 15) := by native_decide",
            "RV64DataPair.dataWords dataL.dest disp",
            "    (range : disp.slt 0x7ffff800#32) (align : aligned (-(placeBase p)) 4)\n",
            "RV64DataPair.dataAddress (placeBase p) canonicalL.words.size + disp.signExtend 64 = dataL.target symbols",
            "dataL.dest disp",
            "range reaches",
            "align wordsL wordsR canonical",
        ),
        Isa::Thumb => unreachable!("Thumb terminal data is unsupported"),
    };
    Ok(format!(
        r#"{prefix}
theorem dataSites : dataL = dataR := by native_decide
theorem dataOffset : dataL.offset = sectionOffset + canonicalL.words.size * 4 := by native_decide
{opcodes}

def dataBytes (symbols : Nat → Nat → Word) (disp : BitVec {width}) : CodeBytes :=
  rvBytes dataL.offset ⟨0, {words}⟩

theorem deployed_equiv (p : Nat) (mL mR : Word → NoCompiler.Machine.Byte)
    (symbols : Nat → Nat → Word) (disp : BitVec {width})
    (loadedL : {binding}.Holds originalSection dataL p symbols mL)
    (loadedR : {binding}.Holds patchedSection dataR p symbols mR)
{assumptions}    (reaches : {reaches}) :
    FileMatches ∧ InMem bytesL p mL ∧ InMem bytesR p mR ∧
    InMem (dataBytes symbols disp) p mL ∧ InMem (dataBytes symbols disp) p mR ∧
    (∀ (s l r : {state}), s.pc = placeBase p →
      RelEntry domainL domainR ({shift} (-(placeBase p)) s) →
      {pre} ({shift} (-(placeBase p)) s) →
      Run ({binding}.dataImage (placeBase p) canonicalL.words {image_args})
        ({binding}.dataDomain (placeBase p) canonicalL.words.size) s l →
      Run ({binding}.dataImage (placeBase p) canonicalR.words {image_args})
        ({binding}.dataDomain (placeBase p) canonicalL.words.size) s r →
      {obs}.Eq s l r) := by
  have pc : BitVec.ofNat 64 (p + dataL.offset) =
      {binding}.dataAddress (placeBase p) canonicalL.words.size := by
    rw [dataOffset, ← Nat.add_assoc, BitVec.ofNat_add]
    rfl
  rw [← dataSites] at loadedR
  obtain ⟨inL, dataInL⟩ := {binding}.inMemThroughData boundL loadedL highOpcode lowOpcode (pc ▸ reaches)
  obtain ⟨inR, dataInR⟩ := {binding}.inMemThroughData boundR loadedR highOpcode lowOpcode (pc ▸ reaches)
  refine ⟨in_place, inL, inR, dataInL, dataInR, ?_⟩
  intro s l r atEntry entry pre runL runR
  exact {binding}.placedTerminal (by native_decide) (by native_decide) (by native_decide)
    {placed_args} atEntry (by native_decide) (by native_decide)
    (fun u v => placed (placeBase p) {prefix_args} s u v atEntry entry pre) runL runR

end ObjectProof
"#
    ))
}

const RVC_BLOCK_IMPORTS: &str = "import NoCompiler.Deployment.Binding.RV64MixedLeaf\n";

fn rvc_block_proof(code_l: &[u8], code_r: &[u8]) -> String {
    let left = words(code_l, 1);
    let right = words(code_r, 1);
    let body = |code: &[u8]| {
        if code.ends_with(&[0x82, 0x80]) {
            Some(code.len() - 2)
        } else if code.ends_with(&[0x67, 0x80, 0, 0]) {
            Some(code.len() - 4)
        } else {
            None
        }
    };
    let (block_l, block_r, tail, pre, proof) =
        if let (Some(length_l), Some(length_r)) = (body(code_l), body(code_r)) {
            (
                format!("leftBytes.extract 0 {length_l}"),
                format!("rightBytes.extract 0 {length_r}"),
                r#"
theorem keepL : preservesLink blockL = true := by native_decide
theorem keepR : preservesLink blockR = true := by native_decide
theorem tailL : RV64MixedLeaf.checkedTail blockL leftBytes = true := by native_decide
theorem tailR : RV64MixedLeaf.checkedTail blockR rightBytes = true := by native_decide
"#,
                r#"
      ¬ RV64Placement.inside (placeBase p) leftBytes (RV64MixedLeaf.returnPc s) →
      ¬ RV64Placement.inside (placeBase p) rightBytes (RV64MixedLeaf.returnPc s) →"#,
                r#"RV64MixedLeaf.placed (placeBase p) align alignNeg fitsL fitsR
      safeL safeR planL planR effects keepL keepR tailL tailR"#,
            )
        } else {
            (
                "leftBytes".into(),
                "rightBytes".into(),
                "",
                "",
                "placed (placeBase p) align alignNeg fitsL fitsR safeL safeR planL planR effects",
            )
        };
    format!(
        r#"
open NoCompiler.ISA.RV64.Mixed
open NoCompiler.Deployment.Binding.RV64MixedBlock

def leftBytes : Array Byte := #[{left}]
def rightBytes : Array Byte := #[{right}]
def blockL : Array Byte := {block_l}
def blockR : Array Byte := {block_r}
def bytesL : CodeBytes := rvcBytes sectionOffset ⟨0, leftBytes⟩
def bytesR : CodeBytes := rvcBytes sectionOffset ⟨0, rightBytes⟩
theorem boundL : Relocatable.check originalSection sectionOffset bytesL.bytes = true := by native_decide
theorem boundR : Relocatable.check patchedSection sectionOffset bytesR.bytes = true := by native_decide
theorem planL : checked blockL = true := by native_decide
theorem planR : checked blockR = true := by native_decide
theorem safeL : RV64Placement.positionIndependent blockL = true := by native_decide
theorem safeR : RV64Placement.positionIndependent blockR = true := by native_decide
theorem effects : equalEffects blockL blockR = true := by native_decide
{tail}
def placeBase (p : Nat) : Word := BitVec.ofNat 64 (p + sectionOffset)

theorem deployed_equiv (p : Nat) (mL mR : Word → Byte)
    (loadedL : Relocatable.Holds originalSection p mL)
    (loadedR : Relocatable.Holds patchedSection p mR)
    (align : aligned (placeBase p) 2) (alignNeg : aligned (-(placeBase p)) 2)
    (fitsL : (placeBase p).toNat + leftBytes.size ≤ 2^64)
    (fitsR : (placeBase p).toNat + rightBytes.size ≤ 2^64) :
    FileMatches ∧ InMem bytesL p mL ∧ InMem bytesR p mR ∧
    (∀ s l r : State, s.integer.pc = placeBase p → s.integer.exit = none →{pre}
      RunAt (placeBase p) leftBytes s l → RunAt (placeBase p) rightBytes s r →
      Equivalent l r) :=
  ⟨in_place, Relocatable.inMem boundL loadedL, Relocatable.inMem boundR loadedR,
    {proof}⟩

end ObjectProof
"#
    )
}

fn unchanged_proof(isa: Isa, code: &[u8]) -> String {
    let (image, left_check, holds_type, running) = match isa {
        Isa::Thumb => (
            format!(
                "def at (p : Nat) : NoCompiler.ISA.Armv7EM.Code := ⟨BitVec.ofNat 32 (p + sectionOffset), #[{}]⟩",
                words(code, 2)
            ),
            "thumbBytes sectionOffset (at 0)",
            "BitVec 32 → Byte",
            "NoCompiler.Core.Run (NoCompiler.ISA.Armv7EM.Step .withDsp (at p) .top) (NoCompiler.ISA.Armv7EM.InD [( (at p).base, WINDOW_SIZE)]) s t",
        ),
        Isa::AArch64 => (
            format!(
                "def at (p : Nat) : Code := ⟨BitVec.ofNat 64 (p + sectionOffset), #[{}]⟩",
                words(code, 4)
            ),
            "rvBytes sectionOffset (at 0)",
            "BitVec 64 → Byte",
            "NoCompiler.Core.Run (NoCompiler.ISA.AArch64.Step (at p) .top) (NoCompiler.ISA.AArch64.InD [( (at p).base, WINDOW_SIZE)]) s t",
        ),
        Isa::Rv64 => (
            format!(
                "def at (p : Nat) : NoCompiler.ISA.RV64.Mixed.Image := ⟨BitVec.ofNat 64 (p + sectionOffset), #[{}]⟩",
                words(code, 1)
            ),
            "rvcBytes sectionOffset (at 0)",
            "BitVec 64 → Byte",
            "NoCompiler.Core.Run (NoCompiler.ISA.RV64.Mixed.Step (at p) .top) (fun s => NoCompiler.Machine.Dom.mem [((at p).base, WINDOW_SIZE)] s.integer.pc) s t",
        ),
    };
    // Use an identifier other than Lean's 'at' tactic keyword.
    let image = image.replacen("def at ", "def placedCode ", 1);
    let check = left_check.replace("at 0", "placedCode 0");
    let run = running.replace("at p", "placedCode p");
    format!(
        r#"
{image}
def codeBytes : CodeBytes := {check}

theorem boundL : check originalSection sectionOffset codeBytes.bytes = true := by native_decide
theorem boundR : check patchedSection sectionOffset codeBytes.bytes = true := by native_decide

theorem deployed_equiv (p : Nat) (mL mR : {holds_type})
    (loadedL : Holds originalSection p mL) (loadedR : Holds patchedSection p mR) :
    FileMatches ∧
    InMem codeBytes p mL ∧ InMem codeBytes p mR ∧
    (∀ s t, ({run}) ↔ ({run})) :=
  ⟨in_place, Relocatable.inMem boundL loadedL, Relocatable.inMem boundR loadedR, fun _ _ => Iff.rfl⟩

end ObjectProof
"#
    )
}

impl ObjectProof {
    fn prove(self) -> Result<(), String> {
        let selected = selector(&self.original).ok_or("invalid original object selector")?;
        let original = read(selected.file)?;
        let left = locate(&original, &selected)?;
        if self.lemmas.is_some() && (left.object.isa != Isa::Thumb || self.cert.is_none()) {
            return Err("--lemmas on relocatable objects requires Thumb and --cert".into());
        }
        let size = self
            .size
            .unwrap_or_else(|| left.function.bytes.len().saturating_sub(self.offset));
        if size == 0 {
            return Err("object proof range must contain code".into());
        }
        if self
            .offset
            .checked_add(size)
            .is_none_or(|end| end > left.function.bytes.len())
        {
            return Err("object proof range extends beyond the selected function".into());
        }
        let edit = self.offset..self.offset + size;
        let domain = if self.function_scope {
            0..left.function.bytes.len()
        } else {
            edit.clone()
        };
        // The writable window stays narrow even when the code domain expands.
        // Check both instruction streams, then let the whole-function checker
        // follow the prefix, all interior edges and the continuation.
        let validate = |side: &Located<'_>| {
            if self.function_scope {
                side.object
                    .instruction_starts(&side.function, edit.clone())?;
            }
            window::check(side, domain.clone())
        };
        validate(&left)?;
        let terminal = left
            .object
            .terminal_call(&left.function, domain.start, domain.len())?;
        let data = if terminal.is_none() {
            left.object
                .terminal_data(&left.function, domain.start, domain.len())?
        } else {
            None
        };
        if self.function_scope
            && (terminal.is_some()
                || data.is_some()
                || (left.object.isa == Isa::Rv64 && left.object.flags & 1 != 0))
        {
            return Err(
                "function replay requires a canonical leaf without terminal relocation".into(),
            );
        }
        let branches = if terminal.is_some() || data.is_some() {
            Vec::new()
        } else {
            left.object
                .local_branches(&left.function, domain.start, domain.len())?
        };
        let local = !branches.is_empty();
        let isa = left.object.isa;
        let base = left.member_offset + left.function.file.start;
        let code_region = base + domain.start..base + domain.end;
        let begin = base + self.offset;
        let window = begin..begin + size;
        let mut patched = original.clone();
        if let Some(path) = &self.patched {
            let code = padded(
                read_candidate(&self.candidate, &selected, isa, left.object.flags)?,
                size,
                isa,
                left.object.flags,
            )?;
            patched[window.clone()].copy_from_slice(&code);
            if path.exists() {
                return Err(format!("output already exists: {}", path.display()));
            }
        } else {
            let candidate =
                selector(&self.candidate).ok_or("a source candidate requires --patched")?;
            patched = read(candidate.file)?;
            let right = locate(&patched, &candidate)?;
            if terminal.is_none() && data.is_none() {
                right
                    .object
                    .local_branches(&right.function, domain.start, domain.len())?;
            }
            if right.object.isa != isa
                || right.member_offset != left.member_offset
                || right.function.section != left.function.section
                || right.function.offset != left.function.offset
                || right.function.file != left.function.file
            {
                return Err("in-place object or archive layout differs".into());
            }
        }
        if patched.len() != original.len()
            || original[..window.start] != patched[..window.start]
            || original[window.end..] != patched[window.end..]
        {
            return Err("files differ outside the selected region".into());
        }
        validate(&locate(&patched, &selected)?)?;
        let mut old_code = original[code_region.clone()].to_vec();
        let mut new_code = patched[code_region.clone()].to_vec();
        for branch in &branches {
            branch.normalize(&mut old_code)?;
            branch.normalize(&mut new_code)?;
        }
        let (old_code, new_code) = (old_code.as_slice(), new_code.as_slice());
        let canonical_supported = isa == Isa::Thumb
            || ((isa == Isa::AArch64 || (isa == Isa::Rv64 && left.object.flags & 1 == 0))
                && (left.function.offset + domain.start as u64) % 4 == 0
                && domain.len() % 4 == 0);
        let mut canonical = self.cert.is_some();
        let mut mixed_block = false;
        let semantic = if let Some(raw) = terminal {
            if !new_code.ends_with(raw) {
                return Err("patch changes the terminal call relocation field".into());
            }
            canonical = true;
            let prefix = size - raw.len();
            terminal_call_proof(
                isa,
                &old_code[..prefix],
                &new_code[..prefix],
                self.cert.as_deref(),
                self.lemmas.is_some(),
            )?
        } else if let Some(raw) = data {
            if !new_code.ends_with(raw) {
                return Err("patch changes the terminal data relocation fields".into());
            }
            canonical = true;
            let prefix = size - raw.len();
            terminal_data_proof(
                isa,
                &old_code[..prefix],
                &new_code[..prefix],
                self.cert.as_deref(),
                self.lemmas.is_some(),
            )?
        } else if let Some(cert) = self.cert.as_deref() {
            if !canonical_supported {
                return Err(
                    "--cert on objects requires Thumb or word-aligned AArch64/ordinary RV64 code"
                        .into(),
                );
            }
            canonical_certificate_proof(
                isa,
                old_code,
                new_code,
                Some(cert),
                self.lemmas.is_some(),
                self.function_scope,
            )?
        } else if local && canonical_supported {
            canonical = true;
            canonical_certificate_proof(
                isa,
                old_code,
                new_code,
                None,
                self.lemmas.is_some(),
                self.function_scope,
            )?
        } else if local {
            if isa != Isa::Rv64 || left.object.flags & 1 == 0 {
                return Err("unsupported instruction alignment for a local relocation".into());
            }
            mixed_block = true;
            rvc_block_proof(old_code, new_code)
        } else if old_code == new_code && !self.function_scope {
            unchanged_proof(isa, old_code)
        } else if canonical_supported {
            canonical = true;
            canonical_certificate_proof(
                isa,
                old_code,
                new_code,
                None,
                self.lemmas.is_some(),
                self.function_scope,
            )?
        } else if isa == Isa::Rv64 && left.object.flags & 1 != 0 {
            mixed_block = true;
            rvc_block_proof(old_code, new_code)
        } else {
            return Err("no placement-independent semantic derivation for this replacement".into());
        };
        let member_end = if left.member.is_some() {
            let archive = nocompiler_format::archive::open(&original).map_err(|e| e.to_string())?;
            let part = archive
                .members
                .iter()
                .find(|m| m.offset as usize == left.member_offset)
                .ok_or("archive member disappeared")?;
            left.member_offset + part.data().len()
        } else {
            original.len()
        };
        let member_range = left.member_offset..member_end;
        let mut module = bind_object(
            &original,
            &patched,
            &member_range,
            &window,
            &code_region,
            isa,
            (
                left.function.section,
                left.function.offset + domain.start as u64,
                if terminal.is_some() {
                    RelocationBinding::TerminalCall
                } else if data.is_some() {
                    RelocationBinding::TerminalData
                } else if local {
                    RelocationBinding::LocalBranch
                } else {
                    RelocationBinding::Plain
                },
            ),
        );
        if canonical {
            module.insert_str(
                0,
                match isa {
                    Isa::AArch64 => AARCH64_CERT_IMPORTS,
                    Isa::Rv64 => RV64_CERT_IMPORTS,
                    Isa::Thumb => THUMB_CERT_IMPORTS,
                },
            );
        }
        if mixed_block {
            module.insert_str(0, RVC_BLOCK_IMPORTS);
        }
        let mut semantic = semantic.replace("WINDOW_SIZE", &domain.len().to_string());
        if local {
            for (section, rules) in [("originalSection", "localL"), ("patchedSection", "localR")] {
                for binding in ["check", "Holds"] {
                    semantic = semantic.replace(
                        &format!("Relocatable.{binding} {section}"),
                        &format!("LocalBranch.{binding} {section} {rules}"),
                    );
                }
            }
            semantic = semantic.replace("Relocatable.inMem", "LocalBranch.inMem");
        }
        let statement = semantic
            .split_once("\ntheorem deployed_equiv")
            .and_then(|(_, after)| {
                after
                    .split_once(" :=")
                    .map(|(statement, _)| statement.trim())
            })
            .ok_or("missing generated object theorem statement")?;
        let decide = nocompiler_proof::axioms::decide_tactic();
        module = module.replace("native_decide", decide);
        let semantic_for_mode = semantic.replace("native_decide", decide);
        if let Some(file) = self.lemmas.as_deref() {
            use crate::checker::general::{goals_head_in, load_goals_from};

            let tmp = nocompiler_proof::lean_runtime::workspace("nocompiler-object-goals-", None)
                .map_err(|e| e.to_string())?;
            let goals = load_goals_from(file, nocompiler_proof::axioms::kernel_only(), tmp.path())?;
            if goals.is_empty() || goals.iter().any(|goal| !goal.proof.proved()) {
                return Err(
                    "the object proof requires at least one proved goal in --lemmas".into(),
                );
            }
            module.insert_str(0, "import NoCompiler.ISA.Armv7EM.Rel.Hand\n");
            module.push_str("\nopen NoCompiler.Rel\n");
            module = goals_head_in(&module, &goals, "ObjectProof")?;
        }
        module.push_str(&semantic_for_mode);
        if let Some(dir) = &self.keep {
            fs::create_dir_all(dir).map_err(|e| e.to_string())?;
            write_new(&dir.join("ObjectProof.lean"), module.as_bytes())?;
        }
        let lean_dir = self
            .lean_dir
            .unwrap_or_else(nocompiler_proof::lean_dir::default_lean_dir);
        let memory = crate::equivalence::env_or("REL_MEM", "4G");
        let wall = crate::equivalence::env_or("REL_TIMEOUT", "3600")
            .parse()
            .unwrap_or(3600);
        let deadline = (wall != 0).then_some(wall);
        let limits = nocompiler_proof::lean_runtime::Limits {
            wall_secs: deadline,
            scope_secs: deadline,
            memory: Some(&memory),
            ..Default::default()
        };
        let axioms = nocompiler_proof::axioms::run_lean_with_limits(
            &lean_dir,
            &module,
            "ObjectProof.deployed_equiv",
            limits,
        )?;
        if let Some(path) = &self.patched {
            write_new(path, &patched)?;
        }
        let contextual = self.function_scope && canonical && original != patched;
        println!(
            "{}",
            json!({
                "status": if original == patched { "unchanged" } else if terminal.is_some() { "proved-boundary" } else if contextual { "function-proved" } else { "region-proved" },
                "optimization_verified": false,
                "scope": if terminal.is_some() { "relocatable-call-boundary" } else if contextual { "relocatable-function" } else { "relocatable-region" },
                "isa": format!("{isa:?}"),
                "member": left.member, "function": selected.function, "offset": self.offset, "size": size,
                "resolved_local_relocations": branches.len(),
                "terminal_call_relocation": terminal.is_some(),
                "terminal_data_relocation": data.is_some(),
                "mode": if nocompiler_proof::axioms::kernel_only() { "kernel" } else { "native" },
                "redistribution_verified": false,
                "checker": if canonical { "relational-path" } else if mixed_block { "relational-mixed-block" }
                    else { "reflexive" },
                "total_function_equivalence": false,
                "entry_and_live_out_verified": contextual,
                "original_run_implies_candidate_run": false,
                "proof_domain": [domain.start,domain.end],
                "covers_whole_function": domain.start == 0 && domain.end == left.function.bytes.len(),
                "theorem": "ObjectProof.deployed_equiv", "theorem_statement": statement, "axioms": axioms,
                "sha256": format!("{:x}", Sha256::digest(&patched)),
            })
        );
        Ok(())
    }

    pub fn run(self) -> ExitCode {
        match self.prove() {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("equiv prove: {error}");
                ExitCode::from(1)
            }
        }
    }
}
