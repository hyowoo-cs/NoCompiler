//! Bind an audited Thumb function refinement to a pair of static link images.
//! The caller pins the module digest from a trusted build. Importing arbitrary
//! Lean modules is unsafe even when their theorems pass an axiom audit.
use nocompiler_format::relocatable;
use nocompiler_proof::{axioms, lean_dir};
use sha2::{Digest, Sha256};
use std::{fmt::Write, fs, path::Path};

pub struct Link<'a> {
    pub object: &'a Path,
    pub member: Option<&'a str>,
    pub function: &'a str,
    pub image: &'a Path,
    pub entry: u32,
}

/// Identity of the exact bytes snapshotted for Lean. Member and symbol
/// selection use the Rust parser, while Lean checks the selected ranges.
#[derive(Debug, serde::Serialize)]
pub struct BoundImage {
    pub object_sha256: String,
    pub member: Option<String>,
    pub function: String,
    pub section: usize,
    pub offset: u64,
    pub length: usize,
    pub image_sha256: String,
    pub link_entry: u32,
}

/// Audit record, not an authorization to import a module or skip verification.
#[derive(Debug, serde::Serialize)]
pub struct LinkReport {
    pub theorem: &'static str,
    pub property: &'static str,
    pub load_bias: &'static str,
    pub dynamic_relocations_verified: bool,
    pub redistribution_verified: bool,
    pub module_sha256: String,
    pub left: BoundImage,
    pub right: BoundImage,
    pub axioms: Vec<String>,
}

/// Recheck object bytes and executable segments without rerunning the
/// relational checker. Returns a serializable report after audit.
pub fn thumb_refinement(
    proof: &Path,
    trusted_sha256: &str,
    left: Link<'_>,
    right: Link<'_>,
) -> Result<LinkReport, String> {
    let io = |e: std::io::Error| e.to_string();
    let tmp = tempfile::tempdir().map_err(io)?;
    let compiled = fs::read(proof).map_err(io)?;
    if format!("{:x}", Sha256::digest(&compiled)) != trusted_sha256 {
        return Err("unexpected Stage2 module digest".into());
    }
    fs::write(tmp.path().join("Stage2.olean"), compiled).map_err(io)?;
    let mut module = String::from(
        "import Stage2\nimport NoCompiler.ISA.Armv7EM.Rel.Memory\nimport NoCompiler.Deployment.Binding.ThumbFramed\nimport NoCompiler.Deployment.Binding.ThumbObject\nimport NoCompiler.Deployment.ELF.FilePath\n\
        open NoCompiler NoCompiler.Deployment.Binding NoCompiler.Deployment.Binding.ThumbCanonical NoCompiler.ISA.Armv7EM RelCheck\n\
        set_option maxRecDepth 200000\nset_option maxHeartbeats 0\n",
    );
    let mut bind = |side: &str, link: Link<'_>| -> Result<BoundImage, String> {
        let path = tmp.path().join(format!("object{side}"));
        let bytes = fs::read(link.object).map_err(io)?;
        fs::write(&path, &bytes).map_err(io)?;
        let found = relocatable::locate(&bytes, link.member, link.function)?;
        let std::ops::Range { start, end } = found.member_range();
        let f = found.function;
        if !f.relocations.is_empty() {
            return Err("unresolved object relocation".into());
        }
        let off = f.offset;
        let index = f.section;
        let len = f.bytes.len();
        let elf = tmp.path().join(format!("image{side}"));
        let image = fs::read(link.image).map_err(io)?;
        fs::write(&elf, &image).map_err(io)?;
        let entry = link.entry;
        writeln!(
            module,
            r#"
def offset{side} : Nat := {off}
def member{side} := (elf_file {path:?}).extract {start} {end}
def sec{side} := (ThumbObject.parse member{side} {index}).getD ⟨#[], []⟩
def matches{side} : Prop :=
  ThumbObject.parse member{side} {index} = some sec{side} ∧
  ThumbObject.check sec{side} {off} (thumbBytes {off} code{side}).bytes = true ∧
  code{side}.halfwords.size * 2 = {len} ∧ code{side}.base = e{side} ∧
  D{side} = [(e{side}, {len})]
theorem bound{side} : matches{side} := by unfold matches{side}; native_decide
theorem loaded{side} (p : Nat) (m : Addr32 → Machine.Byte)
    (placed : ThumbObject.Holds sec{side} p m)
    : (⟨BitVec.ofNat 32 (p + {off}), code{side}.halfwords⟩ : ISA.Armv7EM.Code).Loaded m :=
  ThumbObject.loaded bound{side}.1 bound{side}.2.1 placed rfl

def addr{side} : Nat := {entry}
def base{side} (lb : Nat) := BitVec.ofNat 32 (lb + addr{side})
def linked{side} (lb : Nat) : ISA.Armv7EM.Code :=
  ⟨e{side} + base{side} lb, code{side}.halfwords⟩
def image{side} := Deployment.ELF.Image.parse (elf_file {elf:?})
theorem link{side} :
    (image{side}.any fun img => thumbBind img {entry} (linked{side} 0)) = true := by native_decide
theorem executable{side} (lb : Nat) (even : (base{side} lb).getLsbD 0 = false)
    (img : Deployment.ELF.Image.Image) (m : Addr32 → Machine.Byte)
    (parsed : image{side} = some img) (holds : Holds img lb m) : (linked{side} lb).Loaded m := by
  have h := link{side}
  rw [parsed] at h
  change thumbBind img {entry} (linked{side} 0) = true at h
  exact thumbBind_rebase h holds rfl
    (by simp [linked{side}, e{side}, base{side}, addr{side}])
    (by simpa only [linked{side}, e{side}, BitVec.zero_add] using even)
 "#
        )
        .unwrap();
        Ok(BoundImage {
            object_sha256: format!("{:x}", Sha256::digest(&bytes)),
            member: link.member.map(str::to_owned),
            function: link.function.to_owned(),
            section: index,
            offset: off,
            length: len,
            image_sha256: format!("{:x}", Sha256::digest(&image)),
            link_entry: entry,
        })
    };
    let left = bind("L", left)?;
    let right = bind("R", right)?;
    module.push_str(r#"
open ISA.Armv7EM.Rel ISA.Armv7EM.Typed
theorem archive_at_link :
    matchesL ∧ matchesR ∧
    (∀ p m, ThumbObject.Holds secL p m →
      (⟨BitVec.ofNat 32 (p + offsetL), codeL.halfwords⟩ : ISA.Armv7EM.Code).Loaded m) ∧
    (∀ p m, ThumbObject.Holds secR p m →
      (⟨BitVec.ofNat 32 (p + offsetR), codeR.halfwords⟩ : ISA.Armv7EM.Code).Loaded m) ∧
    (imageL.any fun img => thumbBind img addrL (linkedL 0)) = true ∧
    (imageR.any fun img => thumbBind img addrR (linkedR 0)) = true ∧
    ∀ imgL imgR (lbL lbR : Nat) (T : TokEnv32) (a : Logic.Val × TokFp32)
      (s : State) (m : Addr32 → Machine.Byte),
      imageL = some imgL → imageR = some imgR →
      Holds imgL lbL s.mem → Holds imgR lbR m →
      (baseL lbL).getLsbD 0 = false → (baseR lbR).getLsbD 0 = false →
      lbL + addrL + 2 * codeL.halfwords.size ≤ 2^32 →
      lbR + addrR + 2 * codeR.halfwords.size ≤ 2^32 →
      Entry DL eL s → Entry DR eR (s.setPc eR) →
      (Sig32.spec fnL.sig T).pre a s →
      Protected codeL ((Sig32.spec fnL.sig T).perm a s) →
      Protected codeR ((Sig32.spec fnR.sig T).perm a (s.setPc eR)) →
      Protected (linkedL lbL) ((Sig32.spec fnL.sig T).perm a s) →
      Protected (linkedR lbR) ((Sig32.spec fnR.sig T).perm a (s.setPc eR)) →
      ¬ (dom (linkedL lbL).base codeL.halfwords).mem (returnPc (s.reg Reg4.lr)) →
      ¬ (dom (linkedR lbR).base codeR.halfwords).mem (returnPc (s.reg Reg4.lr)) →
      CompatibleImages (linkedL lbL) (linkedR lbR) ((Sig32.spec fnR.sig T).perm a (s.setPc eR)) s.mem m →
      Core.TotalRefine (HwStep prof) (HwStep prof)
        (InD (dom (linkedL lbL).base codeL.halfwords)) (InD (dom (linkedR lbR).base codeR.halfwords))
        ((obsOf cert).onData s.mem m s)
        (shiftPc (baseL lbL) s) ((shiftPc (baseR lbR) (s.setPc eR)).setMem m) := by
  refine ⟨boundL, boundR, loadedL, loadedR, linkL, linkR, ?_⟩
  intro imgL imgR lbL lbR T a s m parsedL parsedR holdsL holdsR evenL evenR _fitsL _fitsR left right hp hl hr pl pr ol oright images
  have pair := placed_refinement T a s left right hp hl hr
    (baseL lbL) (baseR lbR) evenL evenR pl pr ol oright
  exact pair.2.2.2 m images (executableL lbL evenL imgL s.mem parsedL holdsL) (executableR lbR evenR imgR m parsedR holdsR)
"#);
    let theorem = "archive_at_link";
    let axioms = axioms::run_lean_with_imports(
        &lean_dir::default_lean_dir(),
        &module,
        theorem,
        Default::default(),
        Some(tmp.path()),
    )?;
    Ok(LinkReport {
        theorem,
        property: "conditional-hardware-total-refinement",
        load_bias: "independent-aligned-nonwrapping",
        dynamic_relocations_verified: false,
        redistribution_verified: false,
        module_sha256: trusted_sha256.to_owned(),
        left,
        right,
        axioms,
    })
}
