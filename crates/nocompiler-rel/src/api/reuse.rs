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

/// Recheck object bytes and executable segments without rerunning the
/// relational checker. Returns the accepted axioms of the linked theorem.
pub fn thumb_refinement(
    proof: &Path,
    trusted_sha256: &str,
    left: Link<'_>,
    right: Link<'_>,
) -> Result<Vec<String>, String> {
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
    for (side, link) in [("L", left), ("R", right)] {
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
        fs::copy(link.image, &elf).map_err(io)?;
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

def linked{side} : ISA.Armv7EM.Code := ⟨{entry}, code{side}.halfwords⟩
def addr{side} : Nat := {entry}
def image{side} := Deployment.ELF.Image.parse (elf_file {elf:?})
theorem link{side} :
    (image{side}.any fun img => thumbBind img {entry} linked{side}) = true := by native_decide
theorem executable{side} (img : Deployment.ELF.Image.Image) (m : Addr32 → Machine.Byte)
    (parsed : image{side} = some img) (holds : Holds img 0 m) : linked{side}.Loaded m := by
  have h := link{side}
  rw [parsed] at h
  exact (thumbBind_loaded (img := img) (L := {entry}) (c := linked{side}) h holds rfl).1
 "#
        )
        .unwrap();
    }
    module.push_str(r#"
open ISA.Armv7EM.Rel ISA.Armv7EM.Typed
theorem archive_at_link :
    matchesL ∧ matchesR ∧
    (∀ p m, ThumbObject.Holds secL p m →
      (⟨BitVec.ofNat 32 (p + offsetL), codeL.halfwords⟩ : ISA.Armv7EM.Code).Loaded m) ∧
    (∀ p m, ThumbObject.Holds secR p m →
      (⟨BitVec.ofNat 32 (p + offsetR), codeR.halfwords⟩ : ISA.Armv7EM.Code).Loaded m) ∧
    (imageL.any fun img => thumbBind img addrL linkedL) = true ∧
    (imageR.any fun img => thumbBind img addrR linkedR) = true ∧
    ∀ imgL imgR (T : TokEnv32) (a : Logic.Val × TokFp32)
      (s : State) (m : Addr32 → Machine.Byte),
      imageL = some imgL → imageR = some imgR →
      Holds imgL 0 s.mem → Holds imgR 0 m →
      Entry DL eL s → Entry DR eR (s.setPc eR) →
      (Sig32.spec fnL.sig T).pre a s →
      Protected codeL ((Sig32.spec fnL.sig T).perm a s) →
      Protected codeR ((Sig32.spec fnR.sig T).perm a (s.setPc eR)) →
      Protected linkedL ((Sig32.spec fnL.sig T).perm a s) →
      Protected linkedR ((Sig32.spec fnR.sig T).perm a (s.setPc eR)) →
      ¬ (dom linkedL.base codeL.halfwords).mem (returnPc (s.reg Reg4.lr)) →
      ¬ (dom linkedR.base codeR.halfwords).mem (returnPc (s.reg Reg4.lr)) →
      CompatibleImages linkedL linkedR ((Sig32.spec fnR.sig T).perm a (s.setPc eR)) s.mem m →
      Core.TotalRefine (HwStep prof) (HwStep prof)
        (InD (dom linkedL.base codeL.halfwords)) (InD (dom linkedR.base codeR.halfwords))
        ((obsOf cert).onData s.mem m s)
        (shiftPc linkedL.base s) ((shiftPc linkedR.base (s.setPc eR)).setMem m) := by
  refine ⟨boundL, boundR, loadedL, loadedR, linkL, linkR, ?_⟩
  intro imgL imgR T a s m parsedL parsedR holdsL holdsR left right hp hl hr pl pr ol oright images
  have pair := placed_refinement T a s left right hp hl hr
    linkedL.base linkedR.base (by decide) (by decide) pl pr ol oright
  exact pair.2.2.2 m images (executableL imgL s.mem parsedL holdsL) (executableR imgR m parsedR holdsR)
"#);
    axioms::run_lean_with_imports(
        &lean_dir::default_lean_dir(),
        &module,
        "archive_at_link",
        Default::default(),
        Some(tmp.path()),
    )
}
