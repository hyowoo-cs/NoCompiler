//! Invoked by benchmarks/optimization/test_thumb_relinked.sh on a fresh Stage2.olean.
//! Reuse the checked entry, observations and frame at independent link addresses.
use nocompiler_format::{archive, relocatable};
use nocompiler_proof::{axioms, lean_dir};
use std::{env, fmt::Write, fs};

#[test]
#[ignore = "requires the two archives and freshly built framed proof from test_thumb_relinked.sh"]
fn reuse_framed_proof() {
    let function = env::var("REUSE_FUNCTION").unwrap();
    let member = env::var("REUSE_MEMBER").unwrap();
    let frame: usize = env::var("REUSE_FRAME").unwrap().parse().unwrap();
    let mut module = String::from(
        "import Stage2\nimport NoCompiler.ISA.Armv7EM.Rel.Memory\nimport NoCompiler.Deployment.Binding.ThumbFramed\nimport NoCompiler.Deployment.Binding.ThumbObject\nimport NoCompiler.Deployment.ELF.FilePath\n\
        open NoCompiler NoCompiler.Deployment.Binding NoCompiler.Deployment.Binding.ThumbCanonical NoCompiler.ISA.Armv7EM RelCheck\n\
        set_option maxRecDepth 200000\nset_option maxHeartbeats 0\n",
    );
    for side in ["L", "R"] {
        let path = fs::canonicalize(env::var(format!("REUSE_{side}")).unwrap()).unwrap();
        let bytes = fs::read(&path).unwrap();
        let archived = archive::is_archive(&bytes);
        let found =
            relocatable::locate(&bytes, archived.then_some(member.as_str()), &function).unwrap();
        let std::ops::Range { start, end } = found.member_range();
        let f = found.function;
        assert!(f.relocations.is_empty());
        let off = f.offset;
        let index = f.section;
        let len = f.bytes.len();
        let elf = fs::canonicalize(env::var(format!("REUSE_ELF_{side}")).unwrap()).unwrap();
        let entry: u32 = env::var(format!("REUSE_ENTRY_{side}"))
            .unwrap()
            .parse()
            .unwrap();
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
theorem checked{side} : checkedMovable code{side}.halfwords = true := by native_decide
"#
        )
        .unwrap();
    }
    writeln!(
        module,
        r#"
open ISA.Armv7EM.Rel ISA.Armv7EM.Typed
-- Keep the declared address and permissions but substitute the old text.
-- Require a parsed image and an explicit failed binding check.
theorem wrongCode :
    (imageR.any fun img => !thumbBind img addrR
      ⟨linkedR.base, codeL.halfwords⟩) = true := by native_decide

theorem archive_at_link :
    matchesL ∧ matchesR ∧
    (∀ p m, ThumbObject.Holds secL p m →
      (⟨BitVec.ofNat 32 (p + offsetL), codeL.halfwords⟩ : ISA.Armv7EM.Code).Loaded m) ∧
    (∀ p m, ThumbObject.Holds secR p m →
      (⟨BitVec.ofNat 32 (p + offsetR), codeR.halfwords⟩ : ISA.Armv7EM.Code).Loaded m) ∧
    (imageL.any fun img => thumbBind img addrL linkedL) = true ∧
    (imageR.any fun img => thumbBind img addrR linkedR) = true ∧
    (imageR.any fun img => !thumbBind img addrR ⟨linkedR.base, codeL.halfwords⟩) = true ∧
"#
    )
    .unwrap();
    if env::var_os("REUSE_TYPED").is_some() {
        module.push_str(r#"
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
  refine ⟨boundL, boundR, loadedL, loadedR, linkL, linkR, wrongCode, ?_⟩
  intro imgL imgR T a s m parsedL parsedR holdsL holdsR left right hp hl hr pl pr ol oright images
  have pair := placed_refinement T a s left right hp hl hr
    linkedL.base linkedR.base (by decide) (by decide) pl pr ol oright
  exact pair.2.2.2 m images (executableL imgL s.mem parsedL holdsL) (executableR imgR m parsedR holdsR)
"#);
    } else {
        writeln!(module,r#"
    ∀ imgL imgR (s a b : State) (P Q : Perm32) (m : Addr32 → Machine.Byte),
      imageL = some imgL → imageR = some imgR →
      Holds imgL 0 s.mem → Holds imgR 0 m →
      ∀ images : CompatibleImages linkedL linkedR Q s.mem m,
      Protected linkedL P → Protected linkedR Q →
      ISA.Armv7EM.Rel.Pre prof cert (s.setPc eL) →
      RelEntry DL DR (obsOf cert).zone (s.setPc eL) →
      RelEntry (dom linkedL.base linkedL.halfwords) (dom linkedR.base linkedR.halfwords)
        (obsOf cert).zone s →
      Core.Run (fun u v => callStep prof {frame} linkedL (returnPc (s.reg Reg4.lr)) u v ∧
        Step prof linkedL P u v) (InD (dom linkedL.base linkedL.halfwords)) (s.setPc linkedL.base) a →
      Core.Run (fun u v => callStep prof {frame} linkedR (returnPc (s.reg Reg4.lr)) u v ∧
        Step prof linkedR Q u v) (InD (dom linkedR.base linkedR.halfwords)) (s.setPc linkedR.base) b →
      Core.Run (HwStep prof) (InD (dom linkedL.base linkedL.halfwords)) (s.setPc linkedL.base) a ∧
      Core.Run (HwStep prof) (InD (dom linkedR.base linkedR.halfwords))
        ((s.setPc linkedR.base).setMem m) (images.overlay.apply b) ∧
      (obsOf cert).onData s.mem m s a (images.overlay.apply b) := by
  refine ⟨boundL, boundR, loadedL, loadedR, linkL, linkR, wrongCode, ?_⟩
  intro imgL imgR s a b P Q m parsedL parsedR holdsL holdsR images protectL protectR pre src dst l r
  refine ⟨loadedRun protectL (executableL imgL s.mem parsedL holdsL) (l.liftStep (fun h => h.2)),
          loadedRun protectR (executableR imgR m parsedR holdsR)
            (images.run (s := s.setPc linkedR.base) (r.liftStep (fun h => h.2))), images.observations ?_⟩
  exact placedCalls (prof := prof) (F := {frame}) (l := eL) (r := eR)
    (wl := codeL.halfwords) (wr := codeR.halfwords)
    (pre := ISA.Armv7EM.Rel.Pre prof cert) (obs := obsOf cert)
    RelCheck.partial_equiv checkedL checkedR linkedL.base linkedR.base
    (by decide) (by decide) (by decide) (by decide)
    s a b pre src dst (by decide) (by decide)
    (l.liftStep (fun h => h.1)) (r.liftStep (fun h => h.1))
"#
    )
    .unwrap();
    }
    axioms::run_lean(&lean_dir::default_lean_dir(), &module, "archive_at_link").unwrap();
}
