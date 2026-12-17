//! Invoked by benchmarks/optimization/test_thumb_relinked.sh on a fresh Stage2.olean.
//! Reuse the checked entry, observations and frame on completed calls at new placements.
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
        "import Stage2\nimport NoCompiler.Deployment.Binding.ThumbFramed\nimport NoCompiler.Deployment.Binding.ThumbObject\nimport NoCompiler.Deployment.ELF.FilePath\n\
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
def image{side} := Deployment.ELF.Image.parse (elf_file {elf:?})
theorem link{side} :
    (image{side}.any fun img => thumbBind img {entry} linked{side}) = true := by native_decide
theorem executable{side} (img : Deployment.ELF.Image.Image) (m : Addr32 → Machine.Byte)
    (parsed : image{side} = some img) (holds : Holds img 0 m) : linked{side}.Loaded m := by
  have h := link{side}
  rw [parsed] at h
  exact (thumbBind_loaded (img := img) (L := {entry}) (c := linked{side}) h holds rfl).1
theorem checked{side} : checkedFrame code{side}.halfwords = true := by native_decide
"#
        )
        .unwrap();
    }
    writeln!(
        module,
        r#"
def calls := placedCalls (prof := prof) (F := {frame}) (l := eL) (r := eR)
  (wl := codeL.halfwords) (wr := codeR.halfwords)
  (pre := ISA.Armv7EM.Rel.Pre prof cert) (obs := ISA.Armv7EM.Rel.obsOf cert)
  RelCheck.partial_equiv checkedL checkedR
def bundle := And.intro (And.intro boundL boundR)
  (And.intro (And.intro loadedL loadedR)
    (And.intro (And.intro linkL linkR)
      (And.intro (And.intro executableL executableR)
        (And.intro calls (calls linkedL.base linkedR.base
          (by decide) (by decide) (by decide) (by decide))))))
theorem archive_at_link : type_of% bundle := bundle
"#
    )
    .unwrap();
    axioms::run_lean(&lean_dir::default_lean_dir(), &module, "archive_at_link").unwrap();
}
