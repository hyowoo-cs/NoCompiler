//! Invoked by benchmarks/optimization/test_thumb_relinked.sh on a fresh Stage2.olean.
//! Only the binding is new. Keep the original entry, observations and frame hypothesis.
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
        "import Stage2\nimport NoCompiler.Deployment.Binding.ThumbObject\nimport NoCompiler.Deployment.ELF.FilePath\n\
        open NoCompiler NoCompiler.Deployment.Binding NoCompiler.ISA.Armv7EM RelCheck\n\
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
    (base : code{side}.base = BitVec.ofNat 32 (p + {off})) :
    code{side}.Loaded m :=
  ThumbObject.loaded bound{side}.1 bound{side}.2.1 placed base
"#
        )
        .unwrap();
    }
    writeln!(module,r#"
theorem archive_at_link :
    matchesL ∧ matchesR ∧
    (∀ p m, ThumbObject.Holds secL p m → codeL.base = BitVec.ofNat 32 (p + offsetL) → codeL.Loaded m) ∧
    (∀ p m, ThumbObject.Holds secR p m → codeR.base = BitVec.ofNat 32 (p + offsetR) → codeR.Loaded m) ∧
    ISA.Armv7EM.Rel.PartialEquivF prof {frame} codeL DL eL codeR DR eR (ISA.Armv7EM.Rel.Pre prof cert) (ISA.Armv7EM.Rel.obsOf cert) :=
  ⟨boundL, boundR, loadedL, loadedR, RelCheck.partial_equiv⟩
"#).unwrap();
    axioms::run_lean(&lean_dir::default_lean_dir(), &module, "archive_at_link").unwrap();
}
