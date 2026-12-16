import NoCompiler.Deployment.Binding.ObjectCode
import NoCompiler.Core.Equiv

/-! Placement-independent equivalence of replacing an ADDI whose destination
and source are x0 with the corresponding NOP. Also covers C.ADDI x0 / C.NOP. -/
namespace NoCompiler.Deployment.Binding.RV64Discard

open NoCompiler
open NoCompiler.ISA.RV64 (Instr)
open NoCompiler.ISA.RV64.Mixed

def image (base : Word) (compressed candidate : Bool) : Image :=
  if compressed then
    ⟨base, if candidate then #[1, 0] else #[5, 0]⟩
  else
    ⟨base, if candidate then #[0x13, 0, 0, 0] else #[0x13, 0, 0x10, 0]⟩

private def raw (compressed candidate : Bool) : Width × BitVec 32 :=
  if compressed then (.compressed, if candidate then 1 else 5)
  else (.ordinary, if candidate then 0x13 else 0x00100013)

private def op (candidate : Bool) : Operation :=
  .integer (.iop .addi 0 0 (if candidate then 0 else 1))

private theorem fetch (base : Word) (compressed candidate : Bool) (alignedBase : aligned base 2) :
    (image base compressed candidate).fetch base = some (raw compressed candidate) := by
  cases compressed <;> cases candidate <;>
    simp [image, Image.fetch, raw, alignedBase, -BitVec.toNat_sub]

private theorem decode (compressed candidate : Bool) :
    decodeFetched (raw compressed candidate) = some (op candidate) := by
  cases compressed <;> cases candidate <;> decide

private theorem execute (w : Width) (candidate : Bool) (s : State) :
    exec w (op candidate) s = some {s with integer := s.integer.setPc (s.integer.pc + w.bytes)} := by
  cases w <;> cases candidate <;>
    simp [exec, execInteger, op, NoCompiler.ISA.RV64.exec, NoCompiler.ISA.RV64.State.setReg,
      NoCompiler.ISA.RV64.State.setPc]

private theorem sameStep (base : Word) (compressed : Bool) (alignedBase : aligned base 2)
    (s t : State) (pc : s.integer.pc = base) :
    Step (image base compressed false) .top s t ↔ Step (image base compressed true) .top s t := by
  have together (a b : Bool) (step : Step (image base compressed a) .top s t) :
      Step (image base compressed b) .top s t := by
    cases step with
    | exec f d live allowed e =>
      rw [pc, fetch base compressed a alignedBase] at f
      cases Option.some.inj f
      rw [decode compressed a] at d
      cases Option.some.inj d
      rw [execute] at e
      cases Option.some.inj e
      have width : (raw compressed a).1 = (raw compressed b).1 := by
        cases compressed <;> rfl
      refine .exec (pc ▸ fetch base compressed b alignedBase) (decode compressed b) live ?_ ?_
      · cases b <;> trivial
      · rw [execute, width]
  exact ⟨together _ _, together _ _⟩

private theorem runChange (base : Word) (compressed : Bool) (alignedBase : aligned base 2)
    (a b : Bool) {s t : State}
    (run : Core.Run (Step (image base compressed a) .top) (fun u => u.integer.pc = base) s t) :
    Core.Run (Step (image base compressed b) .top) (fun u => u.integer.pc = base) s t := by
  induction run with
  | done outside => exact .done outside
  | step inside step _ rest =>
    refine .step inside ?_ rest
    cases a <;> cases b
    · exact step
    · exact (sameStep base compressed alignedBase _ _ inside).mp step
    · exact (sameStep base compressed alignedBase _ _ inside).mpr step
    · exact step

/-- For every halfword-aligned section placement, the two instruction regions
have the same behavior. Full-width and compressed encodings are both checked. -/
theorem equivalent (base : Word) (compressed : Bool) (alignedBase : aligned base 2) (s t : State) :
    Core.Run (Step (image base compressed false) .top) (fun u => u.integer.pc = base) s t ↔
    Core.Run (Step (image base compressed true) .top) (fun u => u.integer.pc = base) s t :=
  ⟨runChange base compressed alignedBase _ _, runChange base compressed alignedBase _ _⟩

end NoCompiler.Deployment.Binding.RV64Discard
