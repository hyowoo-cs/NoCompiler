import NoCompiler.Deployment.Binding.ObjectCode
import NoCompiler.Core.Equiv

/-! A placement-independent register logical operation whose result is discarded. -/
namespace NoCompiler.Deployment.Binding.AArch64Discard

open NoCompiler NoCompiler.ISA.AArch64

private def word (candidate : Bool) : BitVec 32 :=
  if candidate then 0xaa02001f else 0xaa01001f

def code (base : Word) (candidate : Bool) : Code := ⟨base, #[word candidate]⟩

private def instruction (candidate : Bool) : Arm64.Instr :=
  .logicalShift .W64 .ORR .xzr (.gpr 0) (.gpr (if candidate then 2 else 1)) .LSL 0

private theorem fetch (base : Word) (candidate : Bool) :
    (code base candidate).fetch base = some (word candidate) := by
  simp [code, Code.fetch, -BitVec.toNat_sub]

private theorem decode (candidate : Bool) :
    Arm64.decode (word candidate) = some (instruction candidate) := by
  cases candidate <;> decide

private theorem at_entry (base : Word) (candidate : Bool) :
    instrAt (code base candidate) base = some (instruction candidate) := by
  simp [instrAt, fetch, decode]

private theorem no_ext (base : Word) (candidate : Bool) :
    extAt (code base candidate) base = none := by
  simp [extAt, fetch, decodeAll, decode]

private theorem effect (s : Arm64.State) (candidate : Bool) :
    exec (instruction candidate) s = s.advancePC := by
  cases candidate <;> rfl

private theorem permission (s : Arm64.State) (candidate : Bool) :
    InstrOk .top (instruction candidate) s := by
  cases candidate <;> trivial

private theorem stepChange (base : Word) (s t : Arm64.State) (pc : s.pc = base)
    (a b : Bool) (step : Step (code base a) .top s t) :
    Step (code base b) .top s t := by
  cases step with
  | exec live decoded perm running =>
    rw [pc, at_entry] at decoded
    cases Option.some.inj decoded
    have same : exec (instruction b) s = exec (instruction a) s := by rw [effect, effect]
    rw [← same]
    exact .exec live (pc ▸ at_entry base b) (permission s b) (same.symm ▸ running)
  | ext live decoded perm running =>
    rw [pc, no_ext] at decoded
    contradiction
  | svc live decoded perm returned =>
    rw [pc, at_entry] at decoded
    cases a <;> contradiction

private theorem runChange (base : Word) (a b : Bool) {s t : Arm64.State}
    (run : Core.Run (Step (code base a) .top) (fun u => u.pc = base) s t) :
    Core.Run (Step (code base b) .top) (fun u => u.pc = base) s t := by
  induction run with
  | done outside => exact .done outside
  | step inside step _ rest => exact .step inside (stepChange base _ _ inside a b step) rest

/-- The one-instruction region has the same behavior at every link placement. -/
theorem equivalent (base : Word) (s t : Arm64.State) :
    Core.Run (Step (code base false) .top) (fun u => u.pc = base) s t ↔
    Core.Run (Step (code base true) .top) (fun u => u.pc = base) s t :=
  ⟨runChange base _ _, runChange base _ _⟩

end NoCompiler.Deployment.Binding.AArch64Discard
