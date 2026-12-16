import NoCompiler.Deployment.Binding.ObjectCode
import NoCompiler.Core.Equiv

/-! Placement-independent equivalence of non-flag-setting logical operations
whose result is discarded. The raw words are decoded by the existing ISA model. -/
namespace NoCompiler.Deployment.Binding.AArch64Discard

open NoCompiler NoCompiler.ISA.AArch64

def image (base : Word) (word : BitVec 32) : Code := ⟨base, #[word]⟩

/-- The allowed instruction family has no memory, PC, or flag effects. -/
def Accepted (i : Arm64.Instr) : Prop :=
  ∃ rn rm, i = .logicalShift .W64 .ORR .xzr rn rm .LSL 0

private theorem fetch (base : Word) (word : BitVec 32) :
    (image base word).fetch base = some word := by
  simp [image, Code.fetch, -BitVec.toNat_sub]

private theorem at_entry (base : Word) {word : BitVec 32} {i : Arm64.Instr}
    (decoded : Arm64.decode word = some i) :
    instrAt (image base word) base = some i := by
  simp [instrAt, fetch, decoded]

private theorem no_ext (base : Word) {word : BitVec 32} {i : Arm64.Instr}
    (decoded : Arm64.decode word = some i) :
    extAt (image base word) base = none := by
  simp [extAt, fetch, decodeAll, decoded]

private theorem effect (s : Arm64.State) {i : Arm64.Instr} (ok : Accepted i) :
    exec i s = s.advancePC := by
  obtain ⟨_, _, rfl⟩ := ok
  rfl

private theorem permission (s : Arm64.State) {i : Arm64.Instr} (ok : Accepted i) :
    InstrOk .top i s := by
  obtain ⟨_, _, rfl⟩ := ok
  trivial

set_option maxHeartbeats 1600000 in
private theorem stepChange (base : Word) {s t : Arm64.State} (pc : s.pc = base)
    {left right : BitVec 32} {i j : Arm64.Instr}
    (decodeL : Arm64.decode left = some i) (decodeR : Arm64.decode right = some j)
    (okL : Accepted i) (okR : Accepted j) (step : Step (image base left) .top s t) :
    Step (image base right) .top s t := by
  cases step with
  | exec live decoded perm running =>
    rw [pc, at_entry base decodeL] at decoded
    cases Option.some.inj decoded
    have same : exec j s = exec i s := by rw [effect s okR, effect s okL]
    have nextRunning : (exec j s).status = .Running := same.symm ▸ running
    have next : Step (image base right) .top s (exec j s) :=
      .exec live (pc ▸ at_entry base decodeR) (permission s okR) nextRunning
    exact same ▸ next
  | ext live decoded perm running =>
    rw [pc, no_ext base decodeL] at decoded
    contradiction
  | svc live decoded perm returned =>
    rw [pc, at_entry base decodeL] at decoded
    obtain ⟨_, _, rfl⟩ := okL
    cases Option.some.inj decoded

private theorem runChange (base : Word) {left right : BitVec 32} {i j : Arm64.Instr}
    (decodeL : Arm64.decode left = some i) (decodeR : Arm64.decode right = some j)
    (okL : Accepted i) (okR : Accepted j) {s t : Arm64.State}
    (run : Core.Run (Step (image base left) .top) (fun u => u.pc = base) s t) :
    Core.Run (Step (image base right) .top) (fun u => u.pc = base) s t := by
  induction run with
  | done outside => exact .done outside
  | step inside step _ rest =>
    exact .step inside (stepChange base inside decodeL decodeR okL okR step) rest

/-- Two decoded discarded-result instructions give the same transition at
    every placement. -/
theorem equivalentWords (base : Word) {left right : BitVec 32} {i j : Arm64.Instr}
    (decodeL : Arm64.decode left = some i) (decodeR : Arm64.decode right = some j)
    (okL : Accepted i) (okR : Accepted j) (s t : Arm64.State) :
    Core.Run (Step (image base left) .top) (fun u => u.pc = base) s t ↔
    Core.Run (Step (image base right) .top) (fun u => u.pc = base) s t :=
  ⟨runChange base decodeL decodeR okL okR, runChange base decodeR decodeL okR okL⟩

end NoCompiler.Deployment.Binding.AArch64Discard
