import NoCompiler.Rel.Symbolic.HandGoal

/-!
# A byte load is a zero-extended byte

The relational checker's terms read memory with `loadVal`; its decision procedure does not know
that `lbu` is below 256. `loadVal_lbu` states it as a bit-vector fact (`bv_decide` takes the byte as
an 8-bit atom). `byte_goal` closes a path-checker goal (`HandGoal`) whose words come from byte
loads: unfold the literals, expose every `lbu` as a byte, `bv_decide`.
-/
namespace OctoMap.ByteLoad
open NoCompiler NoCompiler.Rel

theorem loadVal_lbu (m : Word → Byte) (a : Word) : loadVal .lbu m a = (m a).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [loadVal, read8, readLE, BitVec.toNat_setWidth]

end OctoMap.ByteLoad

/-- Close a `HandGoal` about byte loads: `goal_unfold`, every `lbu` as a zero-extended byte,
    `bv_decide`. -/
macro "byte_goal" : tactic => `(tactic| (
  goal_unfold
  simp only [OctoMap.ByteLoad.loadVal_lbu] at h
  bv_decide))
