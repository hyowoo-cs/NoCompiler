import Person.Conv.FastPath.Left.VisitCheck
import NoCompiler.Rel.Summary.JumpValues

/-! The small facts `hvalL_of` reads about L's spec. -/
namespace Person.Conv.FastPath.Left.SpecFacts
open Person.Conv.FastPath.Left.VisitCheck
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder

/-- `D / 8`: the number of eight-byte groups of a pixel. -/
def D8L (w0 : Nat → Word) : Nat := (w0 31).toNat / 8

theorem hstL : stackSt 2384 SL.start.mem = some 1 := by native_decide
theorem hzL : SL.wz = 0 ∧ SL.wzh ≤ 2384 := by native_decide
theorem hclL : SL.cells.length = 1 := by native_decide
theorem houtL (w0 : Nat → Word) : Person.Conv.FastPath.Reorder.Block.RC.out.W (env0 w0) = w0 29 := by show oT.W (env0 w0) = _; rw [oT_eq]; rfl
theorem hlenL (w0 : Nat → Word) : Person.Conv.FastPath.Reorder.Block.RC.len.W (env0 w0) = w0 3 * w0 4 * w0 30 := by show lT.W (env0 w0) = _; rw [lT_eq]; rfl

end Person.Conv.FastPath.Left.SpecFacts
