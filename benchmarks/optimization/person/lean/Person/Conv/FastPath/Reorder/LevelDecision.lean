import Person.Conv.FastPath.Reorder.Block
import NoCompiler.Rel.Reorder.Value
import NoCompiler.Rel.Symbolic.LemmaSound
open NoCompiler.ISA.RV64

/-! The decision for the level checks (`Person.Conv.FastPath.Decision.decV`):
    `decFast` first, `Person.Conv.FastPath.Reorder.Block.dec` only where it is undecided. -/
namespace Person.Conv.FastPath.Reorder.LevelDecision
open NoCompiler NoCompiler.Rel

abbrev decV := Person.Conv.FastPath.Decision.decV

theorem decV_sound : DecSound decV := Person.Conv.FastPath.Decision.decV_sound

/-- The obligations' decision with the certificate's nonlinear hints (`use` lines). -/
abbrev decH := decLem Person.Conv.FastPath.Reorder.Block.RC.hints decV

theorem decH_sound : DecSound decH := decLem_sound decV_sound

/-- The two sides with the hints for their exploration (`Spec.cfg`). -/
abbrev SL : Reorder.Spec := { Person.Conv.FastPath.Reorder.Block.RC.left with hints := Person.Conv.FastPath.Reorder.Block.RC.hints }
abbrev SR : Reorder.Spec := { Person.Conv.FastPath.Reorder.Block.RC.right with hints := Person.Conv.FastPath.Reorder.Block.RC.hints }

end Person.Conv.FastPath.Reorder.LevelDecision
