import NoCompiler.ISA.Thumb.Typed.Checker.Soundness
import NoCompiler.ISA.Thumb.Rel.Main
import NoCompiler.ISA.Thumb.Rel.CallProof
import NoCompiler.ISA.AArch64.Rel.Main
import NoCompiler.ISA.RV64.Rel.Checker.Soundness

/-!
The ARMv7E-M (Thumb-2) soundness theorems, and the shared relational checker they are built on,
depend on no axiom beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`):
no `sorryAx`, no `Lean.ofReduceBool` (`native_decide`), no project axiom. The RV64 and AArch64
relational theorems are listed too: they share `NoCompiler.ISA.RV64.Rel.Gen` with the Thumb-2 one.
-/

/-- info: 'NoCompiler.ISA.Thumb.Typed.Fn.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Typed.Fn.check_sound

/-- info: 'NoCompiler.ISA.Thumb.Typed.Fn.check_sound_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Typed.Fn.check_sound_hw

/-- info: 'NoCompiler.ISA.Thumb.Typed.Prog.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Typed.Prog.check_sound

/-- info: 'NoCompiler.ISA.Thumb.Typed.Fn.check_soundP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Typed.Fn.check_soundP

/-- info: 'NoCompiler.ISA.Thumb.Typed.Fn.check_soundA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Typed.Fn.check_soundA

/-- info: 'NoCompiler.ISA.Thumb.Typed.Fn.check_soundFP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Typed.Fn.check_soundFP

/-- info: 'NoCompiler.ISA.Thumb.checkedCallReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.checkedCallReturn

/-- info: 'NoCompiler.ISA.Thumb.Rel.sym_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Rel.sym_sound

/-- info: 'NoCompiler.ISA.Thumb.Rel.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Rel.check_sound

/-- info: 'NoCompiler.ISA.Thumb.Rel.checkV_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Rel.checkV_sound

/-- info: 'NoCompiler.ISA.Thumb.Rel.equiv_of_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Rel.equiv_of_exec

/-- info: 'NoCompiler.ISA.Thumb.Rel.equiv_of_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Rel.equiv_of_meets

/-- info: 'NoCompiler.ISA.Thumb.Typed.Fn.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Typed.Fn.reach_inv

/-- info: 'NoCompiler.ISA.Thumb.Rel.points_of_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Rel.points_of_typed

/-- info: 'NoCompiler.ISA.Thumb.Rel.uniFrom_of_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Rel.uniFrom_of_typed

/-- info: 'NoCompiler.ISA.Thumb.Rel.equiv_of_sigU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Rel.equiv_of_sigU

/-- info: 'NoCompiler.ISA.Thumb.Typed.Prog.closed_frameTable_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Typed.Prog.closed_frameTable_sound

/-- info: 'NoCompiler.ISA.Thumb.Typed.checkedStackStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Typed.checkedStackStep

/-- info: 'NoCompiler.ISA.Thumb.Typed.reach_linked_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Typed.reach_linked_points

/-- info: 'NoCompiler.ISA.Thumb.Typed.reach_closed_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Typed.reach_closed_program

/-- info: 'NoCompiler.ISA.Thumb.Rel.points_of_closed_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Rel.points_of_closed_program

/-- info: 'NoCompiler.ISA.Thumb.Rel.uniFrom_of_closed_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.Thumb.Rel.uniFrom_of_closed_program

/-- info: 'NoCompiler.Rel.Gen.checkWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Rel.Gen.checkWith_sound

/-- info: 'NoCompiler.ISA.RV64.Rel.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.RV64.Rel.check_sound

/-- info: 'NoCompiler.ISA.AArch64.Rel.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.ISA.AArch64.Rel.check_sound
