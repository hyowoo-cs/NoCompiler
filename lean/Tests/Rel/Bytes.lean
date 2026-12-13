import NoCompiler.Rel.Symbolic.Bytes

/-! `decBytes`: conditions over at most two loaded bytes, decided by enumeration (the per-cell
comparison of vector lanes in reorder blocks, `ISA/AArch64/Rel/Blocks.lean`). -/
namespace Tests.Rel.Bytes
open NoCompiler NoCompiler.Rel

def none' : Path → Tm → Option Bool := fun _ _ => none

def c : Tm := .ld .lbu (.mvar 1) (.var 40)
def o : Tm := .ld .lbu (.mvar 1) (.var 41)
def m8 (t : Tm) : Tm := .rop .and t (.lit 255)
def inc (t : Tm) : Tm := m8 (.rop .add t (.lit 1))
/-- `umax(c + 1, o + 1) − 1` per byte (the NEON merge). -/
def lane : Tm := m8 (.rop .sub (.rop .maxu (inc c) (inc o)) (.lit 1))
/-- The scalar merge: `o` stays when `c = 255`, else `c` when `o = 255` or `o < c`. -/
def scalar : Tm :=
  .ite (.br .beq c (.lit 255)) o
    (.ite (.br .beq o (.lit 255)) c (.ite (.br .bltu o c) c o))

-- the identity, and a wrong one (`umax` without the wrap)
theorem lane_eq : decBytes none' [] (.br .beq lane scalar) = some true := by native_decide
#guard decBytes none' [] (.br .beq (m8 (.rop .maxu c o)) scalar) == none
-- under the path's literals (`c ≠ 255` and `o ≠ 255` and `o < c`): the stored byte is `c`
#guard decBytes none' [(.br .beq c (.lit 255), false), (.br .beq o (.lit 255), false),
  (.br .bltu o c, true)] (.br .beq lane c) == some true
-- three bytes: not tried
#guard decBytes none' [] (.br .beq (.rop .add c (.rop .add o (.ld .lbu (.mvar 1) (.var 42))))
  (.rop .add (.ld .lbu (.mvar 1) (.var 42)) (.rop .add o c))) == none

end Tests.Rel.Bytes
