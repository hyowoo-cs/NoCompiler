import NoCompiler.Deployment.Binding.ObjectCode
import NoCompiler.ISA.RV64.Model.Mixed.Relocate
import NoCompiler.ISA.RV64.Rel.Equiv

/-! Transport the existing fixed-width RV64 checker to aligned object placements. -/
namespace NoCompiler.Deployment.Binding.RV64Canonical

open NoCompiler NoCompiler.ISA.RV64 NoCompiler.ISA.RV64.Rel
open NoCompiler.ISA.RV64.Mixed (shiftPc)

-- Exclude system calls and all instructions that expose the place or take an absolute target.
def safe (i : Instr) : Bool :=
  i != .ecall && Mixed.Instr.relocatesPc i

def checkedWords (ws : Array (BitVec 32)) : Bool :=
  ws.all fun w => (decode w).all safe

private theorem shiftAligned {a d : Word} (h : aligned d 4) :
    aligned (a + d) 4 ↔ aligned a 4 := by
  unfold aligned at *
  rw [BitVec.toNat_add]
  omega

private theorem execShift (i : Instr) (d : Word) (s : State)
    (align : aligned d 4) (ok : Mixed.Instr.relocatesPc i = true) :
    exec i (shiftPc d s) = (exec i s).map (shiftPc d) := by
  have swap (a b : Word) : a + d + b = a + b + d := by
    rw [BitVec.add_assoc, BitVec.add_comm d b, ← BitVec.add_assoc]
  have regPc (a : Word) (r : Reg) (v : Word) :
      ((s.setPc a).setReg r v).regs = (s.setReg r v).regs := by
    by_cases zero : r = 0 <;> simp [State.setPc, State.setReg, zero]
  cases i <;> simp only [Mixed.Instr.relocatesPc, Bool.false_eq_true] at ok
  all_goals simp [exec, jumpTo, shiftPc, State.setPc, State.reg, ea, swap, shiftAligned align]
  case lui => simpa only [State.setPc] using regPc _ _ _
  case branch =>
    rename_i op r1 r2 off
    by_cases take : evalBr op (s.reg r1) (s.reg r2) = true <;>
      by_cases dest : aligned (s.pc + off.signExtend 64) 4 <;>
      simp [State.reg] at take <;>
      simp [take, dest, shiftPc, State.setPc]
  all_goals try (split <;> simp_all [State.setPc, State.setReg, State.setMem])
  all_goals try (split <;> simp_all [State.setPc, State.setReg, State.setMem, shiftPc,
    swap, shiftAligned align])

private theorem wordSafe {base : Word} {ws : Array (BitVec 32)} {p : Word} {i : Instr}
    (ok : checkedWords ws = true) (decoded : (⟨base, ws⟩ : Code).instr p = some i) :
    safe i = true := by
  unfold Code.instr Code.fetch at decoded
  dsimp only at decoded
  split at decoded
  · rename_i h
    cases found : ws[(p-base).toNat / 4]? with
    | none => rw [found] at decoded; contradiction
    | some w =>
      rw [found] at decoded
      have bounded : (p-base).toNat / 4 < ws.size := by
        by_cases h : (p-base).toNat / 4 < ws.size
        · exact h
        · rw [Array.getElem?_eq_none (Nat.le_of_not_gt h)] at found
          contradiction
      have wit := Array.all_eq_true.mp ok _ bounded
      rw [Array.getElem?_eq_getElem bounded] at found
      rw [Option.some.inj found] at wit
      change decode w = some i at decoded
      rw [decoded] at wit
      exact wit
  · simp at decoded

private theorem instrShift (base d : Word) (ws : Array (BitVec 32)) (p : Word) :
    (⟨base + d, ws⟩ : Code).instr (p + d) = (⟨base, ws⟩ : Code).instr p := by
  have diff : p + d - (base + d) = p - base := by bv_omega
  simp [Code.instr, Code.fetch, diff, -BitVec.toNat_sub]

private theorem stepShift {base d : Word} {ws : Array (BitVec 32)} {s t : State}
    (align : aligned d 4) (ok : checkedWords ws = true)
    (step : Step ⟨base, ws⟩ .top s t) :
    Step ⟨base+d, ws⟩ .top (shiftPc d s) (shiftPc d t) := by
  cases step with
  | @exec i live decode perm run =>
    have clean := wordSafe ok decode
    have reloc : Mixed.Instr.relocatesPc _ = true := (Bool.and_eq_true_iff.mp clean).2
    refine .exec (i := i) live ?_ ?_ ?_
    · change (⟨base+d, ws⟩ : Code).instr (s.pc+d) = _
      rw [instrShift]
      exact decode
    · cases i <;> exact perm
    · rw [execShift _ _ _ align reloc, run]
      rfl
  | sys live decode perm run =>
    have clean := wordSafe ok decode
    simp [safe] at clean

/-- Region used by the canonical checker and by the relocated result. -/
def dom (base : Word) (ws : Array (BitVec 32)) : Dom := [(base, ws.size * 4)]

private theorem domShift (base d : Word) (ws : Array (BitVec 32)) (q : Word) :
    (dom (base+d) ws).mem (q+d) ↔ (dom base ws).mem q := by
  have diff : q+d-(base+d) = q-base := by bv_omega
  simp [dom, NoCompiler.Machine.Dom.mem, diff, -BitVec.toNat_sub]

theorem runShift {base d : Word} {ws : Array (BitVec 32)} {s t : State}
    (align : aligned d 4) (ok : checkedWords ws = true)
    (run : Run ⟨base, ws⟩ (dom base ws) s t) :
    Run ⟨base+d, ws⟩ (dom (base+d) ws) (shiftPc d s) (shiftPc d t) := by
  induction run with
  | done done =>
    refine .done ?_
    rcases done with outside | ended
    · exact .inl fun active => outside ((domShift base d ws _).mp active)
    · exact .inr ended
  | step active step _ tail =>
    exact .step ((domShift base d ws _).mpr active) (stepShift align ok step) tail

/-- Replay an existing path-checker proof for the relocated ordinary RV64 region.
    The entry side preserves the certificate's exact precondition and observation. -/
theorem placed {wl wr : Array (BitVec 32)} {pre : State → Prop} {obs : Obs}
    (base : Word) (align : aligned (-base) 4)
    (okL : checkedWords wl = true) (okR : checkedWords wr = true)
    (canonical : PartialEquiv ⟨0, wl⟩ (dom 0 wl) 0 ⟨0, wr⟩ (dom 0 wr) 0 pre obs)
    (s l r : State) (entry : s.pc = base)
    (relEntry : RelEntry (dom 0 wl) (dom 0 wr) (shiftPc (-base) s))
    (hp : pre (shiftPc (-base) s))
    (left : Run ⟨base, wl⟩ (dom base wl) s l)
    (right : Run ⟨base, wr⟩ (dom base wr) s r) :
    obs.Eq s l r := by
  have zero : base + -base = 0 := by bv_omega
  have pc0 : (shiftPc (-base) s).pc = 0 := by simp [shiftPc, State.setPc, entry, zero]
  have rightEntry : (shiftPc (-base) s).setPc 0 = shiftPc (-base) s := by
    simp [shiftPc, State.setPc, entry, zero]
  have l0 := runShift align okL left
  have r0 := runShift align okR right
  rw [zero] at l0 r0
  have result := canonical _ _ _ pc0 relEntry hp l0 (rightEntry.symm ▸ r0)
  obtain ⟨pc, exited, trace, regs, mem⟩ := result
  refine ⟨?_, exited, trace, regs, mem⟩
  change l.pc + -base = r.pc + -base at pc
  bv_omega

end NoCompiler.Deployment.Binding.RV64Canonical
