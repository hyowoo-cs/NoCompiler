import Tests.Rel.Reorder.Basic
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # A nest that stops at its own head (`Spec.exit = Spec.h`)

The forward loop of `Tests.Rel.Reorder` (`out[i] = in[i] + 1`), taken as a nest over its first
`M = a3 < N` iterations only: it stops at its head with `t0 = M` and leaves the rest of the loop
to the code after the block. An end back at the head is the next visit when `rank + 1 ≠ M` and the
exit when `rank + 1 = M` (`Spec.endOkWith`). -/

namespace Tests.Rel.ReorderHeadExit
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Tests.Rel.Reorder

/-- At the exit: `t0 = M`, the other kept registers their entry values. -/
def exitAt (t0 : Tm) : Cut :=
  let regs : List (Reg × Tm) := (5, t0) :: kept.map fun r => (r, .var r.val)
  { pcL := 0x1004, pcR := 0x1004, regsL := regs, regsR := regs }

def SH : Spec :=
  { C := headCut 0x1004 (lt (.var 32) (.var 13) :: lt (.var 13) (.var 12) :: sepFacts),
    exit := 0x1004, rank := .reg 5, N := .reg 13, cells := [.add (.reg 10) (.reg 5)], zone := 0,
    fuel := 64, exitC := some (exitAt (.var 13)) }

def lenM : Tm := .var 13

theorem head_ok : SH.check I dec fwd Df = true := by native_decide
theorem head_visit : SH.visitOk I dec outT lenM 64 = true := by native_decide
theorem head_pair : pairCheck I dec SH SH (SH.ends I dec fwd Df) (SH.ends I dec fwd Df) outT lenM = true := by
  native_decide

/-- The nest against itself, through `reorder_full`: equal memories at the two exits. -/
theorem head_self (tr : List NoCompiler.ISA.RV64.Event) (w0 : Nat → Word) {N : Nat} (hN : 0 < N)
    {u0 v0 sfL sfR : (M tr).S} {nL nR : Nat}
    (hiL : SH.Inv (M tr) I w0 N 0 u0) (hiR : SH.Inv (M tr) I w0 N 0 v0)
    (runL : Core.Run.N ((M tr).step fwd) ((M tr).inD Df) nL u0 sfL)
    (runR : Core.Run.N ((M tr).step fwd) ((M tr).inD Df) nR v0 sfR)
    (h0 : (M tr).mem u0 = (M tr).mem v0) :
    ∃ uE vE, SH.Exit (M tr) I w0 uE ∧ SH.Exit (M tr) I w0 vE ∧
      (∀ x, ¬ SH.Z I w0 x → (M tr).mem uE x = (M tr).mem vE x) := by
  obtain ⟨uE, vE, h1, h2, _, _, h5, -, -⟩ := reorder_full (traceSym tr) decArith_sound head_ok
    head_visit head_ok head_visit (Gen.callsOk_nil rfl) (Gen.callsOk_nil rfl) rfl rfl head_pair
    (linksHold_nil _ _) w0 hN hN hiL hiR runL runR (fun x _ => congrFun h0 x)
  exact ⟨uE, vE, h1, h2, h5⟩

-- Rejections (`#guard`).
/- All `N` iterations with the exit at the head: the last one leaves the loop for `ret` instead. -/
def SAll : Spec :=
  { SH with C := headCut 0x1004 (lt (.var 32) (.var 12) :: sepFacts), N := .reg 12, exitC := none }
#guard SAll.check I dec fwd Df = false
/- A wrong exit cut: `t0 = N` where it is `M`. -/
#guard ({ SH with exitC := some (exitAt (.var 12)) } : Spec).check I dec fwd Df = false
/- Without the head's `t0 < M`, the cell `out + t0` is not inside `[out, out + M)`. -/
#guard ({ SH with C := headCut 0x1004 (lt (.var 13) (.var 12) :: sepFacts) } : Spec).visitOk I dec
  outT lenM 64 = false

end Tests.Rel.ReorderHeadExit
