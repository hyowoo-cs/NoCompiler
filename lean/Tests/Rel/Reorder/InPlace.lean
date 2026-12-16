import Tests.Rel.Reorder.Basic
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # Read-modify-write cells (`agreeR` at the compared cell)

`out[i] = out[i] + 1` in place, forward (left) and backward (right): each iteration reads the old
byte of its own cell. The two units' start memories agree at the compared cell (each side writes a
cell only in its own visit), so the right side's one-byte load there reads the left start memory
(`cellByte`); a read of another out cell still does not (`Tests.Rel.Reorder`, `rawf`/`rawb`). -/

namespace Tests.Rel.ReorderInPlace
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Tests.Rel.Reorder

/-- ```
  li t0, 0
head: add t2, a0, t0; lbu t1, 0(t2); addi t1, t1, 1; sb t1, 0(t2)
  addi t0, t0, 1; bltu t0, a2, head
  ret
``` -/
def fwdI : Code := ⟨0x6000#64, #[0x00000293#32, 0x005503b3#32, 0x0003c303#32, 0x00130313#32,
  0x00638023#32, 0x00128293#32, 0xfec2e6e3#32, 0x00008067#32]⟩
def DfI : Dom := [(0x6000, 32)]

/-- ```
  mv t0, a2
head: addi t0, t0, -1; add t2, a0, t0; lbu t1, 0(t2); addi t1, t1, 1; sb t1, 0(t2)
  bnez t0, head
  ret
``` -/
def bwdI : Code := ⟨0x7000#64, #[0x00060293#32, 0xfff28293#32, 0x005503b3#32, 0x0003c303#32,
  0x00130313#32, 0x00638023#32, 0xfe0296e3#32, 0x00008067#32]⟩
def DbI : Dom := [(0x7000, 32)]

/-- Left: rank `t0`, cell `out + t0`. -/
def SLI : Spec :=
  { C := headCut 0x6004 factsF, exit := 0x601c,
    rank := .reg 5, N := .reg 12, cells := [.add (.reg 10) (.reg 5)], zone := 0, fuel := 64 }

/-- Right: `t0 = c` counts down from `N`; rank `N − c`, cell `out + c − 1`. -/
def SRI : Spec :=
  { C := headCut 0x7004 factsB, exit := 0x701c,
    rank := .add (.reg 12) (.mul (.lit (-1)) (.reg 5)), N := .reg 12,
    cells := [.add (.add (.reg 10) (.reg 5)) (.lit (-1))], zone := 0, fuel := 64 }

theorem inplace_left_ok : SLI.check I dec fwdI DfI = true := by native_decide
theorem inplace_left_visit : SLI.visitOk I dec outT lenT 64 = true := by native_decide
theorem inplace_right_ok : SRI.check I dec bwdI DbI = true := by native_decide
theorem inplace_right_visit : SRI.visitOk I dec outT lenT 64 = true := by native_decide
theorem inplace_pair :
    pairCheck I dec SLI SRI (SLI.ends I dec fwdI DfI) (SRI.ends I dec bwdI DbI) outT lenT = true := by
  native_decide

/-- **In place, forward against backward**: equal memory at the two exits. -/
theorem inplace_fwd_bwd (tr : List Event) (w0 : Nat → Word) {N : Nat} (hN : 0 < N)
    {u0 v0 sfL sfR : (M tr).S} {nL nR : Nat}
    (hiL : SLI.Inv (M tr) I w0 N 0 u0) (hiR : SRI.Inv (M tr) I w0 N 0 v0)
    (runL : Core.Run.N ((M tr).step fwdI) ((M tr).inD DfI) nL u0 sfL)
    (runR : Core.Run.N ((M tr).step bwdI) ((M tr).inD DbI) nR v0 sfR)
    (h0 : (M tr).mem u0 = (M tr).mem v0) :
    ∃ uE vE, SLI.Exit (M tr) I w0 uE ∧ SRI.Exit (M tr) I w0 vE ∧
      (∀ x, ¬ SLI.Z I w0 x → (M tr).mem uE x = (M tr).mem vE x) := by
  obtain ⟨uE, vE, h1, h2, _, _, h5, -, -⟩ := reorder_full (traceSym tr) decArith_sound
    inplace_left_ok inplace_left_visit inplace_right_ok inplace_right_visit (Gen.callsOk_nil rfl)
    (Gen.callsOk_nil rfl) rfl rfl inplace_pair (linksHold_nil _ _) w0 hN hN hiL hiR runL runR
    (fun x _ => congrFun h0 x)
  exact ⟨uE, vE, h1, h2, h5⟩

-- Rejections (`#guard`).
/- The in-place forward loop against the backward `out[i] = in[i] + 1`: different functions. -/
#guard pairCheck I dec SLI SR (SLI.ends I dec fwdI DfI) (SR.ends I dec bwd Db) outT lenT = false

-- Eight-byte visits use three low bits and exclude the first lane of the following visit.
private def atLane (rank : Tm) (lane : Nat) : Tm :=
  .rop .add (.rop .mul (.lit 8) rank) (.lit (BitVec.ofNat 64 lane))

example : differentLowBits 3 (atLane (.var 0) 2) (atLane (.var 1) 5) = true := by
  native_decide

example : differentLowBits 3 (atLane (.var 0) 2) (atLane (.var 1) 2) = false := by
  native_decide

private def rankBounds (t : Tm) : Option Bool :=
  if t == NLemma.ltT (.var 0) (.var 1) ||
      t == NLemma.ltT (.var 1) (.lit 0x2000000000000000#64) then some true else none

private def insideEightBytes (lane : Nat) : Bool :=
  visitInside (fun _ => rankBounds) true [] (.var 0) (.var 1) (.lit 0)
    (.rop .mul (.lit 8) (.var 1)) (atLane (.var 0) lane)

example : insideEightBytes 7 = true := by native_decide
example : insideEightBytes 8 = false := by native_decide

end Tests.Rel.ReorderInPlace
