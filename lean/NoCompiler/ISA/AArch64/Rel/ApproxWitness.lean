import NoCompiler.ISA.AArch64.Rel.Leaf
import NoCompiler.ISA.AArch64.Rel.Approx

namespace NoCompiler.ISA.AArch64.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Approx
theorem hasRange (x : Option Rat) (r : Range)
    (h : x = some (x.getD 0) ∧ r.lo ≤ x.getD 0 ∧ x.getD 0 ≤ r.hi) :
    ∃ v, x = some v ∧ r.Mem v := ⟨_, h⟩
theorem hasGap (x y : Option Rat) (d : Rat)
    (h : x = some (x.getD 0) ∧ y = some (y.getD 0) ∧ (x.getD 0 - y.getD 0).abs ≤ d) :
    ∃ v w, x = some v ∧ y = some w ∧ (v - w).abs ≤ d := ⟨_, _, h⟩
theorem allFinite (n : Nat) (dbl : Bool) (w : Nat) (m : Mem)
    (a : Word) (r : Range)
    (h : (List.range n).all (fun i =>
      let x := valW dbl (BitVec.ofNat 64 (readLE m (a + BitVec.ofNat 64 (w * i)) w))
      decide (x = some (x.getD 0) ∧ r.lo ≤ x.getD 0 ∧ x.getD 0 ≤ r.hi)) = true) :
    ∀ i, i < n → finAt dbl w m (a + BitVec.ofNat 64 (w * i)) r := by
  intro i hi
  apply hasRange
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem separated (w n : Nat) (a b : Word)
    (h : (List.range n).all (fun j => (List.range w).all fun i =>
      decide (w * n ≤ (b + BitVec.ofNat 64 (w * j) + BitVec.ofNat 64 i - a).toNat)) = true) :
    disjOk w n a b := by
  right
  intro j hj i hi
  exact Nat.not_lt.mpr (of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h j (List.mem_range.mpr hj)) i (List.mem_range.mpr hi)))

end NoCompiler.ISA.AArch64.Rel.Approx

namespace NoCompiler.ISA.AArch64.Rel.Approx

def Refinement (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (pre : Arm64.State → Prop) (o : Obs) (S : ASpec) : Prop :=
  Core.Refines (Run cL DL) (fun s => Run cR DR (s.setPC eR))
    (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ pre s ∧ S.Pre s) (ObsEq o S.toF)

theorem refine_of_return {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom}
    {eR : Word} {pre : Arm64.State → Prop} {o : Obs} {S : ASpec}
    (checked : ApproxEquiv cL DL eL cR DR eR pre o S)
    (returns : ExactVec.Leaf cR DR eR false) :
    Refinement cL DL eL cR DR eR pre o S := by
  apply Core.refine_of_progress checked
  intro s h
  obtain ⟨t, run, _⟩ := returns (s.setPC eR) rfl h.2.1.live h.2.1.retR
  exact ⟨t, run⟩

end NoCompiler.ISA.AArch64.Rel.Approx
