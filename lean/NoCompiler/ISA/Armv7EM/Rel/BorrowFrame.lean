import NoCompiler.ISA.Armv7EM.Rel.Frame
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness.Core

namespace NoCompiler.ISA.Armv7EM.Rel
open NoCompiler.ISA.Armv7EM.Typed

/-- A store covered by a borrow misses any active frame within the original
    stack budget. Frame checks compare zero-extended addresses. -/
theorem borrowDisjoint {f : Fn} {E : Env32} {a sp : Addr32} {w F : Nat}
    (pre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (borrow : ∃ b ∈ f.sig.borrow, ∀ j < w, NoCompiler.Typed.CapW.fp E.ιp E.F b.cap (a + BitVec.ofNat 32 j))
    (lower : (E.s0.reg Reg4.sp).toNat ≤ sp.toNat + f.sig.stack)
    (upper : sp.toNat + F ≤ (E.s0.reg Reg4.sp).toNat)
    (width : w ≤ 2^32) (pos : w > 0) (active : F > 0) :
    NoCompiler.Rel.Gen.Disj (a.zeroExtend 64) w (sp.zeroExtend 64) F := by
  obtain ⟨b, member, owns⟩ := borrow
  have sep := pre.2.2.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, member, rfl⟩))
  have stack := pre.2.2.2.2.2
  have outside (j : Nat) (hj : j < w) :=
    sep (a + BitVec.ofNat 32 j) (owns j hj)
  have disj : a.toNat + w ≤ sp.toNat ∨ sp.toNat + F ≤ a.toNat := by
    apply Classical.byContradiction; intro h
    let j := sp.toNat - a.toNat
    apply outside j (by unfold j; omega)
    change ((a + BitVec.ofNat 32 j) - (E.s0.reg Reg4.sp - BitVec.ofNat 32 f.sig.stack)).toNat < f.sig.stack
    unfold j
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold NoCompiler.Rel.Gen.Disj
  simp only [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

/-- Eliminate the framed checker's store obligation using the typed
    checker's borrow coverage and active stack bounds at that instruction.
    No restriction on the base register or the value of LR is needed. -/
theorem stepF_of_borrow {f : Fn} {E : Env32} {F : Nat} {prof : Profile}
    {code : ISA.Armv7EM.Code} {s t : State}
    (pre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (step : Step prof code Perm32.top s t)
    (coverage : ∀ addr w, frameWr code s = some (addr,w) →
      ∃ a : Addr32, addr = a.zeroExtend 64 ∧ 0 < w ∧ w ≤ 2^32 ∧ 0 < F ∧
      (E.s0.reg Reg4.sp).toNat ≤ (s.reg Reg4.sp).toNat + f.sig.stack ∧
      (s.reg Reg4.sp).toNat + F ≤ (E.s0.reg Reg4.sp).toNat ∧
      ∃ b ∈ f.sig.borrow, ∀ j < w, NoCompiler.Typed.CapW.fp E.ιp E.F b.cap (a + BitVec.ofNat 32 j)) :
    StepF prof F code s t := by
  refine ⟨step, ?_⟩
  intro addr w h
  obtain ⟨a,rfl,hw,limit,active,lower,upper,borrow⟩ := coverage addr w h
  exact borrowDisjoint (f := f) (E := E) pre borrow lower upper limit hw active

end NoCompiler.ISA.Armv7EM.Rel
