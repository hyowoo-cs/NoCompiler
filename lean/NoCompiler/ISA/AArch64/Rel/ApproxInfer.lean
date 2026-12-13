import NoCompiler.Rel.Approx.Infer
import NoCompiler.ISA.AArch64.Rel.SoundStep

/-!
The AArch64 side of the floating-point error analysis (`NoCompiler.Rel.Approx`): the symbolic
step's uninterpreted functions (`fpU`, SoundStep.lean) are upstream's operations, so the analysis's
requirement `UfOk` holds of them (`fpU_ok`).
-/
namespace NoCompiler.ISA.AArch64.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Approx NoCompiler.FP Arm64

theorem trunc_zext (x : BitVec 32) : BitVec.setWidth 32 (BitVec.zeroExtend 64 x) = x := by
  simp

theorem fpU_op {k : Nat} {dbl : Bool} {op : FOp} (h : opOf k = some (dbl, op)) (a b c : Word) :
    Approx.view dbl (fpU k a b c) = opBits dbl op (Approx.view dbl a) (Approx.view dbl b) (Approx.view dbl c) := by
  have hd : ((k / 16) % 2 == 1) = dbl := by
    unfold opOf at h
    split at h
    · split at h
      · cases h; rfl
      split at h
      · cases h; rfl
      split at h
      · cases h; rfl
      cases h
    split at h
    · split at h
      · cases h; rfl
      cases h
    cases h
  unfold fpU
  dsimp only
  rw [hd]
  unfold opOf at h
  rw [hd] at h
  by_cases h1 : k % 16 = 1
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases h0 : k / 32 = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and] at h
      subst h; rw [h0]
      cases dbl <;> simp [Approx.view, opBits, fmtOf, evalFp2Op64, evalFp2Op32] <;> (try erw [trunc_zext]) <;> rfl
    by_cases h2 : k / 32 = 2
    · simp [h2] at h
      subst h; rw [h2]
      cases dbl <;> simp [Approx.view, opBits, fmtOf, evalFp2Op64, evalFp2Op32] <;> (try erw [trunc_zext]) <;> rfl
    by_cases h3 : k / 32 = 3
    · simp [h3] at h
      subst h; rw [h3]
      cases dbl <;> simp [Approx.view, opBits, fmtOf, evalFp2Op64, evalFp2Op32] <;> (try erw [trunc_zext]) <;> rfl
    simp [h0, h2, h3] at h
  · by_cases h2 : k % 16 = 2
    · simp only [h1, h2, ↓reduceIte] at h ⊢
      by_cases h4 : k / 32 < 4
      · simp [h4] at h
        subst h
        cases dbl <;> simp [Approx.view, opBits, fmtOf, evalFp3Op64, evalFp3Op32] <;> (try erw [trunc_zext])
      · simp [h4] at h
    · simp [h1, h2] at h

theorem fpU_ok : UfOk fpU := fun h a b c => fpU_op h a b c

theorem ufOk_of {ρ : Env} (hu : ρ.u = fpU) : UfOk ρ.u := hu ▸ fpU_ok

end NoCompiler.ISA.AArch64.Rel.Approx
