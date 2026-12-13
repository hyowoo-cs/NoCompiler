import NoCompiler.ISA.AArch64.Rel.SoundVec

/-!
# Vector registers at a cut (`Isa.atCut`)

A cut binds a vector register's 64-bit halves (`xget`, `vxw`), which a state holds only in the
64-bit layout. At the end of a segment, `atCut` puts each register in the 32-bit layout back in
the 64-bit one: half `h` is lanes `2h` and `2h+1` side by side (`joinHalf`). The state represents
the same machine state (`atCut_vrep`), so a loop whose accumulator is a `.4s` / `.2s` register
can have its halves as cut variables.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

/-- Half `h` of `vj`, from its 32-bit lanes `2h` and `2h + 1`. -/
def joinHalf (σ : Side) (j h : Nat) : Tm :=
  .rop .or (σ.regs (vS j (2 * h))) (.sh .slli (σ.regs (vS j (2 * h + 1))) 32)

/-- The slots from 64 on with each register in the 32-bit layout put in the 64-bit one. -/
def vcutRegs (σ : Side) (x : Nat) : Tm :=
  if 64 ≤ x ∧ (x - 64) / 17 < 32 ∧ esOf (σ.regs (vL ((x - 64) / 17))) = 32 then
    if (x - 64) % 17 = 0 then .lit 64
    else if (x - 64) % 17 ≤ 2 then joinHalf σ ((x - 64) / 17) ((x - 64) % 17 - 1)
    else σ.regs x
  else σ.regs x

/-- At a cut (not at a return, whose lanes the checks read at their own size). -/
def atCut (σ : Side) : Side :=
  match σ.pc with
  | none => σ
  | some _ => { σ with regs := vcutRegs σ }

theorem joinHalf_W {ρ : Env} {σ : Side} {v : BitVec 128} {j h : Nat}
    (h0 : (σ.regs (vS j (2 * h))).W ρ = laneN v 32 (2 * h))
    (h1 : (σ.regs (vS j (2 * h + 1))).W ρ = laneN v 32 (2 * h + 1)) :
    (joinHalf σ j h).W ρ = laneN v 64 h := by
  symm
  apply laneN_ext
  intro t ht
  show (evalR .or ((σ.regs (vS j (2 * h))).W ρ) (evalSh .slli ((σ.regs (vS j (2 * h + 1))).W ρ) 32)).getLsbD t = _
  rw [h0, h1]
  simp only [evalR, evalSh, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, laneN_getLsbD]
  by_cases ht' : t < 32
  · simp [ht', show t < 64 by omega, show t + 32 * (2 * h) = t + 64 * h by omega]
  · simp [ht', ht, show t - 32 < 64 by omega, show t - 32 < 32 by omega,
      show t - 32 + 32 * (2 * h + 1) = t + 64 * h by omega]

theorem vcutRegs_low {σ : Side} {x : Nat} (hx : x < 64) : vcutRegs σ x = σ.regs x := by
  unfold vcutRegs; rw [if_neg (by omega)]

theorem vL_idx (j : Nat) : (vL j - 64) / 17 = j ∧ (vL j - 64) % 17 = 0 := by unfold vL; omega
theorem vS_idx (j i : Nat) (hi : i < 16) : (vS j i - 64) / 17 = j ∧ (vS j i - 64) % 17 = i + 1 := by
  unfold vS; omega

theorem atCut_vrep {ρ : Env} {σ : Side} {s : Arm64.State} (h : VRep ρ σ.regs s) :
    VRep ρ (vcutRegs σ) s := by
  intro j hj i hi
  obtain ⟨lj, lk⟩ := vL_idx j
  by_cases he : esOf (σ.regs (vL j)) = 32
  · have hl : vcutRegs σ (vL j) = .lit 64 := by
      unfold vcutRegs
      rw [lj, lk, if_pos ⟨by unfold vL; omega, hj, he⟩, if_pos rfl]
    rw [hl] at hi ⊢
    have hi2 : i < 2 := by simpa [esOf] using hi
    obtain ⟨sj, sk⟩ := vS_idx j i (by omega)
    have hs : vcutRegs σ (vS j i) = joinHalf σ j i := by
      unfold vcutRegs
      rw [sj, sk, if_pos ⟨by unfold vS; omega, hj, he⟩, if_neg (by omega), if_pos (by omega)]
      rfl
    rw [hs, show esOf (Tm.lit 64) = 64 by rfl]
    exact joinHalf_W (h j hj (2 * i) (by rw [he]; omega) |>.trans (by rw [he]))
      (h j hj (2 * i + 1) (by rw [he]; omega) |>.trans (by rw [he]))
  · have hl : vcutRegs σ (vL j) = σ.regs (vL j) := by
      unfold vcutRegs; rw [lj, if_neg (fun h' => he h'.2.2)]
    rw [hl] at hi ⊢
    have hs : vcutRegs σ (vS j i) = σ.regs (vS j i) := by
      have := esOf_ok (σ.regs (vL j))
      have hi16 : i < 16 := by
        rcases okE_cases this with h' | h' | h' | h' <;> rw [h'] at hi <;> omega
      obtain ⟨sj, -⟩ := vS_idx j i hi16
      unfold vcutRegs; rw [sj, if_neg (fun h' => he h'.2.2)]
    rw [hs]
    exact h j hj i hi

end NoCompiler.ISA.AArch64.Rel
