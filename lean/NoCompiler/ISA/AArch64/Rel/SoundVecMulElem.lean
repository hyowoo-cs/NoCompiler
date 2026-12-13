import NoCompiler.ISA.AArch64.Rel.SoundVecDot

/-!
Multiply by element (`MUL`/`MLA`/`MLS`, `S/UMULL`, `S/UMLAL`, `S/UMLSL` and the `2` forms, the
extension layer's `Ext/MulElem.lean`): `vMulElem`'s lanes are
`NoCompiler.ISA.AArch64.Ext.MulElem.result`'s.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

namespace MulElemSound

/-- Lane `e` of the result as an integer (before the modulus): one formula for all forms, the
    short forms' factors read unsigned (only the low `esize` bits of their product count). -/
def val (d : NoCompiler.ISA.AArch64.Ext.MulElem.Instr) (n m D : BitVec 128) (e : Nat) : Int :=
  let esz := meEsz d
  let u := !d.long || d.unsigned
  let hi := if d.long && d.q then 64 / esz else 0
  NoCompiler.ISA.AArch64.Ext.MulElem.accum d.acc (getSimdLane D (meW d) e).toNat
    (NoCompiler.ISA.AArch64.Ext.MulElem.int u esz (getSimdLane n esz (e + hi)) * NoCompiler.ISA.AArch64.Ext.MulElem.int u esz (getSimdLane m esz d.index.val))

theorem result_eq (d : NoCompiler.ISA.AArch64.Ext.MulElem.Instr) (n m D : BitVec 128) :
    NoCompiler.ISA.AArch64.Ext.MulElem.result d n m D = pack (meW d) (fun e => BitVec.ofInt 128 (val d n m D e)) (meN d) := by
  unfold NoCompiler.ISA.AArch64.Ext.MulElem.result val meW meN meEsz NoCompiler.ISA.AArch64.Ext.MulElem.esize NoCompiler.ISA.AArch64.Ext.MulElem.lanes pack packStep
  cases d.long <;> cases d.q <;> simp [NoCompiler.ISA.AArch64.Ext.MulElem.int]

theorem okE_w (d : NoCompiler.ISA.AArch64.Ext.MulElem.Instr) : okE (meW d) = true := by
  unfold meW meEsz; cases d.long <;> cases d.wide <;> decide

theorem okE_esz (d : NoCompiler.ISA.AArch64.Ext.MulElem.Instr) : okE (meEsz d) = true := by
  unfold meEsz; cases d.wide <;> decide

theorem n_mul_w (d : NoCompiler.ISA.AArch64.Ext.MulElem.Instr) : meN d * meW d ≤ 128 := by
  unfold meN meW meEsz; cases d.long <;> cases d.wide <;> cases d.q <;> decide

theorem n_lt (d : NoCompiler.ISA.AArch64.Ext.MulElem.Instr) {e : Nat} (he : e < meN d) : e < 128 / meW d := by
  revert he; unfold meN meW meEsz; cases d.long <;> cases d.wide <;> cases d.q <;> simp <;> omega

/-- The low `w` bits of an integer, through 128 bits. -/
theorem ofInt_mod {w : Nat} (hw : w ≤ 64) (V : Int) :
    (BitVec.ofInt 128 V).toNat % 2 ^ w = (BitVec.ofInt w V).toNat := by
  have hd : ((2 ^ w : Nat) : Int) ∣ ((2 ^ 128 : Nat) : Int) :=
    Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow 2 (by omega))
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt, ← Int.emod_emod_of_dvd V hd,
    Int.toNat_emod (Int.emod_nonneg _ (Int.natCast_ne_zero.2 (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)))) (Int.natCast_nonneg _),
    Int.toNat_natCast]

end MulElemSound

section
open MulElemSound
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

/-- A lane of a vector register as the factor's integer: zero- or sign-extended. -/
theorem iarg_meLane (C : Ctx ld ρ σ s p) {w esz : Nat} (hw : w ≤ 64) (he : okE esz = true)
    (u : Bool) (r : BitVec 5) {k : Nat} (hk : k < 128 / esz) :
    IArg ρ w (if !u then sxT esz (rdL σ r.toNat esz k) else rdL σ r.toNat esz k)
      (NoCompiler.ISA.AArch64.Ext.MulElem.int u esz (getSimdLane (s.readVReg128 r) esz k)) := by
  have hl := rdL_V C r he hk
  have hg := getSimdLane_laneN (okE_le he) (s.readVReg128 r) k
  unfold NoCompiler.ISA.AArch64.Ext.MulElem.int
  cases u
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    have h := iarg_sx (ρ := ρ) hw he (rdL σ r.toNat esz k)
    have hs : ((rdL σ r.toNat esz k).W ρ).setWidth esz = (getSimdLane (s.readVReg128 r) esz k).setWidth esz := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hl, hg]
    rwa [hs] at h
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    apply iarg_zx
    rw [hl, hg]

theorem cov_mulElem (C : Ctx ld ρ σ s p) (d : NoCompiler.ISA.AArch64.Ext.MulElem.Instr)
    (hix : d.index.val < 128 / meEsz d) :
    Cov ρ (NoCompiler.ISA.AArch64.Ext.MulElem.exec d s) (.next { vMulElem σ d with pc := some (p + 4) }) := by
  unfold NoCompiler.ISA.AArch64.Ext.MulElem.exec
  have hw := okE_w d
  have hesz := okE_esz d
  have hw64 := okE_le hw
  apply cov_wrV C d.rd hw
  intro e he
  rw [result_eq, laneN_pack (okE_pos hw) hw64 _ (n_mul_w d)]
  by_cases hn : e < meN d
  · simp only [hn, ↓reduceIte]
    have hew := n_lt d hn
    -- the factors' lane indices are in range
    have hk : e + (if d.long && d.q then 64 / meEsz d else 0) < 128 / meEsz d := by
      revert hn
      rcases d with ⟨long, unsigned, acc, q, wide, rd, rn, rm, index⟩
      cases long <;> cases wide <;> cases q <;> simp [meN, meEsz] <;> omega
    have hX : ∀ (r : BitVec 5) (k : Nat), k < 128 / meEsz d →
        IArg ρ (meW d) ((fun t => if d.long && !d.unsigned then sxT (meEsz d) t else t) (rdL σ r.toNat (meEsz d) k))
          (NoCompiler.ISA.AArch64.Ext.MulElem.int (!d.long || d.unsigned) (meEsz d) (getSimdLane (s.readVReg128 r) (meEsz d) k)) := by
      intro r k hk'
      have := iarg_meLane C hw64 hesz (!d.long || d.unsigned) r hk'
      cases hl : d.long <;> cases hu : d.unsigned <;>
        simp only [hl, hu, Bool.not_true, Bool.not_false, Bool.or_true,
          Bool.or_false, Bool.and_true, Bool.and_false,
          Bool.false_eq_true, ite_false, ite_true] at this ⊢ <;> exact this
    have hP := (iarg_rop hw64 (hX d.rn _ hk) (hX d.rm _ hix)).2.2
    have hD : IArg ρ (meW d) (rdL σ d.rd.toNat (meW d) e) ((getSimdLane (s.readVReg128 d.rd) (meW d) e).toNat : Int) := by
      apply iarg_zx
      rw [rdL_V C d.rd hw hew, getSimdLane_laneN hw64]
    have hT : IArg ρ (meW d) (match d.acc with
        | .set => nf (.rop .mul ((fun t => if d.long && !d.unsigned then sxT (meEsz d) t else t) (rdL σ d.rn.toNat (meEsz d) (e + (if d.long && d.q then 64 / meEsz d else 0))))
            ((fun t => if d.long && !d.unsigned then sxT (meEsz d) t else t) (rdL σ d.rm.toNat (meEsz d) d.index.val)))
        | .add => nf (.rop .add (rdL σ d.rd.toNat (meW d) e) (nf (.rop .mul ((fun t => if d.long && !d.unsigned then sxT (meEsz d) t else t) (rdL σ d.rn.toNat (meEsz d) (e + (if d.long && d.q then 64 / meEsz d else 0))))
            ((fun t => if d.long && !d.unsigned then sxT (meEsz d) t else t) (rdL σ d.rm.toNat (meEsz d) d.index.val)))))
        | .sub => nf (.rop .sub (rdL σ d.rd.toNat (meW d) e) (nf (.rop .mul ((fun t => if d.long && !d.unsigned then sxT (meEsz d) t else t) (rdL σ d.rn.toNat (meEsz d) (e + (if d.long && d.q then 64 / meEsz d else 0))))
            ((fun t => if d.long && !d.unsigned then sxT (meEsz d) t else t) (rdL σ d.rm.toNat (meEsz d) d.index.val))))))
        (val d (s.readVReg128 d.rn) (s.readVReg128 d.rm) (s.readVReg128 d.rd) e) := by
      unfold val
      cases d.acc
      · exact hP
      · exact (iarg_rop hw64 hD hP).1
      · exact (iarg_rop hw64 hD hP).2.1
    unfold mulElemLane
    dsimp only
    rw [mskT_W ρ hw64]
    unfold IArg at hT
    congr 1
    rw [ofInt_mod hw64, ← hT, BitVec.toNat_setWidth]
    rfl
  · simp only [hn, ↓reduceIte]; rfl

end

end NoCompiler.ISA.AArch64.Rel
