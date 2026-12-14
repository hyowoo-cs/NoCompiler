import NoCompiler.ISA.AArch64.Rel.SoundVecShift

/-!
`ushl`/`sshl` by a register (`vShlReg`): upstream's lane function (`shlF`, the lambda of
`simdThreeSame` opcode `01000`) restated in bit-vector operations, the lane term's value
(`shlRegT_W`), the two equal for 8-, 16- and 32-bit lanes (`shl_lane`: by the shift byte, bit by bit).
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

/-- Upstream's lane function (`execInst`, `simdThreeSame` opcode `01000`). -/
def shlF (u : Bool) (esize : Nat) (a b : BitVec 128) : BitVec 128 :=
  let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
  let shByte : BitVec 8 := b.truncate 8
  let shInt : Int := shByte.toInt
  if shInt >= 0 then
    let amt := shInt.toNat
    if amt >= esize then 0#128 else (a <<< amt) &&& laneMask
  else
    let amt := (-shInt).toNat
    if u || !a.getLsbD (esize - 1) then
      if amt >= esize then 0#128 else a >>> amt
    else
      if amt >= esize then laneMask
      else ((a >>> amt) ||| (laneMask <<< (esize - amt))) &&& laneMask

/-- The value of `shlRegT u e a b` (`shlRegT_W`). -/
def shlW (u : Bool) (e : Nat) (x y : Word) : Word :=
  let mask : Word := BitVec.ofNat 64 (2 ^ e - 1)
  let b8 := y &&& 0xff#64
  let n := (0#64 - y) &&& 0xff#64
  let L := bif b8.ult (BitVec.ofNat 64 e) then (x <<< (b8.toNat % 64)) &&& mask else 0#64
  let R := if u then (bif n.ult (BitVec.ofNat 64 e) then x >>> (n.toNat % 64) else 0#64)
    else ((((x <<< (64 - e)).sshiftRight (64 - e)).sshiftRight
      ((bif n.ult 64#64 then n else 63#64).toNat % 64)) &&& mask)
  bif (y &&& 0x80#64) != 0#64 then R else L

theorem shlF_bv (u : Bool) (e : Nat) (a b : BitVec 128) : shlF u e a b =
    (let laneMask : BitVec 128 := (1#128 <<< e) - 1#128
     let s8 : BitVec 8 := b.truncate 8
     if s8.msb = false then
       (if s8.toNat ≥ e then 0#128 else (a <<< s8.toNat) &&& laneMask)
     else
       let amt := (0#8 - s8).toNat
       if u || !a.getLsbD (e - 1) then
         if amt >= e then 0#128 else a >>> amt
       else
         if amt >= e then laneMask
         else ((a >>> amt) ||| (laneMask <<< (e - amt))) &&& laneMask) := by
  unfold shlF
  simp only
  generalize hs : b.truncate 8 = s8
  cases hm : s8.msb
  · have ht : s8.toInt = s8.toNat := by rw [BitVec.toInt_eq_msb_cond, hm]; rfl
    rw [ht]
    simp
  · have h128 : s8.toNat ≥ 128 := by
      have := BitVec.msb_eq_true_iff_two_mul_ge (x := s8) |>.mp hm; omega
    have hlt := s8.isLt
    have ht : s8.toInt = (s8.toNat : Int) - 256 := by rw [BitVec.toInt_eq_msb_cond, hm, if_pos rfl]; rfl
    have h1 : (0#8 - s8).toNat = 256 - s8.toNat := by
      rw [BitVec.toNat_sub]
      show (2 ^ 8 - s8.toNat + 0) % 2 ^ 8 = _
      omega
    have hamt : (-((s8.toNat : Int) - 256)).toNat = (0#8 - s8).toNat := by rw [h1]; omega
    rw [ht, if_neg (by omega), hamt, if_neg (show ¬ (true = false) by decide)]

theorem ofNat_mod_eq (Z : BitVec 128) (e : Nat) (he : e ≤ 64) :
    BitVec.ofNat 64 (Z.toNat % 2 ^ e) = (Z.setWidth e).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have : Z.toNat % 2 ^ e < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) he)
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt this]

theorem ge_bv (k : BitVec 8) {e : Nat} (he : e < 256) : (k.toNat ≥ e) = (BitVec.ofNat 8 e ≤ k) := by
  apply propext; rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he]

theorem sub_bv (k : BitVec 8) {e : Nat} (he : e < 256) (h : ¬ k.toNat ≥ e) :
    e - k.toNat = (BitVec.ofNat 8 e - k).toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he]
  have := k.isLt; omega

/-- `shlF`, all in bit-vector operations. -/
theorem shlF_bv2 (u : Bool) {e : Nat} (he : e < 256) (a b : BitVec 128) : shlF u e a b =
    (let M : BitVec 128 := (1#128 <<< e) - 1#128
     let s8 : BitVec 8 := b.truncate 8
     let n8 := 0#8 - s8
     if s8.msb = false then (if BitVec.ofNat 8 e ≤ s8 then 0#128 else (a <<< s8) &&& M)
     else if u || !a.getLsbD (e - 1) then (if BitVec.ofNat 8 e ≤ n8 then 0#128 else a >>> n8)
     else if BitVec.ofNat 8 e ≤ n8 then M
     else ((a >>> n8) ||| (M <<< (BitVec.ofNat 8 e - n8))) &&& M) := by
  rw [shlF_bv]
  simp only [ge_bv _ he]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rename_i h
        simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
        rw [← sub_bv _ he (by rw [ge_bv _ he]; exact h)]

theorem and63 (k : BitVec 64) : k.toNat % 64 = (k &&& 63#64).toNat := by
  rw [BitVec.toNat_and]
  show _ = k.toNat &&& (2 ^ 6 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem and255 (y : BitVec 64) : y &&& 255#64 = BitVec.ofNat 64 (y.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (255 : Nat) % 2 ^ 64 = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have := Nat.mod_lt y.toNat (show 256 > 0 by decide); omega

theorem and128_ne (y : BitVec 64) : (y &&& 128#64 != 0#64) = decide (128 ≤ y.toNat % 256) := by
  have e : y &&& 128#64 = (y &&& 255#64) &&& 128#64 := by
    rw [BitVec.and_assoc]; rfl
  rw [e, and255]
  have hk := Nat.mod_lt y.toNat (show 256 > 0 by decide)
  generalize y.toNat % 256 = k at hk ⊢
  revert k
  set_option maxRecDepth 100000 in decide

theorem neg255 (y : BitVec 64) : (0#64 - y &&& 255#64) = BitVec.ofNat 64 ((256 - y.toNat % 256) % 256) := by
  rw [and255]; congr 1
  rw [BitVec.toNat_sub]; simp; have := y.isLt; omega

theorem trunc8 (y : BitVec 64) : BitVec.truncate 8 (BitVec.setWidth 128 y) = BitVec.ofNat 8 (y.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]




theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem toNat_ofNat_lt {a : Nat} (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

/-- shlW with the lane's low byte `k` as a number. -/
theorem shlW_k (u : Bool) (e : Nat) (he : e ≤ 32) (x y : Word) :
    shlW u e x y =
      (if y.toNat % 256 < 128 then
         (if y.toNat % 256 < e then (x <<< (y.toNat % 256)) &&& BitVec.ofNat 64 (2 ^ e - 1) else 0#64)
       else if u then (if 256 - y.toNat % 256 < e then x >>> (256 - y.toNat % 256) else 0#64)
       else (((x <<< (64 - e)).sshiftRight (64 - e)).sshiftRight (min (256 - y.toNat % 256) 63))
         &&& BitVec.ofNat 64 (2 ^ e - 1)) := by
  have hk := Nat.mod_lt y.toNat (show 256 > 0 by decide)
  simp only [shlW]
  rw [and128_ne, neg255, and255]
  have e64 : e < 2 ^ 64 := by omega
  by_cases h : 128 ≤ y.toNat % 256
  · have hn : (256 - y.toNat % 256) % 256 = 256 - y.toNat % 256 := Nat.mod_eq_of_lt (by omega)
    rw [hn, if_neg (show ¬ y.toNat % 256 < 128 by omega)]
    simp only [h, decide_true, cond_true]
    have hn64 : (256 - y.toNat % 256) < 2 ^ 64 := by omega
    cases u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (64#64) = BitVec.ofNat 64 64 from rfl, ult_ofNat hn64 (by decide)]
      by_cases h64 : 256 - y.toNat % 256 < 64
      · simp only [h64, decide_true, cond_true, toNat_ofNat_lt hn64, Nat.mod_eq_of_lt h64,
          Nat.min_eq_left (show 256 - y.toNat % 256 ≤ 63 by omega)]
      · simp only [h64, decide_false, cond_false, Nat.min_eq_right (show 63 ≤ 256 - y.toNat % 256 by omega)]
        rfl
    · simp only [↓reduceIte]
      rw [ult_ofNat hn64 e64]
      by_cases hne : 256 - y.toNat % 256 < e
      · simp only [hne, decide_true, cond_true, if_true, toNat_ofNat_lt hn64,
          Nat.mod_eq_of_lt (show 256 - y.toNat % 256 < 64 by omega)]
      · simp only [hne, decide_false, cond_false, if_false]
  · rw [if_pos (show y.toNat % 256 < 128 by omega)]
    simp only [h, decide_false, cond_false]
    have hk64 : y.toNat % 256 < 2 ^ 64 := by omega
    rw [ult_ofNat hk64 e64]
    by_cases hke : y.toNat % 256 < e
    · simp only [hke, decide_true, cond_true, if_true, toNat_ofNat_lt hk64,
        Nat.mod_eq_of_lt (show y.toNat % 256 < 64 by omega)]
    · simp only [hke, decide_false, cond_false, if_false]

theorem lm128 {e : Nat} (he : e < 128) : (1#128 <<< e) - 1#128 = BitVec.ofNat 128 (2 ^ e - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hp : 2 ^ e < 2 ^ 128 := Nat.pow_lt_pow_right (by decide) he
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq, Nat.one_mod_eq_one.mpr (show 2 ^ 128 ≠ 1 by decide), Nat.one_mul]
  rw [Nat.mod_eq_of_lt hp]
  generalize 2 ^ e = P at hp h1 ⊢
  rw [Nat.mod_eq_of_lt (show P - 1 < 2 ^ 128 by omega)]
  have : (2 ^ 128 - 1 % 2 ^ 128 + P) = (P - 1) + 2 ^ 128 := by
    rw [Nat.one_mod_eq_one.mpr (by decide)]; omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem getLsbD_mask {w e i : Nat} (he : e ≤ w) :
    (BitVec.ofNat w (2 ^ e - 1)).getLsbD i = (decide (i < w) && decide (i < e)) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]

theorem msb8 {k : Nat} (hk : k < 256) : (BitVec.ofNat 8 k).msb = decide (128 ≤ k) := by
  have ht : (BitVec.ofNat 8 k).toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hk
  cases h : (BitVec.ofNat 8 k).msb
  · have := (BitVec.msb_eq_false_iff_two_mul_lt (x := BitVec.ofNat 8 k)).mp h
    rw [ht] at this; exact (decide_eq_false (by omega)).symm
  · have := (BitVec.msb_eq_true_iff_two_mul_ge (x := BitVec.ofNat 8 k)).mp h
    rw [ht] at this; exact (decide_eq_true (by omega)).symm

theorem trunc8' (y : BitVec 64) : BitVec.truncate 8 (BitVec.setWidth 128 y) = BitVec.ofNat 8 (y.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

theorem neg8 {k : Nat} (hk : k < 256) (h : 128 ≤ k) : (0#8 - BitVec.ofNat 8 k).toNat = 256 - k := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  show (2 ^ 8 - k % 2 ^ 8 + 0) % 2 ^ 8 = _
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 8 by omega)]; omega

theorem hi_false {x : BitVec 64} {e : Nat} (hx : x.toNat < 2 ^ e) {j : Nat} (hj : e ≤ j) :
    x.getLsbD j = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj))

theorem shl_laneK (u : Bool) {e : Nat} (he : e = 8 ∨ e = 16 ∨ e = 32) (x y : BitVec 64)
    (hx : x.toNat < 2 ^ e) :
    shlW u e x y = BitVec.ofNat 64 ((shlF u e (x.setWidth 128) (y.setWidth 128)).toNat % 2 ^ e) := by
  have he32 : e ≤ 32 := by omega
  have he0 : 0 < e := by omega
  rw [shlW_k u e he32, shlF_bv, ofNat_mod_eq _ _ (by omega), trunc8', lm128 (by omega)]
  have hk := Nat.mod_lt y.toNat (show 256 > 0 by decide)
  generalize y.toNat % 256 = k at hk ⊢
  have hxb := fun j (hj : e ≤ j) => hi_false hx hj
  dsimp only
  rw [msb8 hk]
  by_cases h : k < 128
  · simp only [show decide (128 ≤ k) = false from decide_eq_false (by omega), if_pos h, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 8 by omega)]
    by_cases hke : k < e
    · simp only [hke, ↓reduceIte, if_neg (show ¬ k ≥ e by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, getLsbD_mask (show e ≤ 64 by omega),
        getLsbD_mask (show e ≤ 128 by omega)]
      by_cases hie : i < e <;> by_cases hik : i < k <;>
        simp [hie, hi, hik, Nat.testBit_two_pow_sub_one, show i < 128 by omega,
          show i - k < 128 by omega]
    · simp only [hke, ↓reduceIte, if_pos (show k ≥ e by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  · simp only [show decide (128 ≤ k) = true from decide_eq_true (by omega), if_neg h, neg8 hk (by omega),
      Bool.true_eq_false, ↓reduceIte]
    have hn1 : 1 ≤ 256 - k := by omega
    have hn2 : 256 - k ≤ 128 := by omega
    generalize 256 - k = n at hn1 hn2 ⊢
    have hxe : (BitVec.setWidth 128 x).getLsbD (e - 1) = x.getLsbD (e - 1) := by
      simp [BitVec.getLsbD_setWidth]; omega
    rw [hxe]
    cases u <;> cases hb : x.getLsbD (e - 1) <;> by_cases hne : n < e <;>
      simp only [hne, hb, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, ge_iff_le, show (e ≤ n) = ¬ (n < e) from propext Nat.not_lt.symm,
        not_true_eq_false, not_false_eq_true] <;>
      apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_and, getLsbD_mask (show e ≤ 64 by omega),
        getLsbD_mask (show e ≤ 128 by omega), BitVec.msb_sshiftRight, BitVec.msb_shiftLeft, BitVec.getLsbD_zero] <;>
      simp [hi, show i < 128 by omega] <;>
      (try simp only [BitVec.getMsbD, show 64 - 1 - (64 - e) = e - 1 by omega, hb,
        show 64 - e < 64 by omega, decide_true, Bool.true_and]) <;>
      by_cases hm : n ≤ 63 <;> by_cases h1 : i < e <;>
      simp (disch := omega) only [hm, h1, Nat.min_def, if_true, if_false, ↓reduceIte, decide_eq_true,
        decide_eq_false, hxb, hb, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true,
        Bool.not_false, Bool.and_self, Bool.false_eq_true, imp_false, not_false_eq_true, ite_true, ite_false,
        decide_true, decide_false]
    all_goals (repeat' split) <;> (try rw [hxb _ (by omega)]) <;> (try simp (disch := omega) [decide_eq_true, decide_eq_false]) <;> (try omega)

theorem shl_lane (u : Bool) {e : Nat} (he : e = 8 ∨ e = 16 ∨ e = 32) (x y : BitVec 64)
    (hx : x.toNat < 2 ^ e) (_hy : y.toNat < 2 ^ e) :
    shlW u e x y = BitVec.ofNat 64 ((shlF u e (x.setWidth 128) (y.setWidth 128)).toNat % 2 ^ e) :=
  shl_laneK u he x y hx

theorem W_ite' (ρ : Env) (c a b : Tm) : (Tm.ite c a b).W ρ = bif c.B ρ then a.W ρ else b.W ρ := by
  unfold Tm.W Tm.B
  show (if (c.eval ρ).B = true then a.eval ρ else b.eval ρ).W = _
  cases (c.eval ρ).B <;> rfl

theorem shlRegT_W (ρ : Env) (u : Bool) (e : Nat) (a b : Tm) :
    (shlRegT u e a b).W ρ = shlW u e (a.W ρ) (b.W ρ) := by
  cases u <;> simp only [shlRegT, shlW, W_ite', Tm.W_rop, Tm.W_lit, Tm.B_br, Tm.W_sh, evalR, evalSh,
    evalBr, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem exec_shl (q u : Bool) (size : BitVec 2) (rm rn rd : BitVec 5) (s : Arm64.State)
    (hs : size ≠ 3#2) :
    exec (.simdThreeSame q u size rm 0b01000#5 rn rd) s =
      (s.writeVReg128 rd (zipSimdLanes q (8 <<< size.toNat) (s.readVReg128 rn) (s.readVReg128 rm)
        (shlF u (8 <<< size.toNat)))).advancePC := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hs
    | (cases q <;> cases u <;> rfl)

end NoCompiler.ISA.AArch64.Rel
