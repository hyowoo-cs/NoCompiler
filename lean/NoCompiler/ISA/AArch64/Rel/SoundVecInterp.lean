import NoCompiler.ISA.AArch64.Rel.SoundVec

/-!
The interpreted lane terms of `VecExec.lean` (`satNarrowT`: `uqxtn`/`uqshrn`/`uqrshrn` from 16- and
32-bit lanes; `halveT`: `uhadd`/`urhadd`) against upstream's lane functions, for any word.
-/
open Arm64

namespace NoCompiler.ISA.AArch64.Rel

theorem mask128_toNat {k : Nat} (hk : k ≤ 64) : ((1#128 <<< k) - 1#128).toNat = 2 ^ k - 1 := by
  have hp : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 : (1#128 <<< k).toNat = 2 ^ k := by
    rw [BitVec.toNat_shiftLeft]
    simp only [BitVec.toNat_ofNat]
    rw [show 1 % 2 ^ 128 = 1 from rfl, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub, h1]
  simp only [BitVec.toNat_ofNat]
  omega

theorem uint_zext (W : BitVec 64) {k : Nat} (hk : k ≤ 64) :
    simdLaneUInt k (W.zeroExtend 128) = Int.ofNat (W.toNat % 2 ^ k) := by
  unfold simdLaneUInt
  simp only
  congr 1
  rw [BitVec.toNat_and, mask128_toNat hk, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le W.isLt (by decide))]

theorem rshr_nat (n sh : Nat) (r : Bool) :
    aslRShr (Int.ofNat n) sh r = Int.ofNat ((n + (if r && sh != 0 then 2 ^ (sh - 1) else 0)) / 2 ^ sh) := by
  unfold aslRShr
  by_cases h : sh = 0
  · subst h; simp
  · have : (sh == 0) = false := by simpa using h
    simp only [this, Bool.false_eq_true, ite_false, Nat.one_shiftLeft]
    cases r
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]; rfl
    · simp only [Bool.true_and, bne_iff_ne, ne_eq, h, not_false_eq_true, ite_true]; rfl

theorem usat_nat (e x : Nat) :
    aslUnsignedSat e (Int.ofNat x) = BitVec.ofNat 128 (min x (2 ^ e - 1)) := by
  unfold aslUnsignedSat
  simp only [Nat.one_shiftLeft]
  have hpos : 0 < 2 ^ e := Nat.two_pow_pos e
  simp only [Int.ofNat_eq_natCast]
  by_cases h : x ≤ 2 ^ e - 1
  · rw [if_neg (by omega), if_neg (by omega), Nat.min_eq_left h]; rfl
  · rw [if_pos (by omega), Nat.min_eq_right (by omega)]
    congr 1
    omega

open NoCompiler.Rel

theorem satNarrowT_W (ρ : Env) {e sh : Nat} (he : 2 * e ≤ 32) (hsh : sh ≤ 32) (r : Bool) (t : Tm) :
    (satNarrowT e sh r t).W ρ = BitVec.ofNat 64 ((aslUnsignedSat e (aslRShr
      (simdLaneUInt (2 * e) ((t.W ρ).zeroExtend 128)) sh r)).toNat % 2 ^ e) := by
  rw [uint_zext _ (by omega), rshr_nat, usat_nat]
  have hc : rndC r sh ≤ 2 ^ 31 := by
    unfold rndC; split
    · exact Nat.pow_le_pow_right (by omega) (by omega)
    · omega
  have hn : (t.W ρ).toNat % 2 ^ (2 * e) < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) he)
  have he2 : 2 ^ e ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 0 < 2 ^ e := Nat.two_pow_pos e
  generalize hN : (t.W ρ).toNat % 2 ^ (2 * e) = n at hn
  have hq : (n + rndC r sh) / 2 ^ sh ≤ n + rndC r sh := Nat.div_le_self _ _
  apply BitVec.eq_of_toNat_eq
  simp only [satNarrowT, Tm.W_rop, Tm.W_sh, Tm.W_lit, evalR, evalSh, mskT_W ρ (show 2 * e ≤ 64 by omega), hN]
  rw [show (if r && sh != 0 then 2 ^ (sh - 1) else 0) = rndC r sh from rfl]
  have hmin : min ((n + rndC r sh) / 2 ^ sh) (2 ^ e - 1) < 2 ^ e := by omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat (w := 128), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hmin (by omega)),
    Nat.mod_eq_of_lt hmin, Nat.mod_eq_of_lt (by omega)]
  split
  · rename_i hlt
    rw [BitVec.ult_iff_lt, BitVec.lt_def] at hlt
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at hlt ⊢
    rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (a := rndC r sh) (by omega),
      Nat.mod_eq_of_lt (a := n + rndC r sh) (by omega)] at hlt ⊢
    rw [Nat.mod_eq_of_lt (a := 2 ^ e - 1) (by omega)] at hlt
    omega
  · rename_i hlt
    rw [BitVec.ult_iff_lt, BitVec.lt_def] at hlt
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at hlt ⊢
    rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (a := rndC r sh) (by omega),
      Nat.mod_eq_of_lt (a := n + rndC r sh) (by omega)] at hlt
    rw [Nat.mod_eq_of_lt (a := 2 ^ e - 1) (by omega)] at hlt ⊢
    omega


theorem intLane_nat {e : Nat} (he : e ≤ 64) (k : Nat) :
    (intToSimdLane e (Int.ofNat k)).toNat = k % 2 ^ 128 % 2 ^ e := by
  unfold intToSimdLane
  rw [BitVec.toNat_and, mask128_toNat he, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Int.ofNat_eq_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat]

theorem halveT_W (ρ : Env) {e : Nat} (he : e ≤ 32) (r : Bool) (a b : Tm) :
    (halveT e r a b).W ρ = BitVec.ofNat 64 ((intToSimdLane e (aslRShr
      (simdLaneUInt e ((a.W ρ).zeroExtend 128) + simdLaneUInt e ((b.W ρ).zeroExtend 128)) 1 r)).toNat % 2 ^ e) := by
  rw [uint_zext _ (by omega), uint_zext _ (by omega)]
  have hx : (a.W ρ).toNat % 2 ^ e < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) he)
  have hy : (b.W ρ).toNat % 2 ^ e < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) he)
  have he2 : 2 ^ e ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) he
  rw [show Int.ofNat ((a.W ρ).toNat % 2 ^ e) + Int.ofNat ((b.W ρ).toNat % 2 ^ e) =
    Int.ofNat ((a.W ρ).toNat % 2 ^ e + (b.W ρ).toNat % 2 ^ e) from rfl, rshr_nat, intLane_nat (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [halveT, Tm.W_rop, Tm.W_sh, Tm.W_lit, evalR, evalSh, mskT_W ρ (show e ≤ 64 by omega),
    BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hxe : (a.W ρ).toNat % 2 ^ e < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hye : (b.W ρ).toNat % 2 ^ e < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos _)
  generalize (a.W ρ).toNat % 2 ^ e = x at *
  generalize (b.W ρ).toNat % 2 ^ e = y at *
  have h0 : (x + y) / 2 < 2 ^ e := by omega
  have h1 : (x + y + 1) / 2 < 2 ^ e := by omega
  have h0' : (x + y) / 2 < 2 ^ 128 := by omega
  have h1' : (x + y + 1) / 2 < 2 ^ 128 := by omega
  cases r
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero, Nat.pow_one,
      Nat.mod_eq_of_lt h0', Nat.mod_eq_of_lt h0]
    have z : (0 : BitVec 64).toNat = 0 := rfl
    have o : (1 : BitVec 64).toNat = 1 := rfl
    simp only [z, o]; omega
  · simp only [Bool.true_and, bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, ite_true, Nat.pow_one,
      Nat.sub_self, Nat.pow_zero, Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h1]
    have z : (0 : BitVec 64).toNat = 0 := rfl
    have o : (1 : BitVec 64).toNat = 1 := rfl
    simp only [z, o]; omega

end NoCompiler.ISA.AArch64.Rel
