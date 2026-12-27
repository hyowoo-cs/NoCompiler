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

theorem tm_W_ite (ρ : Env) (c x y : Tm) :
    (Tm.ite c x y).W ρ = if c.B ρ then x.W ρ else y.W ρ := by
  have he : (Tm.ite c x y).eval ρ = if (c.eval ρ).B then x.eval ρ else y.eval ρ := rfl
  unfold Tm.W Tm.B
  rw [he]
  split <;> rfl

theorem int_ofNat_max (x y : Nat) : max (Int.ofNat x) (Int.ofNat y) = Int.ofNat (max x y) := by
  simp only [Int.ofNat_eq_natCast]; omega

theorem int_ofNat_min (x y : Nat) : min (Int.ofNat x) (Int.ofNat y) = Int.ofNat (min x y) := by
  simp only [Int.ofNat_eq_natCast]; omega

theorem ofNat_lt_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x < BitVec.ofNat 64 y) ↔ x < y := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem zext128_toNat (W : BitVec 64) : (W.zeroExtend 128).toNat = W.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le W.isLt (by decide))]

theorem intLane_toNat {e : Nat} (he : e ≤ 64) (v : Int) :
    (intToSimdLane e v).toNat = (v % 2 ^ 128).toNat % 2 ^ e := by
  unfold intToSimdLane
  rw [BitVec.toNat_and, mask128_toNat he, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofInt]
  norm_cast

/-- A signed lane of a zero-extended word, for the lane sizes of `vlaneMM`. -/
theorem sint_zext (W : BitVec 64) {e : Nat} (he : e = 8 ∨ e = 16 ∨ e = 32) :
    simdLaneSInt e (W.zeroExtend 128) = if 2 ^ (e - 1) ≤ W.toNat % 2 ^ e
      then (W.toNat % 2 ^ e : Int) - 2 ^ e else (W.toNat % 2 ^ e : Int) := by
  have he64 : e ≤ 64 := by omega
  unfold simdLaneSInt
  simp only [uint_zext W he64, BitVec.getLsbD_setWidth, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
    Nat.one_shiftLeft, Int.ofNat_eq_natCast]
  rcases he with rfl | rfl | rfl <;> ((repeat' split) <;> simp only [zext128_toNat, Nat.reduceSub, Nat.reducePow, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true, Bool.false_eq_true, Bool.and_true, Bool.true_and, Nat.lt_irrefl, ite_true, ite_false] at * <;> omega)

/-- `x ^^^ 2^(e-1)` of a word and of its zero extension. -/
theorem flip_toNat (W : BitVec 64) {e : Nat} (he : 1 ≤ e ∧ e ≤ 64) :
    (W.zeroExtend 128 ^^^ (1#128 <<< (e - 1))).toNat = (W ^^^ BitVec.ofNat 64 (2 ^ (e - 1))).toNat := by
  have hp : 2 ^ (e - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [BitVec.toNat_xor, BitVec.toNat_xor, zext128_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]
  simp only [show (1 : Nat) % 2 ^ 128 = 1 from rfl, Nat.one_shiftLeft]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hp (by decide))]

theorem ult_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- The order key `(x + 2^(e-1)) mod 2^e` orders words as their signed `e`-bit lanes. -/
theorem skey_lt (A B : BitVec 64) {e : Nat} (he3 : e = 8 ∨ e = 16 ∨ e = 32) :
    (A.toNat + 2 ^ (e - 1)) % 2 ^ 64 % 2 ^ e < (B.toNat + 2 ^ (e - 1)) % 2 ^ 64 % 2 ^ e ↔
      simdLaneSInt e (A.zeroExtend 128) < simdLaneSInt e (B.zeroExtend 128) := by
  have hA := A.isLt
  have hB := B.isLt
  rw [sint_zext A he3, sint_zext B he3]
  rcases he3 with rfl | rfl | rfl <;> (split <;> split <;> omega)

theorem sint_inj (A B : BitVec 64) {e : Nat} (he3 : e = 8 ∨ e = 16 ∨ e = 32)
    (h : simdLaneSInt e (A.zeroExtend 128) = simdLaneSInt e (B.zeroExtend 128)) :
    A.toNat % 2 ^ e = B.toNat % 2 ^ e := by
  rw [sint_zext A he3, sint_zext B he3] at h
  rcases he3 with rfl | rfl | rfl <;> (split at h <;> split at h <;> omega)

theorem sint_lane (A : BitVec 64) {e : Nat} (he3 : e = 8 ∨ e = 16 ∨ e = 32) :
    (intToSimdLane e (simdLaneSInt e (A.zeroExtend 128))).toNat % 2 ^ e = A.toNat % 2 ^ e := by
  rw [intLane_toNat (by omega), sint_zext A he3]
  rcases he3 with rfl | rfl | rfl <;> (split <;> omega)

/-- `smax`/`smin` (ops 15/17) on two words: the order key against upstream's `Int` lanes. -/
theorem sminmax_eq (A B : BitVec 64) {e : Nat} (he3 : e = 8 ∨ e = 16 ∨ e = 32) (isMax : Bool) :
    (if BitVec.ult (BitVec.ofNat 64 ((A + BitVec.ofNat 64 (2 ^ (e - 1))).toNat % 2 ^ e))
        (BitVec.ofNat 64 ((B + BitVec.ofNat 64 (2 ^ (e - 1))).toNat % 2 ^ e))
      then BitVec.ofNat 64 ((if isMax then B else A).toNat % 2 ^ e)
      else BitVec.ofNat 64 ((if isMax then A else B).toNat % 2 ^ e)) =
    BitVec.ofNat 64 ((intToSimdLane e ((if isMax then max else min)
      (simdLaneSInt e (A.zeroExtend 128)) (simdLaneSInt e (B.zeroExtend 128)))).toNat % 2 ^ e) := by
  have he : e ≤ 64 := by omega
  have hpe : 2 ^ e ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) he
  have hp1 : 2 ^ (e - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hkA : (A + BitVec.ofNat 64 (2 ^ (e - 1))).toNat % 2 ^ e < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hpe
  have hkB : (B + BitVec.ofNat 64 (2 ^ (e - 1))).toNat % 2 ^ e < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hpe
  rw [ult_ofNat hkA hkB, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp1]
  have hk := skey_lt A B he3
  have hi := sint_inj A B he3
  cases isMax <;> simp only [ite_true, ite_false, Bool.false_eq_true, Int.max_def, Int.min_def] <;>
    by_cases hle : simdLaneSInt e (A.zeroExtend 128) ≤ simdLaneSInt e (B.zeroExtend 128) <;>
    simp only [hle, ite_true, ite_false, sint_lane A he3, sint_lane B he3] <;>
    (by_cases hkc : (A.toNat + 2 ^ (e - 1)) % 2 ^ 64 % 2 ^ e < (B.toNat + 2 ^ (e - 1)) % 2 ^ 64 % 2 ^ e <;>
      simp only [hkc, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;>
      have h1 := hk.1 <;> have h2 := hk.2 <;>
      first | rfl | (exfalso; omega) | (congr 1; exact hi (by omega)) | (congr 1; exact (hi (by omega)).symm))
/-- `umax`/`umin` (ops 16/18) on two words. -/
theorem uminmax_eq (A B : BitVec 64) {e : Nat} (he : e ≤ 64) (isMax : Bool) :
    (if BitVec.ult (BitVec.ofNat 64 (A.toNat % 2 ^ e)) (BitVec.ofNat 64 (B.toNat % 2 ^ e))
      then BitVec.ofNat 64 ((if isMax then B else A).toNat % 2 ^ e)
      else BitVec.ofNat 64 ((if isMax then A else B).toNat % 2 ^ e)) =
    BitVec.ofNat 64 ((intToSimdLane e ((if isMax then max else min)
      (simdLaneUInt e (A.zeroExtend 128)) (simdLaneUInt e (B.zeroExtend 128)))).toNat % 2 ^ e) := by
  have hpe : 2 ^ e ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) he
  have hx : A.toNat % 2 ^ e < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hy : B.toNat % 2 ^ e < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [uint_zext A he, uint_zext B he, ult_ofNat (by omega) (by omega)]
  cases isMax <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    simp only [int_ofNat_max, int_ofNat_min, intLane_nat he, BitVec.toNat_ofNat] <;>
    simp (disch := omega) only [Nat.mod_eq_of_lt] <;>
    ((repeat' split) <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at * <;> congr 1 <;> omega)

/-- One step of `smaxv`/`umaxv`/`sminv`/`uminv` (ops 19–22, `bestStep`): `ite` of the (flipped) words. -/
theorem best_eq (A B : BitVec 64) {e : Nat} (he : 1 ≤ e ∧ e ≤ 64) (isMin u : Bool) :
    let key := fun (W : BitVec 64) => if u then W else W ^^^ BitVec.ofNat 64 (2 ^ (e - 1))
    BitVec.ofNat 64 ((if (if isMin then BitVec.ult (key B) (key A) else BitVec.ult (key A) (key B))
        then B else A).toNat % 2 ^ e) =
    BitVec.ofNat 64 ((bestStep isMin u e (A.zeroExtend 128) (B.zeroExtend 128)).toNat % 2 ^ e) := by
  intro key
  have hk : ∀ W V : BitVec 64, BitVec.ult (key W) (key V) =
      BitVec.ult ((if u then W.zeroExtend 128 else W.zeroExtend 128 ^^^ (1#128 <<< (e - 1))))
        ((if u then V.zeroExtend 128 else V.zeroExtend 128 ^^^ (1#128 <<< (e - 1)))) := by
    intro W V
    cases u <;> simp only [key, ite_true, ite_false, Bool.false_eq_true, BitVec.ult, zext128_toNat,
      flip_toNat _ he]
  unfold bestStep
  simp only [hk]
  cases isMin <;> cases u <;> simp only [ite_true, ite_false, Bool.false_eq_true, apply_ite BitVec.toNat, zext128_toNat]

private theorem q31_bound (x y : BitVec 32) :
    -4611686018427387904 ≤ x.toInt * y.toInt ∧
    x.toInt * y.toInt ≤ 4611686018427387904 := by
  have lx := BitVec.le_toInt x
  have hx := @BitVec.toInt_lt 32 x
  have ly := BitVec.le_toInt y
  have hy := @BitVec.toInt_lt 32 y
  by_cases s : y.toInt ≥ 0
  · have := Int.mul_le_mul_of_nonneg_right lx s
    have := Int.mul_le_mul_of_nonneg_right (show x.toInt ≤ 2147483647 by omega) s
    omega
  · have l := Int.mul_le_mul_of_nonneg_right lx (show 0 ≤ -y.toInt by omega)
    have u := Int.mul_le_mul_of_nonneg_right (show x.toInt ≤ 2147483647 by omega)
      (show 0 ≤ -y.toInt by omega)
    simp only [Int.mul_neg] at l u
    omega

private theorem q31_sint (x : Word) :
    simdLaneSInt 32 (x.zeroExtend 128) = (x.setWidth 32).toInt := by
  rw [sint_zext x (by decide), BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
  split <;> split <;> omega

private theorem q31_sx (x : BitVec 32) : (x.signExtend 64).toInt = x.toInt := by
  have := BitVec.le_toInt x
  have := @BitVec.toInt_lt 32 x
  rw [BitVec.toInt_signExtend, show min 64 32 = 32 by rfl, Int.bmod_eq_of_le] <;> omega

private theorem q31_word (x y : BitVec 32) :
    let hi := ((x.signExtend 64 * y.signExtend 64 + 0x40000000#64).sshiftRight 31)
    let r := if hi.slt 0x7fffffff then hi else 0x7fffffff
    r.toNat % 2^32 =
      (aslSignedSat 32 (aslRShr (2 * x.toInt * y.toInt) 32 true)).toNat % 2^32 := by
  intro hi r
  have hp := q31_bound x y
  have hh : hi.toInt = (x.toInt * y.toInt + 1073741824) / 2147483648 := by
    unfold hi
    rw [BitVec.toInt_sshiftRight, BitVec.toInt_add, BitVec.toInt_mul, q31_sx, q31_sx,
      Int.bmod_eq_of_le (n := x.toInt * y.toInt) (by omega) (by omega)]
    change (x.toInt * y.toInt + 1073741824).bmod (2^64) >>> 31 = _
    rw [Int.bmod_eq_of_le (by omega) (by omega), Int.shiftRight_eq_div_pow]
    rfl
  have hr := BitVec.toInt_eq_toNat_cond hi
  rw [Int.mul_assoc]
  let z := (2 * (x.toInt * y.toInt) + 2147483648) / 4294967296
  change r.toNat % 2^32 = (intToSimdLane 32 (if z > 2147483647 then 2147483647
    else if z < -2147483648 then -2147483648 else z)).toNat % 2^32
  rw [intLane_toNat (by decide)]
  unfold r z
  simp only [BitVec.slt_iff_toInt_lt]
  change (if hi.toInt < 2147483647 then hi else 2147483647#64).toNat % 2^32 = _
  have hc : (2147483647#64).toNat = 2147483647 := rfl
  split <;> (repeat' split) <;> omega

private theorem q31_addw (ρ : Env) (a : Tm) :
    (Tm.rwop .addw a (.lit 0)).W ρ = ((a.W ρ).setWidth 32).signExtend 64 := by
  change ((BitVec.setWidth 32 (a.W ρ)) + 0#32).signExtend 64 = _
  rw [BitVec.add_zero]

theorem rdm32T_W (ρ : Env) (a b : Tm) (sh : Nat) :
    (rdm32T a b).W ρ = BitVec.ofNat 64 ((vlaneR 23 32 sh ((a.W ρ).zeroExtend 128)
      ((b.W ρ).zeroExtend 128)).toNat % 2^32) := by
  unfold rdm32T
  rw [mskT_W ρ (by decide)]
  simp only [Tm.W_rop, Tm.W_sh, q31_addw, Tm.W_lit, evalR, evalSh,
    vlaneR, q31_sint]
  exact congrArg (BitVec.ofNat 64) (q31_word ((a.W ρ).setWidth 32) ((b.W ρ).setWidth 32))

/-- The exact min/max lanes (`vlaneMM`) are upstream's lane functions. -/
theorem vlaneMM_W (ρ : Env) {op size : Nat} (sh : Nat) (hs : size < 4) {a b t : Tm}
    (h : vlaneMM op size a b = some t) :
    t.W ρ = BitVec.ofNat 64 ((vlaneR op (8 <<< size) sh ((a.W ρ).zeroExtend 128)
      ((b.W ρ).zeroExtend 128)).toNat % 2 ^ (8 <<< size)) := by
  unfold vlaneMM at h
  split at h
  case isFalse => cases h
  rename_i hs3
  have he3 : 8 <<< size = 8 ∨ 8 <<< size = 16 ∨ 8 <<< size = 32 := by
    rcases (show size = 0 ∨ size = 1 ∨ size = 2 by omega) with h | h | h <;> subst h <;> decide
  generalize heq : 8 <<< size = e at *
  have he : e ≤ 64 := by omega
  have he1 : 1 ≤ e ∧ e ≤ 64 := by omega
  have hpe : 2 ^ e ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) he
  have hm : ∀ t : Tm, (mskT e t).W ρ = BitVec.ofNat 64 ((t.W ρ).toNat % 2 ^ e) := mskT_W ρ he
  by_cases h15 : op = 15
  · subst h15; simp at h; subst h
    rw [tm_W_ite, Tm.B_br]
    simp only [sKeyT, evalBr, hm, Tm.W_rop, evalR, Tm.W_lit, vlaneR]
    exact sminmax_eq _ _ he3 true
  by_cases h16 : op = 16
  · subst h16; simp at h; subst h
    rw [tm_W_ite, Tm.B_br]
    simp only [evalBr, hm, vlaneR]
    exact uminmax_eq _ _ he true
  by_cases h17 : op = 17
  · subst h17; simp at h; subst h
    rw [tm_W_ite, Tm.B_br]
    simp only [sKeyT, evalBr, hm, Tm.W_rop, evalR, Tm.W_lit, vlaneR]
    exact sminmax_eq _ _ he3 false
  by_cases h18 : op = 18
  · subst h18; simp at h; subst h
    rw [tm_W_ite, Tm.B_br]
    simp only [evalBr, hm, vlaneR]
    exact uminmax_eq _ _ he false
  by_cases h19 : op = 19
  · subst h19; simp at h; subst h
    rw [hm, tm_W_ite, Tm.B_br]
    simp only [sFlipT, evalBr, Tm.W_rop, evalR, Tm.W_lit, vlaneR]
    rw [← best_eq _ _ he1 false false]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    try rfl
  by_cases h20 : op = 20
  · subst h20; simp at h; subst h
    rw [hm, tm_W_ite, Tm.B_br]
    simp only [evalBr, vlaneR]
    rw [← best_eq _ _ he1 false true]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    try rfl
  by_cases h21 : op = 21
  · subst h21; simp at h; subst h
    rw [hm, tm_W_ite, Tm.B_br]
    simp only [sFlipT, evalBr, Tm.W_rop, evalR, Tm.W_lit, vlaneR]
    rw [← best_eq _ _ he1 true false]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    try rfl
  by_cases h22 : op = 22
  · subst h22; simp at h; subst h
    rw [hm, tm_W_ite, Tm.B_br]
    simp only [evalBr, vlaneR]
    rw [← best_eq _ _ he1 true true]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    try rfl
  by_cases h23 : op = 23 ∧ size = 2
  · obtain ⟨rfl, rfl⟩ := h23
    simp at h; subst h
    subst e
    exact rdm32T_W ρ a b sh
  exfalso; simp_all

end NoCompiler.ISA.AArch64.Rel
