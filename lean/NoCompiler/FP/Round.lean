import Arm64.Trusted.ISA.Float
import NoCompiler.FP.Value

/-
The rounding lemma for upstream's `roundDyadic` (Arm64/Trusted/ISA/Float.lean), round to nearest
even: the result is within half a unit in the last place of the exact value.
-/
namespace NoCompiler.FP
open Arm64

/-! ## Bits -/

theorem div_two_pow_mod_two (n k : Nat) (hk : 1 ≤ k) :
    (n / 2 ^ (k - 1)) % 2 = 1 ↔ 2 ^ (k - 1) ≤ n % 2 ^ k := by
  have e : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  rw [e, ← Nat.mod_mul_right_div_self]
  have hp : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
  have hlt : n % (2 ^ (k - 1) * 2) < 2 ^ (k - 1) * 2 := Nat.mod_lt _ (by omega)
  constructor
  · intro h
    rcases Nat.lt_or_ge (n % (2 ^ (k - 1) * 2)) (2 ^ (k - 1)) with hc | hc
    · have : n % (2 ^ (k - 1) * 2) / 2 ^ (k - 1) = 0 := Nat.div_eq_of_lt hc
      omega
    · exact hc
  · intro h
    have h1 : 1 ≤ n % (2 ^ (k - 1) * 2) / 2 ^ (k - 1) := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have h2 : n % (2 ^ (k - 1) * 2) / 2 ^ (k - 1) < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by grind)
    omega

theorem rshift_eq (sig k bits : Nat) (st : Bool) (hk : 1 ≤ k) (hs : sig < 2 ^ bits) :
    rshiftWithRoundSticky (bits + 1) sig k st =
      (sig / 2 ^ k, decide (2 ^ (k - 1) ≤ sig % 2 ^ k), (sig % 2 ^ (k - 1) != 0) || st) := by
  unfold rshiftWithRoundSticky
  split
  · rename_i h
    have h1 : 2 ^ bits ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have e1 : sig / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    have e2 : sig % 2 ^ k = sig := Nat.mod_eq_of_lt (by omega)
    have e3 : sig % 2 ^ (k - 1) = sig := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2, e3]; simp; omega
  · simp only [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_one_is_mod, Prod.mk.injEq, true_and]
    constructor
    · have := div_two_pow_mod_two sig k hk
      by_cases h : 2 ^ (k - 1) ≤ sig % 2 ^ k <;> simp [h] at this ⊢ <;> omega
    · trivial

/-! ## Round to nearest even on integers -/

/-- The RNE increment of upstream (`fpRoundIncrement … .RNE`) is within half a unit: `q·2^k + rem + δ`
    (`0 ≤ δ < 1`, `δ = 0` unless `st`) rounded to a multiple of `2^k`. -/
theorem rne_err (q rem k : Nat) (st sign : Bool) (δ : Rat) (hk : 1 ≤ k) (hrem : rem < 2 ^ k)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hst : st = false → δ = 0) :
    let inc := fpRoundIncrement sign .RNE ((q &&& 1) != 0) (decide (2 ^ (k - 1) ≤ rem))
      ((rem % 2 ^ (k - 1) != 0) || st)
    ((((if inc then q + 1 else q : Nat) : Rat) * ((2 ^ k : Nat) : Rat)
      - ((q : Rat) * ((2 ^ k : Nat) : Rat) + (rem : Rat) + δ))).abs ≤ ((2 ^ (k - 1) : Nat) : Rat) := by
  intro inc
  simp only [inc, fpRoundIncrement]
  have eK : (2 ^ k : Nat) = 2 ^ (k - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  have hH : (1 : Nat) ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  rw [eK] at hrem ⊢
  generalize 2 ^ (k - 1) = H at *
  have hremK : rem < H * 2 := hrem
  by_cases hrb : H ≤ rem
  · by_cases hinc : ((rem % H != 0) || st) || ((q &&& 1) != 0)
    · simp only [hrb, decide_true, hinc, Bool.and_self, ite_true]
      push_cast
      rw [abs_le_iff]
      have : (rem : Rat) + 1 ≤ (H : Rat) * 2 := by exact_mod_cast hremK
      have : (H : Rat) ≤ rem := by exact_mod_cast hrb
      constructor <;> grind
    · simp only [hrb, decide_true, Bool.true_and, hinc]
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Bool.not_eq_true] at hinc
      obtain ⟨⟨hm, hs⟩, _⟩ := hinc
      have hd := hst hs
      have hr : rem = H := by
        have h1 := Nat.mod_add_div rem H
        have : rem / H < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hremK)
        have : 1 ≤ rem / H := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have h2 : rem / H = 1 := by omega
        rw [hm, h2] at h1; omega
      subst hr hd
      simp only [Bool.false_eq_true, ite_false]
      push_cast
      rw [abs_le_iff]; constructor <;> grind
  · have hrb' : decide (H ≤ rem) = false := by simp [hrb]
    simp only [hrb', Bool.false_and, Bool.false_eq_true, ite_false]
    have : (rem : Rat) + 1 ≤ (H : Rat) := by exact_mod_cast (show rem + 1 ≤ H by omega)
    push_cast
    rw [abs_le_iff]; constructor <;> grind

end NoCompiler.FP

namespace NoCompiler.FP
open Arm64

/-! ## `roundDyadic` in pieces -/

/-- The bit length `roundDyadic` uses. -/
def rdBits (sig : Nat) : Nat := if sig == 0 then 0 else Nat.log2 sig + 1

/-- The exponent of the unit in the last place of the result (before a carry). -/
def rdUlp (fmt : FpFormat) (sig : Nat) (exp2 : Int) : Int :=
  let bits : Nat := if sig == 0 then 0 else Nat.log2 sig + 1
  let targetBits : Nat := fmt.fracBits + 1
  let exp2Norm : Int := exp2 + Int.ofNat bits - Int.ofNat targetBits
  let isTiny : Bool := exp2Norm < fmt.minExp2
  if isTiny then fmt.minExp2 else exp2Norm

/-- The truncated quotient, round bit and sticky bit. -/
def rdQRS (fmt : FpFormat) (sig : Nat) (exp2 : Int) (st : Bool) : Nat × Bool × Bool :=
  let shift : Int := exp2 - rdUlp fmt sig exp2
  if shift ≥ 0 then (sig <<< shift.toNat, false, st)
  else rshiftWithRoundSticky ((if sig == 0 then 0 else Nat.log2 sig + 1) + 1) sig (-shift).toNat st

/-- The carry and the packing (round to nearest: overflow gives an infinity). -/
def rdTail (fmt : FpFormat) (sign : Bool) (ulp : Int) (q : Nat) (inc : Bool) : Nat :=
  let qRounded := if inc then q + 1 else q
  let (qFinal, ulpExp2Final) : Nat × Int :=
    if qRounded ≥ (1 <<< (fmt.fracBits + 1)) then (qRounded >>> 1, ulp + 1) else (qRounded, ulp)
  if ulpExp2Final > fmt.maxExp2 then fmt.packInf sign
  else if qFinal < (1 <<< fmt.fracBits) then fmt.packNat sign 0 qFinal
  else fmt.packNat sign (ulpExp2Final - fmt.minExp2 + 1).toNat (qFinal - (1 <<< fmt.fracBits))

/-- The body of `roundDyadic` after the shift, its discriminant a parameter. -/
def rdRest (fmt : FpFormat) (rm : FpRoundMode) (sign : Bool) (ulpExp2 : Int) (isTiny : Bool) (r : Nat × Bool × Bool) :
    Nat × BitVec 32 :=
  match r with
  | (quot, roundBit, stickyBit) =>
    let inexact : Bool := roundBit || stickyBit
    let inc := fpRoundIncrement sign rm ((quot &&& 1) != 0) roundBit stickyBit
    let qRounded := if inc then quot + 1 else quot
    let (qFinal, ulpExp2Final) : Nat × Int :=
      if qRounded ≥ (1 <<< (fmt.fracBits + 1)) then
        (qRounded >>> 1, ulpExp2 + 1)
      else
        (qRounded, ulpExp2)
    if ulpExp2Final > fmt.maxExp2 then
      let val :=
        match rm with
        | .RNE | .RNA => fmt.packInf sign
        | .RTZ => fmt.packMaxFinite sign
        | .RTP => if sign then fmt.packMaxFinite true else fmt.packInf false
        | .RTN => if sign then fmt.packInf true else fmt.packMaxFinite false
      (val, fpsrOFC ||| fpsrIXC)
    else
      let flags : BitVec 32 :=
        (if isTiny && inexact then fpsrUFC else 0#32) |||
        (if inexact then fpsrIXC else 0#32)
      if qFinal < (1 <<< fmt.fracBits) then
        (fmt.packNat sign 0 qFinal, flags)
      else
        let biasedExp := (ulpExp2Final - fmt.minExp2 + 1).toNat
        let frac := qFinal - (1 <<< fmt.fracBits)
        (fmt.packNat sign biasedExp frac, flags)

theorem roundDyadic_fst (fmt : FpFormat) (sign : Bool) (sig : Nat) (exp2 : Int) (st : Bool)
    (h : (sig == 0 && !st) = false) (q : Nat) (rb sb : Bool) (hq : rdQRS fmt sig exp2 st = (q, rb, sb)) :
    (roundDyadic fmt .RNE sign sig exp2 st).1 =
      rdTail fmt sign (rdUlp fmt sig exp2) q (fpRoundIncrement sign .RNE ((q &&& 1) != 0) rb sb) := by
  unfold roundDyadic; rw [ite_eq_right (by simp [h])]
  dsimp only [rdQRS, rdUlp] at hq
  dsimp only
  erw [hq]
  unfold rdTail rdUlp
  dsimp only
  generalize fpRoundIncrement sign .RNE ((q &&& 1) != 0) rb sb = inc
  cases hz : (sig == 0) <;> cases hT : decide (exp2 + Int.ofNat (if sig == 0 then 0 else Nat.log2 sig + 1) - Int.ofNat (fmt.fracBits + 1) < fmt.minExp2) <;>
    simp only [hz, hT, Bool.false_eq_true, ↓reduceIte] <;>
    cases inc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (repeat' split) <;> rfl

theorem maxExp_ge (fmt : FpFormat) (hF : FmtOk fmt) : 3 ≤ fmt.maxExp := by
  rw [maxExp_eq]
  have : 2 ^ 2 ≤ 2 ^ fmt.expBits := Nat.pow_le_pow_right (by decide) hF.exp
  omega

/-- The packed result of the tail is `qR·2^ulp`, `qR` the rounded quotient, when it is
    normalised or subnormal as `roundDyadic` makes it and does not overflow. -/
theorem rdTail_val (fmt : FpFormat) (hF : FmtOk fmt) (sign : Bool) (ulp : Int) (q : Nat) (inc : Bool)
    (h1 : fmt.minExp2 ≤ ulp) (h2 : (if inc then q + 1 else q) ≤ 2 ^ (fmt.fracBits + 1))
    (h3 : ulp ≠ fmt.minExp2 → 2 ^ fmt.fracBits ≤ q)
    (h4 : ulp < fmt.maxExp2 ∨ (ulp = fmt.maxExp2 ∧ (if inc then q + 1 else q) < 2 ^ (fmt.fracBits + 1))) :
    fpVal fmt (BitVec.ofNat fmt.width (rdTail fmt sign ulp q inc)) =
      some (sgnR sign * ((if inc then q + 1 else q : Nat) : Rat) * p2 ulp) := by
  unfold rdTail
  have hq : q ≤ (if inc then q + 1 else q) := by split <;> omega
  generalize (if inc then q + 1 else q) = qR at *
  have hmx := maxExp_ge fmt hF
  have eMin := minExp2_eq fmt
  have eMax := maxExp2_eq fmt
  have hf2 : 2 ^ (fmt.fracBits + 1) = 2 * 2 ^ fmt.fracBits := by rw [Nat.pow_succ, Nat.mul_comm]
  simp only [Nat.one_shiftLeft]
  by_cases hc : qR ≥ 2 ^ (fmt.fracBits + 1)
  · have hqR : qR = 2 ^ (fmt.fracBits + 1) := by omega
    have hlt : ulp < fmt.maxExp2 := by rcases h4 with h | ⟨_, h⟩ <;> omega
    have hsh : qR >>> 1 = 2 ^ fmt.fracBits := by
      rw [hqR, Nat.shiftRight_eq_div_pow, hf2]; simp
    simp only [hc, ↓reduceIte, hsh]
    have : ¬ (ulp + 1 > fmt.maxExp2) := by omega
    simp only [this, ↓reduceIte, Nat.lt_irrefl, Nat.sub_self]
    have hpos : (ulp + 1 - fmt.minExp2 + 1).toNat ≠ 0 := by omega
    rw [fpVal_pack fmt sign _ 0 (by omega) (Nat.two_pow_pos _)]
    simp only [hpos, ↓reduceIte, Nat.add_zero]
    congr 1
    have : (((ulp + 1 - fmt.minExp2 + 1).toNat : Nat) : Int) - fmt.bias - fmt.fracBits = ulp + 1 := by
      omega
    rw [this, hqR, p2_add, p2_one, Rat.mul_assoc]
    congr 1
    push_cast [Nat.pow_succ]
    grind
  · simp only [hc, ↓reduceIte]
    have : ¬ (ulp > fmt.maxExp2) := by omega
    simp only [this, ↓reduceIte]
    by_cases hs : qR < 2 ^ fmt.fracBits
    · simp only [hs, ↓reduceIte]
      have hu : ulp = fmt.minExp2 := by
        by_cases h : ulp = fmt.minExp2
        · exact h
        · have := h3 h; omega
      rw [fpVal_pack fmt sign 0 qR (by omega) hs]
      simp [hu, Rat.mul_assoc]
    · simp only [hs, ↓reduceIte]
      have hpos : (ulp - fmt.minExp2 + 1).toNat ≠ 0 := by omega
      rw [fpVal_pack fmt sign _ (qR - 2 ^ fmt.fracBits) (by omega) (by omega)]
      simp only [hpos, ↓reduceIte]
      have : (((ulp - fmt.minExp2 + 1).toNat : Nat) : Int) - fmt.bias - fmt.fracBits = ulp := by
        omega
      rw [this, show 2 ^ fmt.fracBits + (qR - 2 ^ fmt.fracBits) = qR by omega, Rat.mul_assoc]

end NoCompiler.FP
