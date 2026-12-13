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

theorem rdUlp_eq (fmt : FpFormat) (sig : Nat) (exp2 : Int) :
    rdUlp fmt sig exp2 =
      if exp2 + (rdBits sig : Int) - ((fmt.fracBits : Int) + 1) < fmt.minExp2 then fmt.minExp2
      else exp2 + (rdBits sig : Int) - ((fmt.fracBits : Int) + 1) := by
  unfold rdUlp rdBits
  simp only [Int.ofNat_eq_natCast, decide_eq_true_eq]
  push_cast; rfl

theorem p2_natR (n : Nat) : ((2 ^ n : Nat) : Rat) = p2 n := (p2_nat n).symm

theorem p2_natPow (n : Nat) : (2 : Rat) ^ n = p2 n := by unfold p2; rw [Rat.zpow_natCast]

theorem p2_sub_nat (a : Int) (k : Nat) : p2 (a - k) * ((2 ^ k : Nat) : Rat) = p2 a := by
  rw [p2_natR, ← p2_add]; congr 1; omega

theorem maxFin_lt (fmt : FpFormat) : maxFin fmt < p2 (fmt.maxExp2 + fmt.fracBits + 1) := by
  unfold maxFin
  have e : fmt.maxExp2 + fmt.fracBits + 1 = ((fmt.fracBits + 1 : Nat) : Int) + fmt.maxExp2 := by
    push_cast; omega
  rw [e, p2_add, p2_nat]
  have h1 : 1 ≤ 2 ^ (fmt.fracBits + 1) := Nat.one_le_two_pow
  have : ((2 ^ (fmt.fracBits + 1) - 1 : Nat) : Rat) < ((2 ^ (fmt.fracBits + 1) : Nat) : Rat) := by
    exact_mod_cast (show 2 ^ (fmt.fracBits + 1) - 1 < 2 ^ (fmt.fracBits + 1) by omega)
  have := p2_pos fmt.maxExp2
  exact Rat.mul_lt_mul_of_pos_right ‹_› this

theorem p2_lt_iff {a b : Int} : p2 a < p2 b ↔ a < b := by
  constructor
  · intro h; rcases Int.lt_or_le a b with h' | h'
    · exact h'
    · have := p2_mono h'; grind
  · intro h
    have e : b = (a + 1) + (b - a - 1).toNat := by omega
    rw [e, p2_add, p2_add, p2_one, p2_nat]
    have := p2_pos a
    have h1 : (1 : Rat) ≤ ((2 ^ (b - a - 1).toNat : Nat) : Rat) := by
      exact_mod_cast (Nat.one_le_two_pow)
    have := mul_le_mul_l h1 (show 0 ≤ p2 a * 2 by grind)
    grind

/-- **The rounding lemma** for upstream's `roundDyadic`, round to nearest even: the exact
    magnitude `x = (sig + δ)·2^exp2` (`δ = 0` unless the sticky input is set, then `0 ≤ δ < 1` and
    `sig` has at least `fracBits + 2` bits), at most the largest finite value, rounds to a finite
    value `r` (with the given sign) with `|r - x| ≤ u·x + η`. -/
theorem roundDyadic_near (fmt : FpFormat) (hF : FmtOk fmt) (sign : Bool) (sig : Nat) (exp2 : Int)
    (st : Bool) (δ : Rat) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hst : st = false → δ = 0)
    (hbits : st = true → fmt.fracBits + 2 ≤ rdBits sig)
    (hmax : ((sig : Rat) + δ) * p2 exp2 ≤ maxFin fmt) :
    ∃ r, fpVal fmt (BitVec.ofNat fmt.width (roundDyadic fmt .RNE sign sig exp2 st).1) =
        some (sgnR sign * r) ∧
      (r - ((sig : Rat) + δ) * p2 exp2).abs ≤ uR fmt * (((sig : Rat) + δ) * p2 exp2) + etaR fmt := by
  have hη : 0 < etaR fmt := p2_pos _
  have hu : 0 < uR fmt := p2_pos _
  have hx0 : 0 ≤ ((sig : Rat) + δ) * p2 exp2 :=
    Rat.mul_nonneg (by have : (0 : Rat) ≤ sig := by exact_mod_cast Nat.zero_le _
                       grind) (Rat.le_of_lt (p2_pos _))
  -- zero
  by_cases hz : (sig == 0 && !st) = true
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hz
    obtain ⟨h0, hs⟩ := hz
    subst h0
    have hd := hst hs; subst hd
    refine ⟨0, ?_, ?_⟩
    · unfold roundDyadic; simp only [hs]
      simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte, FpFormat.packZero]
      rw [fpVal_pack fmt sign 0 0 (by have := maxExp_ge fmt hF; omega) (Nat.two_pow_pos _)]
      simp
    · simp only [Rat.add_zero]
      have e0 : ((0 : Rat)).abs = 0 := by decide
      have e1 : ((0 : Rat) - ((0 : Nat) : Rat) * p2 exp2) = 0 := by simp; grind
      have e2 : uR fmt * (((0 : Nat) : Rat) * p2 exp2) = 0 := by simp
      rw [e1, e2, e0]; grind
  · have hz' : (sig == 0 && !st) = false := by simpa using hz
    have hsig : sig ≠ 0 := by
      intro h; subst h
      cases st
      · simp at hz'
      · have := hbits rfl; simp [rdBits] at this
    -- the bit length
    have hbitsEq : rdBits sig = Nat.log2 sig + 1 := by simp [rdBits, hsig]
    generalize hbdef : rdBits sig = bits at hbits hbitsEq
    have hb1 : 2 ^ (bits - 1) ≤ sig := by
      rw [show bits - 1 = Nat.log2 sig by omega]; exact Nat.log2_self_le hsig
    have hb2 : sig < 2 ^ bits := by rw [hbitsEq]; exact Nat.lt_log2_self
    have hb0 : 1 ≤ bits := by omega
    -- the exponent of the last place
    have hU := rdUlp_eq fmt sig exp2
    rw [hbdef] at hU
    generalize hudef : rdUlp fmt sig exp2 = ulp at hU
    have hmx := maxExp_ge fmt hF
    have eMin := minExp2_eq fmt
    have eMax := maxExp2_eq fmt
    have hMM : fmt.minExp2 < fmt.maxExp2 := by omega
    have hu1 : fmt.minExp2 ≤ ulp := by split at hU <;> omega
    have hu2 : exp2 + bits - (fmt.fracBits + 1) ≤ ulp := by split at hU <;> omega
    have hu3 : ulp ≠ fmt.minExp2 → ulp = exp2 + bits - (fmt.fracBits + 1) := by
      split at hU <;> omega
    -- x in terms of the bit length
    have hxlo : ulp ≠ fmt.minExp2 →
        p2 (ulp + fmt.fracBits) ≤ ((sig : Rat) + δ) * p2 exp2 := by
      intro hn
      have e := hu3 hn
      have h1 : p2 (bits - 1 : Nat) ≤ (sig : Rat) := by
        rw [p2_nat]; exact_mod_cast hb1
      have e2 : ulp + fmt.fracBits = ((bits - 1 : Nat) : Int) + exp2 := by
        rw [Int.ofNat_sub hb0]; push_cast; omega
      rw [e2, p2_add]
      apply mul_le_mul_r _ (Rat.le_of_lt (p2_pos _))
      grind
    have hulpMax : ulp ≤ fmt.maxExp2 := by
      by_cases hn : ulp = fmt.minExp2
      · omega
      · have h1 := hxlo hn
        have h2 := maxFin_lt fmt
        have : p2 (ulp + fmt.fracBits) < p2 (fmt.maxExp2 + fmt.fracBits + 1) := by grind
        have := p2_lt_iff.mp this
        omega
    -- the bound by half an ulp
    have hhalf : p2 (ulp - 1) ≤ uR fmt * (((sig : Rat) + δ) * p2 exp2) + etaR fmt := by
      by_cases hn : ulp = fmt.minExp2
      · rw [hn]; unfold etaR
        have := Rat.mul_nonneg (Rat.le_of_lt hu) hx0
        grind
      · have h1 := hxlo hn
        have h2 : p2 (ulp - 1) = uR fmt * p2 (ulp + fmt.fracBits) := by
          unfold uR; rw [← p2_add]; congr 1; omega
        have := mul_le_mul_l h1 (Rat.le_of_lt hu)
        grind
    have hbitsIf : (if sig == 0 then 0 else Nat.log2 sig + 1) = bits := by simp [hsig]; omega
    have hp2f : 2 ^ (fmt.fracBits + 1) = 2 * 2 ^ fmt.fracBits := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases hA : exp2 - ulp ≥ 0
    · -- no rounding: the result is exact
      have hs : st = false := by
        cases st
        · rfl
        · have := hbits rfl; omega
      have hd := hst hs
      subst hs hd
      generalize hn : (exp2 - ulp).toNat = n
      have hnI : (n : Int) = exp2 - ulp := by omega
      have hq : rdQRS fmt sig exp2 false = (sig <<< n, false, false) := by
        unfold rdQRS; rw [hudef]; simp only [hA, ↓reduceIte, hn]
      have hinc : fpRoundIncrement sign .RNE ((sig <<< n &&& 1) != 0) false false = false := by
        simp [fpRoundIncrement]
      have hql : sig <<< n < 2 ^ (fmt.fracBits + 1) := by
        rw [Nat.shiftLeft_eq]
        have : bits + n ≤ fmt.fracBits + 1 := by omega
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) this
        have := Nat.mul_lt_mul_of_pos_right hb2 (Nat.two_pow_pos n)
        rw [← Nat.pow_add] at this; omega
      refine ⟨((sig <<< n : Nat) : Rat) * p2 ulp, ?_, ?_⟩
      · rw [roundDyadic_fst fmt sign sig exp2 false hz' _ _ _ hq, hinc, hudef,
          rdTail_val fmt hF sign ulp _ false hu1 (by simp; omega) ?_ ?_]
        · simp [Rat.mul_assoc]
        · intro hn'
          have e := hu3 hn'
          rw [Nat.shiftLeft_eq]
          have : n = fmt.fracBits + 1 - bits := by omega
          rw [this]
          have h1 := Nat.mul_le_mul_right (2 ^ (fmt.fracBits + 1 - bits)) hb1
          rw [← Nat.pow_add] at h1
          have : bits - 1 + (fmt.fracBits + 1 - bits) = fmt.fracBits := by omega
          rw [this] at h1; exact h1
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have e : ((sig <<< n : Nat) : Rat) * p2 ulp = ((sig : Rat) + 0) * p2 exp2 := by
          rw [Nat.shiftLeft_eq]; push_cast
          rw [Rat.add_zero, Rat.mul_assoc, p2_natPow, ← p2_add]; congr 2; omega
        rw [e, Rat.sub_self]
        have e0 : ((0 : Rat)).abs = 0 := by decide
        rw [e0]; have := Rat.mul_nonneg (Rat.le_of_lt hu) hx0; grind
    · -- rounding: shift right by `k`
      generalize hk : (-(exp2 - ulp)).toNat = k
      have hkI : (k : Int) = ulp - exp2 := by omega
      have hk1 : 1 ≤ k := by omega
      have hq : rdQRS fmt sig exp2 st =
          (sig / 2 ^ k, decide (2 ^ (k - 1) ≤ sig % 2 ^ k), (sig % 2 ^ (k - 1) != 0) || st) := by
        unfold rdQRS; rw [hudef]; simp only [hA, ↓reduceIte, hk, hbitsIf]
        exact rshift_eq sig k bits st hk1 hb2
      have hmod : sig % 2 ^ k % 2 ^ (k - 1) = sig % 2 ^ (k - 1) :=
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
      have herr := rne_err (sig / 2 ^ k) (sig % 2 ^ k) k st sign δ hk1 (Nat.mod_lt _ (Nat.two_pow_pos _))
        hδ0 hδ1 hst
      simp only [hmod] at herr
      generalize hincD : fpRoundIncrement sign .RNE ((sig / 2 ^ k &&& 1) != 0)
        (decide (2 ^ (k - 1) ≤ sig % 2 ^ k)) ((sig % 2 ^ (k - 1) != 0) || st) = inc at herr
      generalize hqRD : (if inc then sig / 2 ^ k + 1 else sig / 2 ^ k) = qR at herr
      have hdm : (((sig / 2 ^ k : Nat) : Rat) * ((2 ^ k : Nat) : Rat) + ((sig % 2 ^ k : Nat) : Rat)) =
          (sig : Rat) := by
        have := Nat.div_add_mod sig (2 ^ k)
        rw [Nat.mul_comm] at this
        exact_mod_cast this
      rw [show ((sig / 2 ^ k : Nat) : Rat) * ((2 ^ k : Nat) : Rat) + ((sig % 2 ^ k : Nat) : Rat) + δ =
        (sig : Rat) + δ by rw [hdm]] at herr
      -- the rounded value and its error
      have hPe : p2 ulp = ((2 ^ k : Nat) : Rat) * p2 exp2 := by
        rw [p2_natR, ← p2_add]; congr 1; omega
      have hH : ((2 ^ (k - 1) : Nat) : Rat) * p2 exp2 = p2 (ulp - 1) := by
        rw [p2_natR, ← p2_add]; congr 1; omega
      have hE : ((qR : Rat) * p2 ulp - ((sig : Rat) + δ) * p2 exp2).abs ≤ p2 (ulp - 1) := by
        rw [hPe, ← hH]
        have e : (qR : Rat) * (((2 ^ k : Nat) : Rat) * p2 exp2) - ((sig : Rat) + δ) * p2 exp2 =
            ((qR : Rat) * ((2 ^ k : Nat) : Rat) - ((sig : Rat) + δ)) * p2 exp2 := by grind
        rw [e, abs_mul', abs_of_nonneg (Rat.le_of_lt (p2_pos exp2))]
        exact mul_le_mul_r herr (Rat.le_of_lt (p2_pos exp2))
      have hqlt : sig / 2 ^ k < 2 ^ (fmt.fracBits + 1) := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr
        rw [← Nat.pow_add]
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show bits ≤ fmt.fracBits + 1 + k by omega)
        omega
      have hqR1 : qR ≤ sig / 2 ^ k + 1 := by rw [← hqRD]; split <;> omega
      have hqR0 : sig / 2 ^ k ≤ qR := by rw [← hqRD]; split <;> omega
      refine ⟨(qR : Rat) * p2 ulp, ?_, ?_⟩
      · rw [roundDyadic_fst fmt sign sig exp2 st hz' _ _ _ hq, hincD, hudef,
          rdTail_val fmt hF sign ulp _ inc hu1 (by rw [hqRD]; omega) ?_ ?_]
        · rw [hqRD, Rat.mul_assoc]
        · intro hn'
          have e := hu3 hn'
          apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr
          rw [← Nat.pow_add]
          have : fmt.fracBits + k = bits - 1 := by omega
          rw [this]; exact hb1
        · rw [hqRD]
          rcases Int.lt_or_le ulp fmt.maxExp2 with h | h
          · exact Or.inl h
          · refine Or.inr ⟨by omega, ?_⟩
            have hU : ulp = fmt.maxExp2 := by omega
            rcases Nat.lt_or_ge qR (2 ^ (fmt.fracBits + 1)) with h' | h'
            · exact h'
            · exfalso
              have hup := (abs_le_iff.mp hE).2
              have hP := p2_pos fmt.maxExp2
              have h2 : ((2 ^ (fmt.fracBits + 1) : Nat) : Rat) ≤ (qR : Rat) := by exact_mod_cast h'
              have h3 := mul_le_mul_r h2 (Rat.le_of_lt hP)
              have h4 : p2 (fmt.maxExp2 - 1) * 2 = p2 fmt.maxExp2 := p2_sub_one _
              have h5 : 1 ≤ 2 ^ (fmt.fracBits + 1) := Nat.one_le_two_pow
              unfold maxFin at hmax
              rw [hU] at hup
              have hc : ((2 ^ (fmt.fracBits + 1) - 1 : Nat) : Rat) + 1 =
                  ((2 ^ (fmt.fracBits + 1) : Nat) : Rat) := by
                exact_mod_cast (show 2 ^ (fmt.fracBits + 1) - 1 + 1 = 2 ^ (fmt.fracBits + 1) by omega)
              have h6 : ((2 ^ (fmt.fracBits + 1) : Nat) : Rat) * p2 fmt.maxExp2 =
                  ((2 ^ (fmt.fracBits + 1) - 1 : Nat) : Rat) * p2 fmt.maxExp2 + p2 fmt.maxExp2 := by
                rw [← hc]; grind
              grind
      · exact Rat.le_trans hE hhalf

end NoCompiler.FP
