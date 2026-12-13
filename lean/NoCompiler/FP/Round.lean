import Arm64.Trusted.ISA.Float
import NoCompiler.FP.Basic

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
