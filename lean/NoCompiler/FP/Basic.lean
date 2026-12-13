/-
Rational helpers for the floating-point error analysis (docs/specification/equivalence.md "AArch64"): absolute
values and powers of two over `Rat` (Lean core; no Mathlib).
-/
namespace NoCompiler.FP

theorem abs_of_nonneg {x : Rat} (h : 0 ≤ x) : x.abs = x := by
  unfold Rat.abs; split <;> grind

theorem abs_of_nonpos {x : Rat} (h : x ≤ 0) : x.abs = -x := by
  unfold Rat.abs; split <;> grind

theorem abs_le_iff {x b : Rat} : x.abs ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold Rat.abs; split <;> grind

theorem le_abs (x : Rat) : x ≤ x.abs := by unfold Rat.abs; split <;> grind

theorem neg_le_abs (x : Rat) : -x ≤ x.abs := by unfold Rat.abs; split <;> grind

theorem abs_nonneg' (x : Rat) : 0 ≤ x.abs := Rat.abs_nonneg

theorem abs_neg' (x : Rat) : (-x).abs = x.abs := by
  unfold Rat.abs; split <;> split <;> grind

theorem abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  unfold Rat.abs; split <;> split <;> split <;> grind

theorem abs_sub_tri (x y z : Rat) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by
  have := abs_add_le (x - y) (y - z)
  have e : x - y + (y - z) = x - z := by grind
  rw [e] at this; exact this

theorem abs_mul' (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  rcases Rat.le_total (a := 0) (b := x) with hx | hx <;> rcases Rat.le_total (a := 0) (b := y) with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (Rat.mul_nonneg hx hy)]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos]; · grind
    have := Rat.mul_nonneg hx (show 0 ≤ -y by grind); grind
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos]; · grind
    have := Rat.mul_nonneg (show 0 ≤ -x by grind) hy; grind
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg]; · grind
    have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind); grind

theorem mul_le_mul_l {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul_r {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc

theorem mul_le_mul' {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d := by
  have := mul_le_mul_r h1 hc
  have := mul_le_mul_l h2 (show 0 ≤ b by grind)
  grind

/-! ## Powers of two -/

/-- `2^e` for an integer exponent. -/
abbrev p2 (e : Int) : Rat := (2 : Rat) ^ e

theorem p2_pos (e : Int) : 0 < p2 e := by
  unfold p2; exact Rat.zpow_pos (by decide)

theorem p2_add (a b : Int) : p2 (a + b) = p2 a * p2 b := Rat.zpow_add (by decide) a b

theorem p2_nat (n : Nat) : p2 (n : Int) = ((2 ^ n : Nat) : Rat) := by
  unfold p2; rw [Rat.zpow_natCast]; simp

theorem p2_zero : p2 0 = 1 := by unfold p2; simp

theorem p2_one : p2 1 = 2 := by unfold p2; simp

theorem p2_mono {a b : Int} (h : a ≤ b) : p2 a ≤ p2 b := by
  have e : b = a + (b - a).toNat := by omega
  rw [e, p2_add, p2_nat]
  have h1 : (1 : Rat) ≤ ((2 ^ (b - a).toNat : Nat) : Rat) := by
    have : 1 ≤ 2 ^ (b - a).toNat := Nat.one_le_two_pow
    exact_mod_cast this
  have := p2_pos a
  have := mul_le_mul_l h1 (Rat.le_of_lt this)
  grind

theorem p2_sub_one (e : Int) : p2 (e - 1) * 2 = p2 e := by
  have := p2_add (e - 1) 1; rw [p2_one] at this; rw [← this]; congr 1; omega

end NoCompiler.FP
