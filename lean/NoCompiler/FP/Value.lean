import Arm64.Trusted.ISA.Float
import NoCompiler.FP.Basic

/-
The exact value of a floating-point bit pattern, as upstream unpacks it (`FpFormat.unpackFp`,
Arm64/Trusted/ISA/Float.lean): finite numbers and zeros have a rational value (either zero is `0`),
infinities and NaNs have none. Part of the statement of an error-bounded equivalence.
-/
namespace NoCompiler.FP
open Arm64

/-- `-1` or `1`. -/
def sgnR (s : Bool) : Rat := if s then -1 else 1

/-- The value of an unpacked operand. -/
def valU : UnpackedFp → Option Rat
  | .finite s sig e => some (sgnR s * (sig : Rat) * p2 e)
  | .zero _ => some 0
  | _ => none

/-- The value of a bit pattern of format `fmt`; `none` for infinities and NaNs. -/
def fpVal (fmt : FpFormat) (x : BitVec fmt.width) : Option Rat := valU (fmt.unpackFp x)

/-- Unit roundoff of round to nearest: `2^-(fracBits+1)` (`2^-24`, `2^-53`). -/
def uR (fmt : FpFormat) : Rat := p2 (-((fmt.fracBits : Int) + 1))

/-- Half the smallest subnormal: `2^(minExp2-1)` (`2^-150`, `2^-1075`). -/
def etaR (fmt : FpFormat) : Rat := p2 (fmt.minExp2 - 1)

/-- The largest finite value. -/
def maxFin (fmt : FpFormat) : Rat := ((2 ^ (fmt.fracBits + 1) - 1 : Nat) : Rat) * p2 fmt.maxExp2

/-- Formats with a fraction bit and at least two exponent bits (binary32 and binary64 are). -/
structure FmtOk (fmt : FpFormat) : Prop where
  frac : 1 ≤ fmt.fracBits
  exp : 2 ≤ fmt.expBits
  fracLe : fmt.fracBits ≤ 127

theorem fmtOk32 : FmtOk fpFormat32 := ⟨by decide, by decide, by decide⟩
theorem fmtOk64 : FmtOk fpFormat64 := ⟨by decide, by decide, by decide⟩

theorem sgnR_abs (s : Bool) : (sgnR s).abs = 1 := by cases s <;> decide

theorem sgnR_mul_self (s : Bool) : sgnR s * sgnR s = 1 := by cases s <;> simp [sgnR] <;> grind

/-! ## Packing -/

theorem shl_eq (a n : Nat) : a <<< n = 2 ^ n * a := by rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem packNat_eq (fmt : FpFormat) (sign : Bool) (e m : Nat) (he : e < 2 ^ fmt.expBits)
    (hm : m < 2 ^ fmt.fracBits) :
    fmt.packNat sign e m =
      2 ^ (fmt.expBits + fmt.fracBits) * (if sign then 1 else 0) + (2 ^ fmt.fracBits * e + m) := by
  unfold FpFormat.packNat
  simp only [Nat.one_shiftLeft]
  rw [Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hm, shl_eq]
  have h1 : 2 ^ fmt.fracBits * e + m < 2 ^ (fmt.expBits + fmt.fracBits) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ fmt.expBits)]
    have : e + 1 ≤ 2 ^ fmt.expBits := he
    have := Nat.mul_le_mul_left (2 ^ fmt.fracBits) this
    rw [Nat.mul_add] at this; omega
  rw [Nat.or_assoc, ← Nat.two_pow_add_eq_or_of_lt hm]
  cases sign
  · simp [Nat.zero_or]
  · simp only [ite_true]
    have := Nat.two_pow_add_eq_or_of_lt h1 1
    rw [Nat.mul_one] at this; rw [← this, Nat.mul_one]

theorem packNat_lt (fmt : FpFormat) (sign : Bool) (e m : Nat) (he : e < 2 ^ fmt.expBits)
    (hm : m < 2 ^ fmt.fracBits) : fmt.packNat sign e m < 2 ^ fmt.width := by
  rw [packNat_eq fmt sign e m he hm]
  unfold FpFormat.width
  have h1 : 2 ^ fmt.fracBits * e + m < 2 ^ (fmt.expBits + fmt.fracBits) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ fmt.expBits)]
    have : e + 1 ≤ 2 ^ fmt.expBits := he
    have := Nat.mul_le_mul_left (2 ^ fmt.fracBits) this
    rw [Nat.mul_add] at this; omega
  have : 2 ^ (1 + fmt.expBits + fmt.fracBits) = 2 * 2 ^ (fmt.expBits + fmt.fracBits) := by
    rw [Nat.add_assoc, Nat.pow_add]
  rw [this]; cases sign <;> simp <;> (try omega)

theorem unpackRaw_eq (fmt : FpFormat) (sb e m : Nat) (hs : sb < 2) (he : e < 2 ^ fmt.expBits)
    (hm : m < 2 ^ fmt.fracBits) :
    fmt.unpackRaw (2 ^ (fmt.expBits + fmt.fracBits) * sb + (2 ^ fmt.fracBits * e + m)) =
      (sb != 0, e, m) := by
  unfold FpFormat.unpackRaw
  have hp : 0 < 2 ^ fmt.fracBits := Nat.two_pow_pos _
  simp only [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_one_is_mod, Prod.mk.injEq]
  have h1 : 2 ^ fmt.fracBits * e + m < 2 ^ (fmt.expBits + fmt.fracBits) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ fmt.expBits)]
    have : e + 1 ≤ 2 ^ fmt.expBits := he
    have := Nat.mul_le_mul_left (2 ^ fmt.fracBits) this
    rw [Nat.mul_add] at this; omega
  have hP : 0 < 2 ^ (fmt.expBits + fmt.fracBits) := Nat.two_pow_pos _
  have e2 : 2 ^ (fmt.expBits + fmt.fracBits) * sb + (2 ^ fmt.fracBits * e + m) =
      2 ^ fmt.fracBits * (2 ^ fmt.expBits * sb + e) + m := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ fmt.expBits), Nat.mul_assoc, Nat.mul_add, Nat.add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_add_div hP, Nat.div_eq_of_lt h1, Nat.add_zero, Nat.mod_eq_of_lt hs]
  · rw [e2, Nat.mul_add_div hp, Nat.div_eq_of_lt hm, Nat.add_zero, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt he
  · rw [e2, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hm

theorem maxExp_eq (fmt : FpFormat) : fmt.maxExp = 2 ^ fmt.expBits - 1 := by
  simp [FpFormat.maxExp, Nat.one_shiftLeft]

theorem minExp2_eq (fmt : FpFormat) : fmt.minExp2 = 1 - fmt.bias - fmt.fracBits := rfl

theorem maxExp2_eq (fmt : FpFormat) :
    fmt.maxExp2 = ((fmt.maxExp - 1 : Nat) : Int) - fmt.bias - fmt.fracBits := rfl

theorem or_two_pow (f m : Nat) (hm : m < 2 ^ f) : (1 <<< f) ||| m = 2 ^ f + m := by
  have := Nat.two_pow_add_eq_or_of_lt hm 1
  rw [Nat.mul_one] at this; rw [Nat.one_shiftLeft, ← this]

/-- The value of a packed finite pattern (biased exponent below the maximum). -/
theorem fpVal_pack (fmt : FpFormat) (sign : Bool) (e m : Nat) (he : e < fmt.maxExp)
    (hm : m < 2 ^ fmt.fracBits) :
    fpVal fmt (BitVec.ofNat fmt.width (fmt.packNat sign e m)) =
      some (sgnR sign * (if e = 0 then (m : Rat) * p2 fmt.minExp2
        else ((2 ^ fmt.fracBits + m : Nat) : Rat) * p2 ((e : Int) - fmt.bias - fmt.fracBits))) := by
  have hE : e < 2 ^ fmt.expBits := by rw [maxExp_eq] at he; omega
  have hlt := packNat_lt fmt sign e m hE hm
  unfold fpVal FpFormat.unpackFp
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [packNat_eq fmt sign e m hE hm]
  have hs : (if sign = true then 1 else 0) < 2 := by split <;> decide
  have hu := unpackRaw_eq fmt _ e m hs hE hm
  have hsgn : ((if sign = true then 1 else 0) != 0) = sign := by cases sign <;> rfl
  unfold FpFormat.unpackFinite
  rw [hu, hsgn]
  have hne : (e == fmt.maxExp) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : e = 0
  · subst h0
    by_cases hm0 : m = 0
    · subst hm0; simp [valU]
    · simp [valU, hm0]; grind
  · have : (e == 0) = false := by simp [h0]
    simp only [this, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h0, valU, or_two_pow _ _ hm]
    simp [Rat.mul_assoc]

end NoCompiler.FP
