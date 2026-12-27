import Std

/- Arithmetic lemmas for add_rdm.s and conv_dot.s. These model integer values,
   not instruction decoding, memory safety, register liveness or control flow. -/
namespace Tflm

-- The high multiply saturates separately for INT_MIN * INT_MIN in both
-- implementations. Here p is the signed product before the rounding nudge.
theorem high (p : Int) :
    (if p ≥ 0 then (p + 1073741824) / 2147483648
     else - ((-p + 1073741823) / 2147483648)) =
    (p + 1073741824) / 2147483648 := by
  split <;> omega

-- A signed 32-bit product either reaches 2^62 (both inputs INT_MIN)
-- or lies in [-2^31 * (2^31-1), 2^31 * (2^31-1)].
theorem saturatedHigh (p : Int)
    (bound : p = 4611686018427387904 ∨
      (-4611686016279904256 ≤ p ∧ p ≤ 4611686016279904256)) :
    (if p = 4611686018427387904 then 2147483647
     else if p ≥ 0 then (p + 1073741824) / 2147483648
     else - ((-p + 1073741823) / 2147483648)) =
    max (-2147483648) (min 2147483647 ((p + 1073741824) / 2147483648)) := by
  rw [high]
  split <;> omega

-- Shift zero bypasses rounding. For shift s > 0 let h = 2^(s-1).
-- The reference compares the masked remainder to the sign-adjusted threshold.
theorem roundShift (x h : Int) (pos : 0 < h) :
    x / (2*h) + (if x % (2*h) > h - 1 + (if x < 0 then 1 else 0) then 1 else 0) =
    (x - (if x < 0 then 1 else 0) + h) / (2*h) := by
  let d := 2*h
  have hd : d > 0 := by omega
  have nz : d ≠ 0 := by omega
  have lo := Int.emod_nonneg x nz
  have hi := Int.emod_lt_of_pos x hd
  have eq := Int.emod_add_mul_ediv x d
  let a := x % d - (if x < 0 then 1 else 0) + h
  have decomp : x - (if x < 0 then 1 else 0) + h = a + d * (x / d) := by
    unfold a
    omega
  rw [decomp, Int.add_mul_ediv_left _ _ nz]
  change x / d + (if x % d > h - 1 + (if x < 0 then 1 else 0) then 1 else 0) = a / d + x / d
  by_cases up : x % d > h - 1 + (if x < 0 then 1 else 0)
  · rw [ite_eq_left up]
    have half : (a-d)/d = 0 := by
      apply Int.ediv_eq_zero_of_lt <;> unfold a <;> omega
    have one := Int.add_mul_ediv_left (a-d) 1 nz
    rw [Int.mul_one, Int.sub_add_cancel] at one
    omega
  · rw [ite_eq_right up]
    have zero : a/d = 0 := by
      apply Int.ediv_eq_zero_of_lt <;> unfold a <;> omega
    omega

-- One SDOT lane with signed bytes already extended. Distributing the input
-- offset over each group of four preserves the sum after horizontal reduction.
theorem dotGroup (a b c d w x y z offset : Int) :
    (a+offset)*w + (b+offset)*x + (c+offset)*y + (d+offset)*z =
    a*w + b*x + c*y + d*z + offset*(w+x+y+z) := by
  grind

end Tflm
