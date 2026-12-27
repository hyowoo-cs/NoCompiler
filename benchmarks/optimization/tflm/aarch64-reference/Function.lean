import Rdm

/- Shared definitions for the generated whole-function proof. The byte
   memory excludes the private frame. Params snapshots the 32-bit fields
   at their byte offsets and is stable across output stores. -/
namespace Tflm.Add
abbrev W := BitVec 32
abbrev B := BitVec 8
abbrev Params := Nat → W

def Valid (q : Params) :=
  -q 20 ≤ 31 ∧ -q 32 ≤ 31 ∧ -q 40 ≤ 31

def Domain (x y : W) (p : X) :=
  if x = 0x80000000 ∧ y = 0x80000000 then p = 0x4000000000000000
  else (-4611686016279904256#64).sle p ∧ p.sle 4611686016279904256#64

def product (x y : W) := BitVec.ofInt 64 (x.toInt * y.toInt)

theorem domain (x y : W) : Domain x y (product x y) := by
  unfold Domain product
  split
  · next h => rw [h.1, h.2]; decide
  · next h =>
    have ax := BitVec.le_toInt x
    have bx := @BitVec.toInt_lt 32 x
    have ay := BitVec.le_toInt y
    have by' := @BitVec.toInt_lt 32 y
    have lo : -4611686016279904256 ≤ x.toInt * y.toInt ∧
        x.toInt * y.toInt ≤ 4611686016279904256 := by
      by_cases e : x.toInt = -2147483648
      · have ne : y.toInt ≠ -2147483648 := by
          intro he
          apply h
          constructor <;> apply BitVec.eq_of_toInt_eq <;> assumption
        rw [e]
        omega
      · by_cases s : y.toInt ≥ 0
        · have := Int.mul_le_mul_of_nonneg_right (show -2147483648 ≤ x.toInt by omega) s
          have := Int.mul_le_mul_of_nonneg_right (show x.toInt ≤ 2147483647 by omega) s
          omega
        · have l := Int.mul_le_mul_of_nonneg_right (show -2147483647 ≤ x.toInt by omega)
            (show 0 ≤ -y.toInt by omega)
          have u := Int.mul_le_mul_of_nonneg_right (show x.toInt ≤ 2147483647 by omega)
            (show 0 ≤ -y.toInt by omega)
          simp only [Int.mul_neg] at l u
          omega
    simp only [BitVec.sle_iff_toInt_le]
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    exact lo

abbrev Memory := X → B
abbrev Element := Params → B → B → B

-- Little-endian parameter words. The highest field starts at byte 48.
def parameters (base : X) (mem : Memory) : Params := fun off =>
  if off ≤ 48 then
    let byte := fun (j : Nat) => mem (base + BitVec.ofNat 64 (off+j))
    byte 3 ++ byte 2 ++ byte 1 ++ byte 0
  else 0

def Separate (base dst : X) (n : Nat) :=
  ∀ (i j : Nat), i < n → j < 52 →
    base + BitVec.ofNat 64 j ≠ dst + BitVec.ofNat 64 i

-- One memory for all three buffers, including partial overlap. The original
-- reads params on every iteration. The candidate snapshots them at entry.
def run (op : Element) (get : Memory → Params) (src1 src2 dst : X) : Nat → Memory → Memory
  | 0, mem => mem
  | n+1, mem =>
    let prev := run op get src1 src2 dst n mem
    let i := BitVec.ofNat 64 n
    let byte := op (get prev) (prev (src1+i)) (prev (src2+i))
    fun p => if p = dst+i then byte else prev p

theorem stable (op : Element) (base src1 src2 dst : X)
    (n : Nat) (mem : Memory) (sep : Separate base dst n) :
    parameters base (run op (parameters base) src1 src2 dst n mem) = parameters base mem := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have prev := ih (fun i j hi hj => sep i j (by omega) hj)
    refine Eq.trans ?_ prev
    funext off
    by_cases h : off ≤ 48
    · have ne (j : Nat) (hj : j ≤ 3) := sep k (off+j) (by omega) (by omega)
      simp only [parameters, h, ↓reduceIte, run, ne 0 (by decide), ne 1 (by decide),
        ne 2 (by decide), ne 3 (by decide)]
    · simp [parameters, h]

theorem allLengths (l r : Element)
    (step : ∀ q, Valid q → ∀ a b, l q a b = r q a b)
    (base src1 src2 dst : X) (n : Nat) (mem : Memory)
    (sep : Separate base dst n) (valid : n > 0 → Valid (parameters base mem)) :
    run l (parameters base) src1 src2 dst n mem =
    run r (fun _ => parameters base mem) src1 src2 dst n mem := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have smaller : Separate base dst k := fun i j hi hj => sep i j (by omega) hj
    have ok := valid (by omega)
    have prev := ih smaller (fun _ => ok)
    simp only [run, stable l base src1 src2 dst k mem smaller, step _ ok]
    rw [prev]

end Tflm.Add
