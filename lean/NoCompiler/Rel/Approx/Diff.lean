import NoCompiler.Rel.Approx.Infer
import NoCompiler.Rel.Symbolic.Arithmetic.NormSound

/-!
# The difference of two floating-point terms

The bound `approxOk` compares with `ε` (error-bounded equivalence, `Approx`): `inferDiff` computes,
once, a bound on `|value of a − value of b|`.

* Ranges are intervals (`Range`): the exact value of each term is kept in an interval (`inferK`),
  so `1 − x` with `x ∈ [0, 1]` is bounded by 1, not 2.
* Exact values are sparse polynomials with rational coefficients (`monosK`), normalized as they
  are built: equal monomials merge, zero coefficients vanish, so `(a + b) − b` and `a` have the
  same exact value, and constants are exact rationals.
* The exact values may differ (an algorithmic error): their difference is bounded over the
  leaves' ranges (`algDiff`), 0 when the polynomials cancel.
* FNEG and FABS (`UfOk1`) are exact: FNEG is part of the polynomials, FABS an opaque leaf with
  `|x|`'s range; two FABS outputs are also compared through their operands (`inferDiff`).
* FDIV (`fpDiv_near`) is an opaque leaf whose range is the operands' ranges' quotient (the
  denominator's excluding 0, `divRange`); two FDIVs by the same denominator are compared
  through their numerators (`divCongr`).
* FSQRT (`fpSqrt_near`, in squares) is an opaque leaf with rational square-root bounds of the
  operand's range (`sqrtRange`); two FSQRTs are compared through their operands (`sqrtCongr`).
* FCVT (`fpConvert_near`) changes the precision of the analysis below it (`inferKD`, `monosKD`:
  `D` the declared ranges' precision, `dbl` the current one); the exact value passes through.
* Rounding shared by both sides is counted once: a covered operation that occurs on both sides
  (`common`) is an opaque leaf (`K`), its value the computed one, the same on both sides; only the
  roundings outside the shared subterms enter the bound. The bound is the better of with and
  without that abstraction (`K = []`).

The bound is `E_a + |x_a − x_b| + E_b`, `E` the propagated rounding error relative to the exact
value `x` with the opaque leaves `K`: `|v_a − v_b| ≤ |v_a − x_a| + |x_a − x_b| + |x_b − v_b|`.
-/
namespace NoCompiler.Rel.Approx
open NoCompiler.Rel NoCompiler.FP Arm64

/-! ## Interval arithmetic -/

theorem le_minR {a b c : Rat} (ha : c ≤ a) (hb : c ≤ b) : c ≤ minR a b := by
  unfold minR; split <;> assumption

theorem maxR_le {a b c : Rat} (ha : a ≤ c) (hb : b ≤ c) : maxR a b ≤ c := by
  unfold maxR; split <;> assumption

/-- `x · y` lies between `x · c` and `x · d` for `y ∈ [c, d]`. -/
theorem mul_between (x c d y : Rat) (hc : c ≤ y) (hd : y ≤ d) :
    minR (x * c) (x * d) ≤ x * y ∧ x * y ≤ maxR (x * c) (x * d) := by
  rcases Rat.le_total (a := 0) (b := x) with hx | hx
  · have h1 := mul_le_mul_l hc hx
    have h2 := mul_le_mul_l hd hx
    exact ⟨Rat.le_trans (minR_le_l _ _) h1, Rat.le_trans h2 (le_maxR_r _ _)⟩
  · have h1 := mul_le_mul_l hc (show 0 ≤ -x by grind)
    have h2 := mul_le_mul_l hd (show 0 ≤ -x by grind)
    have h1' : x * y ≤ x * c := by grind
    have h2' : x * d ≤ x * y := by grind
    exact ⟨Rat.le_trans (minR_le_r _ _) h2', Rat.le_trans h1' (le_maxR_l _ _)⟩

namespace Range

def pt (x : Rat) : Range := ⟨x, x⟩
def add (a b : Range) : Range := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Range) : Range := ⟨-a.hi, -a.lo⟩
def sgn (s : Bool) (a : Range) : Range := if s then a.neg else a
def mul (a b : Range) : Range :=
  ⟨minR (minR (a.lo * b.lo) (a.lo * b.hi)) (minR (a.hi * b.lo) (a.hi * b.hi)),
    maxR (maxR (a.lo * b.lo) (a.lo * b.hi)) (maxR (a.hi * b.lo) (a.hi * b.hi))⟩
/-- The range widened by `e` on each side. -/
def widen (a : Range) (e : Rat) : Range := ⟨a.lo - e, a.hi + e⟩

theorem pt_mem (x : Rat) : (pt x).Mem x := ⟨Rat.le_refl, Rat.le_refl⟩

theorem add_mem {a b : Range} {x y : Rat} (ha : a.Mem x) (hb : b.Mem y) : (a.add b).Mem (x + y) := by
  obtain ⟨_, _⟩ := ha; obtain ⟨_, _⟩ := hb; constructor <;> simp only [add] <;> grind

theorem neg_mem {a : Range} {x : Rat} (ha : a.Mem x) : a.neg.Mem (-x) := by
  obtain ⟨_, _⟩ := ha; constructor <;> simp only [neg] <;> grind

theorem sgn_mem (s : Bool) {a : Range} {x : Rat} (ha : a.Mem x) :
    (a.sgn s).Mem (if s then -x else x) := by
  cases s
  · exact ha
  · exact neg_mem ha

theorem mul_mem {a b : Range} {x y : Rat} (ha : a.Mem x) (hb : b.Mem y) : (a.mul b).Mem (x * y) := by
  obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨l0, h0⟩ := mul_between x b.lo b.hi y hb1 hb2
  obtain ⟨l1, h1⟩ := mul_between b.lo a.lo a.hi x ha1 ha2
  obtain ⟨l2, h2⟩ := mul_between b.hi a.lo a.hi x ha1 ha2
  have c1 : b.lo * x = x * b.lo := Rat.mul_comm _ _
  have c2 : b.hi * x = x * b.hi := Rat.mul_comm _ _
  have c3 : b.lo * a.lo = a.lo * b.lo := Rat.mul_comm _ _
  have c4 : b.lo * a.hi = a.hi * b.lo := Rat.mul_comm _ _
  have c5 : b.hi * a.lo = a.lo * b.hi := Rat.mul_comm _ _
  have c6 : b.hi * a.hi = a.hi * b.hi := Rat.mul_comm _ _
  rw [c1, c3, c4] at l1 h1
  rw [c2, c5, c6] at l2 h2
  constructor
  · simp only [mul]
    refine Rat.le_trans (le_minR ?_ ?_) l0
    · refine Rat.le_trans (le_minR ?_ ?_) l1
      · exact Rat.le_trans (minR_le_l _ _) (minR_le_l _ _)
      · exact Rat.le_trans (minR_le_r _ _) (minR_le_l _ _)
    · refine Rat.le_trans (le_minR ?_ ?_) l2
      · exact Rat.le_trans (minR_le_l _ _) (minR_le_r _ _)
      · exact Rat.le_trans (minR_le_r _ _) (minR_le_r _ _)
  · simp only [mul]
    refine Rat.le_trans h0 (maxR_le ?_ ?_)
    · refine Rat.le_trans h1 (maxR_le ?_ ?_)
      · exact Rat.le_trans (le_maxR_l _ _) (le_maxR_l _ _)
      · exact Rat.le_trans (le_maxR_l _ _) (le_maxR_r _ _)
    · refine Rat.le_trans h2 (maxR_le ?_ ?_)
      · exact Rat.le_trans (le_maxR_r _ _) (le_maxR_l _ _)
      · exact Rat.le_trans (le_maxR_r _ _) (le_maxR_r _ _)

theorem widen_mem {a : Range} {x v e : Rat} (ha : a.Mem x) (he : (v - x).abs ≤ e) :
    (a.widen e).Mem v := by
  obtain ⟨_, _⟩ := ha
  rw [abs_le_iff] at he
  constructor <;> simp only [widen] <;> grind

end Range

/-! ## One operation -/

/-- The exact operation on ranges. -/
def iop : FOp → Range → Range → Range → Range
  | .mul, a, b, _ => a.mul b
  | .add, a, b, _ => a.add b
  | .sub, a, b, _ => a.add b.neg
  | .fma o1 o0, a, b, c => ((a.sgn (o1 != o0)).mul b).add (c.sgn o1)

theorem iop_mem (op : FOp) {A B C : Range} {x y z : Rat} (hx : A.Mem x) (hy : B.Mem y)
    (hz : C.Mem z) : (iop op A B C).Mem (exOp op x y z) := by
  cases op with
  | mul => exact Range.mul_mem hx hy
  | add => exact Range.add_mem hx hy
  | sub =>
    have := Range.add_mem hx (Range.neg_mem hy)
    simp only [exOp, iop]; rw [Rat.sub_eq_add_neg]; exact this
  | fma o1 o0 =>
    exact Range.add_mem (Range.mul_mem (Range.sgn_mem _ hx) hy) (Range.sgn_mem _ hz)

/-- The operands' errors carried through the exact operation. -/
def prop : FOp → Range × Rat → Range × Rat → Range × Rat → Rat
  | .mul, A, B, _ => (A.1.mag + A.2) * B.2 + B.1.mag * A.2
  | .add, A, B, _ => A.2 + B.2
  | .sub, A, B, _ => A.2 + B.2
  | .fma _ _, A, B, C => (A.1.mag + A.2) * B.2 + B.1.mag * A.2 + C.2

theorem sgn_diff (s : Bool) (v x : Rat) :
    ((if s then -v else v) - (if s then -x else x)).abs = (v - x).abs := by
  cases s
  · rfl
  · simp only [ite_true]; rw [show -v - -x = -(v - x) by grind, abs_neg']

theorem sgn_abs (s : Bool) (v : Rat) : (if s then -v else v).abs = v.abs := by
  cases s
  · rfl
  · simp only [ite_true]; rw [abs_neg']

theorem prop_ok (op : FOp) {A B C : Range × Rat} {va vb vc xa xb xc : Rat}
    (hxa : A.1.Mem xa) (hxb : B.1.Mem xb)
    (hea : (va - xa).abs ≤ A.2) (heb : (vb - xb).abs ≤ B.2) (hec : (vc - xc).abs ≤ C.2) :
    (exOp op va vb vc - exOp op xa xb xc).abs ≤ prop op A B C := by
  have ma := Range.abs_le_mag hxa
  have mb := Range.abs_le_mag hxb
  cases op with
  | mul => exact mul_err hea heb ma mb
  | add =>
    simp only [exOp, prop]
    rw [show va + vb - (xa + xb) = (va - xa) + (vb - xb) by grind]
    exact Rat.le_trans (abs_add_le _ _) (by grind)
  | sub =>
    simp only [exOp, prop]
    rw [show va - vb - (xa - xb) = (va - xa) + -(vb - xb) by grind]
    have := abs_add_le (va - xa) (-(vb - xb)); rw [abs_neg'] at this
    grind
  | fma o1 o0 =>
    simp only [exOp, prop]
    have en : ((if (o1 != o0) = true then -va else va) - (if (o1 != o0) = true then -xa else xa)).abs
        ≤ A.2 := by rw [sgn_diff]; exact hea
    have xn : (if (o1 != o0) = true then -xa else xa).abs ≤ A.1.mag := by rw [sgn_abs]; exact ma
    have ez : ((if o1 = true then -vc else vc) - (if o1 = true then -xc else xc)).abs ≤ C.2 := by
      rw [sgn_diff]; exact hec
    have hm := mul_err en heb xn mb
    generalize (if (o1 != o0) = true then -va else va) = n' at hm
    generalize (if (o1 != o0) = true then -xa else xa) = xn' at hm
    generalize (if o1 = true then -vc else vc) = z' at ez
    generalize (if o1 = true then -xc else xc) = xz' at ez
    rw [show n' * vb + z' - (xn' * xb + xz') = (n' * vb - xn' * xb) + (z' - xz') by grind]
    exact Rat.le_trans (abs_add_le _ _) (by grind)

theorem prop_nonneg (op : FOp) {A B C : Range × Rat} (ha : 0 ≤ A.2) (hb : 0 ≤ B.2) (hc : 0 ≤ C.2) :
    0 ≤ prop op A B C := by
  have m1 := Range.mag_nonneg A.1
  have m2 := Range.mag_nonneg B.1
  have t1 := Rat.mul_nonneg (show 0 ≤ A.1.mag + A.2 by grind) hb
  have t2 := Rat.mul_nonneg m2 ha
  cases op <;> simp only [prop] <;> grind

/-- The rounding of each covered operation (`FP/Ops.lean`). -/
theorem opBits_near (dbl : Bool) (op : FOp) {a b c : BitVec (fmtOf dbl).width} {x y z : Rat}
    (ha : fpVal (fmtOf dbl) a = some x) (hb : fpVal (fmtOf dbl) b = some y)
    (hc : ∀ o1 o0, op = .fma o1 o0 → fpVal (fmtOf dbl) c = some z)
    (hm : (exOp op x y z).abs ≤ maxFin (fmtOf dbl)) :
    ∃ r, fpVal (fmtOf dbl) (opBits dbl op a b c) = some r ∧
      (r - exOp op x y z).abs ≤ uR (fmtOf dbl) * (exOp op x y z).abs + etaR (fmtOf dbl) := by
  have hF := fmtOf_ok dbl
  cases op with
  | mul => exact fpMul_near _ hF _ _ ha hb hm
  | add => exact fpAdd_near _ hF _ _ ha hb hm
  | sub => exact fpSub_near _ hF _ _ ha hb hm
  | fma o1 o0 => exact fp3Op_near _ hF o1 o0 _ _ _ ha hb (hc o1 o0 rfl) hm

/-- An operation's result: its exact value's range and its error, if it cannot overflow. -/
def stepR (dbl : Bool) (op : FOp) (A B C : Range × Rat) : Option (Range × Rat) :=
  let I := iop op A.1 B.1 C.1
  let V := I.mag + prop op A B C
  if V ≤ maxFin (fmtOf dbl) then
    some (I, prop op A B C + uR (fmtOf dbl) * V + etaR (fmtOf dbl))
  else none

theorem stepR_sound {dbl : Bool} {op : FOp} {A B C R : Range × Rat}
    {a b c : BitVec (fmtOf dbl).width} {va vb vc xa xb xc : Rat}
    (ha : fpVal (fmtOf dbl) a = some va) (hb : fpVal (fmtOf dbl) b = some vb)
    (hc : ∀ o1 o0, op = .fma o1 o0 → fpVal (fmtOf dbl) c = some vc)
    (hxa : A.1.Mem xa) (hxb : B.1.Mem xb) (hxc : C.1.Mem xc)
    (hea : (va - xa).abs ≤ A.2) (heb : (vb - xb).abs ≤ B.2) (hec : (vc - xc).abs ≤ C.2)
    (ha0 : 0 ≤ A.2) (hb0 : 0 ≤ B.2) (hc0 : 0 ≤ C.2) (h : stepR dbl op A B C = some R) :
    ∃ r, fpVal (fmtOf dbl) (opBits dbl op a b c) = some r ∧ R.1.Mem (exOp op xa xb xc) ∧
      (r - exOp op xa xb xc).abs ≤ R.2 ∧ 0 ≤ R.2 := by
  unfold stepR at h
  simp only at h
  split at h
  · rename_i hV
    cases h
    have hI := iop_mem op hxa hxb hxc (A := A.1) (B := B.1) (C := C.1)
    have hp := prop_ok op hxa hxb hea heb hec (C := C)
    have hp0 := prop_nonneg op ha0 hb0 hc0 (C := C)
    have hmI := Range.abs_le_mag hI
    have hw : (exOp op va vb vc).abs ≤ (iop op A.1 B.1 C.1).mag + prop op A B C := by
      have := abs_le_add (show (exOp op va vb vc - exOp op xa xb xc).abs ≤ prop op A B C from hp) hmI
      grind
    obtain ⟨r, hr, hre⟩ := opBits_near dbl op ha hb hc (Rat.le_trans hw hV)
    have hu0 : 0 ≤ uR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
    have hη0 : 0 ≤ etaR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
    have h4 := mul_le_mul_l hw hu0
    have hV0 : 0 ≤ (iop op A.1 B.1 C.1).mag + prop op A B C := by
      have := Range.mag_nonneg (iop op A.1 B.1 C.1); grind
    have h5 := Rat.mul_nonneg hu0 hV0
    refine ⟨r, hr, hI, ?_, by grind⟩
    have := abs_sub_tri r (exOp op va vb vc) (exOp op xa xb xc)
    grind
  · cases h

/-! ## Exact values with opaque subterms -/

/-! ## Exact unary operations (`fp1Op`: FNEG, FABS) -/

/-- `uf k` is FNEG (`fpK 3 dbl 2`, Exec.lean) of the precision. -/
def negOf (dbl : Bool) (k : Nat) : Bool := k == 3 + 16 * ((if dbl then 1 else 0) + 2 * 2)

/-- `uf k` is FABS (`fpK 3 dbl 1`). -/
def absOf (dbl : Bool) (k : Nat) : Bool := k == 3 + 16 * ((if dbl then 1 else 0) + 2 * 1)

/-- `uf k` is FCVT to the precision `dbl` from the other one (`fpK 4 false 0`, `fpK 5 true 0`). -/
def cvtOf (dbl : Bool) (k : Nat) : Bool := if dbl then k == 4 else k == 21

/-- `uf k` is FSQRT (`fpK 3 dbl 3`). -/
def sqrtOf (dbl : Bool) (k : Nat) : Bool := k == 3 + 16 * ((if dbl then 1 else 0) + 2 * 3)

/-- `uf k` is FDIV (`fpK 1 dbl 1`). -/
def divOf (dbl : Bool) (k : Nat) : Bool := k == 1 + 16 * ((if dbl then 1 else 0) + 2 * 1)

/-- `uf k` is FMAX, FMIN, FMAXNM or FMINNM (`fpK 1 dbl 4..7`): whether a maximum, whether NM. -/
def mmOf (dbl : Bool) (k : Nat) : Option (Bool × Bool) :=
  let b := 1 + 16 * (if dbl then 1 else 0)
  if k = b + 32 * 4 then some (true, false)
  else if k = b + 32 * 5 then some (false, false)
  else if k = b + 32 * 6 then some (true, true)
  else if k = b + 32 * 7 then some (false, true) else none

/-- What the analysis needs of FNEG, FABS and FDIV: the operations on the operands' bits. -/
def UfOk1 (u : Nat → Word → Word → Word → Word) : Prop :=
  ∀ (dbl : Bool) {k : Nat} (a b c : Word),
    (negOf dbl k = true → view dbl (u k a b c) = fpNeg (fmtOf dbl) (view dbl a)) ∧
    (absOf dbl k = true → view dbl (u k a b c) = fpAbs (fmtOf dbl) (view dbl a)) ∧
    (divOf dbl k = true → view dbl (u k a b c) = (fpDiv (fmtOf dbl) .RNE (view dbl a) (view dbl b)).1) ∧
    (sqrtOf dbl k = true → view dbl (u k a b c) = (fpSqrt (fmtOf dbl) .RNE (view dbl a)).1) ∧
    (cvtOf dbl k = true →
      view dbl (u k a b c) = (fpConvert (fmtOf (!dbl)) (fmtOf dbl) .RNE (view (!dbl) a)).1) ∧
    (∀ p, mmOf dbl k = some p →
      view dbl (u k a b c) = fpMinMaxVal (fmtOf dbl) p.1 p.2 (view dbl a) (view dbl b))

theorem neg_val {ρ : Env} {dbl : Bool} (hu1 : UfOk1 ρ.u) {k : Nat} {a b c : Tm} {v : Rat}
    (hn : negOf dbl k = true) (hv : valW dbl (a.W ρ) = some v) :
    valW dbl ((Tm.uf k a b c).W ρ) = some (-v) := by
  show fpVal _ (view dbl (ρ.u k (a.W ρ) (b.W ρ) (c.W ρ))) = _
  rw [(hu1 dbl _ _ _).1 hn, fpVal_neg _ (fmtOf_ok dbl)]
  unfold valW at hv; rw [hv]; rfl

theorem abs_val {ρ : Env} {dbl : Bool} (hu1 : UfOk1 ρ.u) {k : Nat} {a b c : Tm} {v : Rat}
    (hn : absOf dbl k = true) (hv : valW dbl (a.W ρ) = some v) :
    valW dbl ((Tm.uf k a b c).W ρ) = some v.abs := by
  show fpVal _ (view dbl (ρ.u k (a.W ρ) (b.W ρ) (c.W ρ))) = _
  rw [(hu1 dbl _ _ _).2.1 hn, fpVal_abs]
  unfold valW at hv; rw [hv]; rfl

theorem negOf_absOf {dbl : Bool} {k : Nat} (h : negOf dbl k = true) : absOf dbl k = false := by
  cases dbl <;> simp_all [negOf, absOf]

theorem negOf_opOf {dbl : Bool} {k : Nat} (h : negOf dbl k = true) : opOf k = none := by
  cases dbl <;> simp only [negOf, beq_iff_eq] at h <;> subst h <;> rfl

theorem absOf_opOf {dbl : Bool} {k : Nat} (h : absOf dbl k = true) : opOf k = none := by
  cases dbl <;> simp only [absOf, beq_iff_eq] at h <;> subst h <;> rfl

/-- `|x|`'s range. -/
def Range.absR (r : Range) : Range :=
  if 0 ≤ r.lo then r else if r.hi ≤ 0 then r.neg else ⟨0, r.mag⟩

theorem Range.absR_mem {r : Range} {x : Rat} (h : r.Mem x) : r.absR.Mem x.abs := by
  have hm := abs_le_mag h
  obtain ⟨h1, h2⟩ := h
  unfold absR
  split
  · rw [abs_of_nonneg (by grind)]; exact ⟨h1, h2⟩
  · split
    · rw [abs_of_nonpos (by grind)]; exact neg_mem ⟨h1, h2⟩
    · exact ⟨abs_nonneg' x, hm⟩

theorem inv_anti {y z : Rat} (hyz : y ≤ z) (hp : 0 < y * z) : z⁻¹ ≤ y⁻¹ := by
  have hy : y ≠ 0 := by intro h; rw [h, Rat.zero_mul] at hp; exact absurd hp (by decide)
  have hz : z ≠ 0 := by intro h; rw [h, Rat.mul_zero] at hp; exact absurd hp (by decide)
  apply Rat.le_of_mul_le_mul_right _ hp
  have e1 : z⁻¹ * (y * z) = y := by
    rw [Rat.mul_comm y z, ← Rat.mul_assoc, Rat.mul_comm z⁻¹ z, Rat.mul_inv_cancel z hz, Rat.one_mul]
  have e2 : y⁻¹ * (y * z) = z := by
    rw [← Rat.mul_assoc, Rat.mul_comm y⁻¹ y, Rat.mul_inv_cancel y hy, Rat.one_mul]
  rw [e1, e2]; exact hyz

/-- The reciprocals of a range of one sign. -/
def Range.inv (r : Range) : Range := ⟨r.hi⁻¹, r.lo⁻¹⟩

/-- The range is of one sign (0 outside it). -/
def Range.signed (r : Range) : Bool := decide (0 < r.lo) || decide (r.hi < 0)

theorem Range.inv_mem {r : Range} {y : Rat} (hs : r.signed = true) (h : r.Mem y) :
    y ≠ 0 ∧ r.inv.Mem y⁻¹ := by
  obtain ⟨h1, h2⟩ := h
  simp only [signed, Bool.or_eq_true, decide_eq_true_eq] at hs
  have hp : ∀ a b : Rat, (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) → 0 < a * b := by
    intro a b hab
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Rat.mul_pos ha hb
    · have := Rat.mul_pos (show 0 < -a by grind) (show 0 < -b by grind); grind
  refine ⟨by grind, inv_anti h2 (hp y r.hi (by grind)), inv_anti h1 (hp r.lo y (by grind))⟩

/-- The smallest magnitude in a range of one sign. -/
def Range.minAbs (r : Range) : Rat := if 0 < r.lo then r.lo else if r.hi < 0 then -r.hi else 0

theorem Range.minAbs_le {r : Range} {y : Rat} (h : r.Mem y) : r.minAbs ≤ y.abs := by
  obtain ⟨h1, h2⟩ := h
  have := le_abs y; have := neg_le_abs y; have := abs_nonneg' y
  unfold minAbs; split
  · grind
  · split <;> grind

/-- The range of `x / y` from those of `x` and `y` (values with their errors), if the
    denominator's excludes 0 and the quotient cannot overflow. -/
def divRange (dbl : Bool) (A B : Range × Rat) : Option Range :=
  let W := B.1.widen B.2
  if W.signed then
    let I := (A.1.widen A.2).mul W.inv
    if I.mag ≤ maxFin (fmtOf dbl) then some I else none
  else none

theorem divRange_sound {dbl : Bool} {A B : Range × Rat} {I : Range} {va vb xa xb : Rat}
    (hxa : A.1.Mem xa) (hea : (va - xa).abs ≤ A.2) (hxb : B.1.Mem xb) (heb : (vb - xb).abs ≤ B.2)
    (h : divRange dbl A B = some I) :
    vb ≠ 0 ∧ (B.1.widen B.2).Mem vb ∧ I.Mem (va / vb) ∧ I.mag ≤ maxFin (fmtOf dbl) := by
  unfold divRange at h
  simp only at h
  split at h
  · rename_i hs
    split at h
    · rename_i hm
      cases h
      have hb := Range.widen_mem hxb heb
      obtain ⟨hb0, hinv⟩ := Range.inv_mem hs hb
      refine ⟨hb0, hb, ?_, hm⟩
      rw [Rat.div_def]; exact Range.mul_mem (Range.widen_mem hxa hea) hinv
    · cases h
  · cases h

theorem div_val {ρ : Env} {dbl : Bool} (hu1 : UfOk1 ρ.u) {k : Nat} {a b c : Tm} {va vb : Rat}
    (hd : divOf dbl k = true) (ha : valW dbl (a.W ρ) = some va) (hb : valW dbl (b.W ρ) = some vb)
    (hb0 : vb ≠ 0) (hm : (va / vb).abs ≤ maxFin (fmtOf dbl)) :
    ∃ r, valW dbl ((Tm.uf k a b c).W ρ) = some r ∧
      (r - va / vb).abs ≤ uR (fmtOf dbl) * (va / vb).abs + etaR (fmtOf dbl) := by
  show ∃ r, fpVal _ (view dbl (ρ.u k (a.W ρ) (b.W ρ) (c.W ρ))) = some r ∧ _
  rw [(hu1 dbl _ _ _).2.2.1 hd]
  exact fpDiv_near _ (fmtOf_ok dbl) _ _ ha hb hb0 hm

theorem divOf_opOf {dbl : Bool} {k : Nat} (h : divOf dbl k = true) : opOf k = none := by
  cases dbl <;> simp only [divOf, beq_iff_eq] at h <;> subst h <;> rfl

theorem divOf_neg {dbl : Bool} {k : Nat} (h : divOf dbl k = true) : negOf dbl k = false ∧ absOf dbl k = false := by
  cases dbl <;> simp only [divOf, beq_iff_eq] at h <;> subst h <;> decide

/-! ### FSQRT -/

theorem sqrtOf_opOf {dbl : Bool} {k : Nat} (h : sqrtOf dbl k = true) : opOf k = none := by
  cases dbl <;> simp only [sqrtOf, beq_iff_eq] at h <;> subst h <;> rfl

theorem sqrtOf_ne {dbl : Bool} {k : Nat} (h : sqrtOf dbl k = true) :
    negOf dbl k = false ∧ absOf dbl k = false ∧ divOf dbl k = false := by
  cases dbl <;> simp only [sqrtOf, beq_iff_eq] at h <;> subst h <;> decide

theorem uR_le (dbl : Bool) : uR (fmtOf dbl) ≤ 1 / 4 := by
  have hF := fmtOf_ok dbl
  have h1 : uR (fmtOf dbl) ≤ p2 (-2) := p2_mono (by have := hF.frac; omega)
  have h2 : p2 (-2) * p2 2 = 1 := by rw [← p2_add]; exact p2_zero
  have h3 : p2 2 = 4 := by rw [show (2 : Int) = 1 + 1 by rfl, p2_add, p2_one]; grind
  grind

/-- Rational square-root bounds: `sqLo v ² ≤ v ≤ sqHi v ²` (to `2^-128`). -/
def sqK : Nat := 128

def sqLo (v : Rat) : Rat := ((natSqrt (v * p2 (2 * (sqK : Int))).floor.toNat : Nat) : Rat) * p2 (-(sqK : Int))

def sqHi (v : Rat) : Rat :=
  ((natSqrt (v * p2 (2 * (sqK : Int))).ceil.toNat + 1 : Nat) : Rat) * p2 (-(sqK : Int))

theorem p2_sq (k : Int) : p2 (-k) * p2 (-k) * p2 (2 * k) = 1 := by
  rw [← p2_add, ← p2_add, show -k + -k + 2 * k = 0 by omega, p2_zero]

theorem sqLo_spec {v : Rat} (hv : 0 ≤ v) : 0 ≤ sqLo v ∧ sqLo v * sqLo v ≤ v := by
  unfold sqLo
  have hpm := p2_sq (sqK : Int)
  have hP0 := p2_pos (2 * (sqK : Int))
  have hp := p2_pos (-(sqK : Int))
  generalize p2 (2 * (sqK : Int)) = P at hpm hP0 ⊢
  generalize p2 (-(sqK : Int)) = m at hp hpm ⊢
  have hF0 : 0 ≤ (v * P).floor := by
    have := Rat.floor_monotone (Rat.mul_nonneg hv (Rat.le_of_lt hP0))
    rwa [show (0 : Rat).floor = 0 from rfl] at this
  have hFc : (((v * P).floor.toNat : Nat) : Rat) ≤ v * P := by
    have := Rat.floor_le (v * P)
    rw [show (((v * P).floor.toNat : Nat) : Rat) = (((v * P).floor : Int) : Rat) by
      rw [← Int.toNat_of_nonneg hF0]; rfl] ; exact this
  obtain ⟨hq, -⟩ := natSqrt_spec (v * P).floor.toNat
  generalize natSqrt (v * P).floor.toNat = q at hq
  have hq0 : (0 : Rat) ≤ q := by exact_mod_cast Nat.zero_le _
  have hqq : ((q : Rat) * q) ≤ v * P := Rat.le_trans (by exact_mod_cast hq) hFc
  refine ⟨Rat.mul_nonneg hq0 (Rat.le_of_lt hp), ?_⟩
  have e : (q : Rat) * m * ((q : Rat) * m) = ((q : Rat) * q) * (m * m) := by grind
  rw [e]
  have := mul_le_mul_r hqq (Rat.mul_nonneg (Rat.le_of_lt hp) (Rat.le_of_lt hp))
  have e2 : v * P * (m * m) = v := by
    rw [show v * P * (m * m) = v * (m * m * P) by grind, hpm, Rat.mul_one]
  grind

theorem sqHi_spec (v : Rat) : 0 ≤ sqHi v ∧ v ≤ sqHi v * sqHi v := by
  unfold sqHi
  have hpm := p2_sq (sqK : Int)
  have hP0 := p2_pos (2 * (sqK : Int))
  have hp := p2_pos (-(sqK : Int))
  generalize p2 (2 * (sqK : Int)) = P at hpm hP0 ⊢
  generalize p2 (-(sqK : Int)) = m at hp hpm ⊢
  have hFc : v * P ≤ (((v * P).ceil.toNat : Nat) : Rat) := by
    have h1 := Rat.le_ceil (x := v * P)
    have h2 : (((v * P).ceil : Int) : Rat) ≤ (((v * P).ceil.toNat : Nat) : Rat) := by
      have := Int.self_le_toNat (v * P).ceil
      exact_mod_cast this
    exact Rat.le_trans h1 h2
  obtain ⟨-, hq⟩ := natSqrt_spec (v * P).ceil.toNat
  generalize natSqrt (v * P).ceil.toNat = q at hq
  have hq0 : (0 : Rat) ≤ ((q + 1 : Nat) : Rat) := by exact_mod_cast Nat.zero_le _
  have hqq : v * P ≤ ((q + 1 : Nat) : Rat) * ((q + 1 : Nat) : Rat) :=
    Rat.le_trans hFc (by exact_mod_cast Nat.le_of_lt hq)
  refine ⟨Rat.mul_nonneg hq0 (Rat.le_of_lt hp), ?_⟩
  generalize ((q + 1 : Nat) : Rat) = Q at hq0 hqq
  have e : Q * m * (Q * m) = (Q * Q) * (m * m) := by grind
  rw [e]
  have := mul_le_mul_r hqq (Rat.mul_nonneg (Rat.le_of_lt hp) (Rat.le_of_lt hp))
  have e2 : v * P * (m * m) = v := by
    rw [show v * P * (m * m) = v * (m * m * P) by grind, hpm, Rat.mul_one]
  grind

theorem sqrt_val {ρ : Env} {dbl : Bool} (hu1 : UfOk1 ρ.u) {k : Nat} {a b c : Tm} {va B : Rat}
    (hs : sqrtOf dbl k = true) (ha : valW dbl (a.W ρ) = some va) (hx : 0 ≤ va) (hB0 : 0 ≤ B)
    (hB : va ≤ B * B) (hBm : 2 * B ≤ maxFin (fmtOf dbl)) :
    ∃ r, valW dbl ((Tm.uf k a b c).W ρ) = some r ∧
      ∃ w h : Rat, 0 ≤ h ∧ 8 * h ≤ uR (fmtOf dbl) * w ∧ 0 ≤ w - h ∧ (w - h) * (w - h) ≤ va ∧
        va ≤ (w + h) * (w + h) ∧ (r - w).abs ≤ uR (fmtOf dbl) * w + etaR (fmtOf dbl) := by
  show ∃ r, fpVal _ (view dbl (ρ.u k (a.W ρ) (b.W ρ) (c.W ρ))) = some r ∧ _
  rw [(hu1 dbl _ _ _).2.2.2.1 hs]
  exact fpSqrt_near _ (fmtOf_ok dbl) _ ha hx hB0 hB hBm

/-- What FSQRT's rounding gives in rationals: `w ≤ B·(1 + u/4)·…`, the result within
    `[s·(1 − 2u) − η, B·(1 + 2u) + η]` when `s² ≤ x ≤ B²`. -/
theorem sqrt_bounds {u η x s B w h r : Rat} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 4) (hη : 0 ≤ η)
    (hs0 : 0 ≤ s) (hs : s * s ≤ x) (hB0 : 0 ≤ B) (hB : x ≤ B * B)
    (hh0 : 0 ≤ h) (hh : 8 * h ≤ u * w) (hl0 : 0 ≤ w - h) (hl : (w - h) * (w - h) ≤ x)
    (hhi : x ≤ (w + h) * (w + h)) (hr : (r - w).abs ≤ u * w + η) :
    0 ≤ w ∧ w * 31 ≤ B * 32 ∧ s * (1 - 2 * u) - η ≤ r ∧ r ≤ B * (1 + 2 * u) + η := by
  have hw0 : 0 ≤ w := by grind
  have hwB : w - h ≤ B := le_of_sq_le hl0 hB0 (Rat.le_trans hl hB)
  have hsw : s ≤ w + h := le_of_sq_le hs0 (by grind) (Rat.le_trans hs hhi)
  have huw : u * w ≤ w / 4 := by have := mul_le_mul_r hu hw0; grind
  have hw32 : w * 31 ≤ B * 32 := by grind
  have huw2 : u * w * 31 ≤ u * B * 32 := by
    have := mul_le_mul_l hw32 hu0; grind
  have huB : 0 ≤ u * B := Rat.mul_nonneg hu0 hB0
  have huuB : u * (u * B) ≤ u * B / 4 := by have := mul_le_mul_r hu huB; grind
  have hrw := le_abs (r - w)
  have hrw' := neg_le_abs (r - w)
  refine ⟨hw0, hw32, ?_, ?_⟩
  · -- `s(1 − 2u) ≤ (w + uw/8)(1 − 2u) ≤ (1 − u)w`
    have h1 : s * (1 - 2 * u) ≤ (w + h) * (1 - 2 * u) := mul_le_mul_r hsw (by grind)
    have h2 : (w + h) * (1 - 2 * u) ≤ w + h - 2 * (u * w) := by
      have : 0 ≤ h * u := Rat.mul_nonneg hh0 hu0; grind
    grind
  · -- `w ≤ B + uB/7`, `r ≤ (1 + u)w + η`
    have h1 : u * w ≤ u * (B + u * B * 32 / 31 / 8) := by
      apply mul_le_mul_l _ hu0; grind
    have : u * (B + u * B * 32 / 31 / 8) = u * B + u * (u * B) * 4 / 31 := by grind
    grind

/-- The range of FSQRT's result from its operand's (value and error): the operand's range must
    be nonnegative, and the root not overflow. -/
def sqrtRange (dbl : Bool) (A : Range × Rat) : Option Range :=
  let W := A.1.widen A.2
  if 0 ≤ W.lo then
    let B := sqHi W.hi
    if 2 * B ≤ maxFin (fmtOf dbl) then
      some ⟨sqLo W.lo * (1 - 2 * uR (fmtOf dbl)) - etaR (fmtOf dbl),
        B * (1 + 2 * uR (fmtOf dbl)) + etaR (fmtOf dbl)⟩
    else none
  else none

theorem sqrtRange_sound {ρ : Env} {dbl : Bool} (hu1 : UfOk1 ρ.u) {k : Nat} {a b c : Tm}
    {A : Range × Rat} {I : Range} {va xa : Rat} (hs : sqrtOf dbl k = true)
    (ha : valW dbl (a.W ρ) = some va) (hxa : A.1.Mem xa) (hea : (va - xa).abs ≤ A.2)
    (h : sqrtRange dbl A = some I) :
    ∃ r, valW dbl ((Tm.uf k a b c).W ρ) = some r ∧ I.Mem r := by
  unfold sqrtRange at h
  simp only at h
  split at h
  · rename_i hlo
    split at h
    · rename_i hBm
      cases h
      have hW := Range.widen_mem hxa hea
      generalize A.1.widen A.2 = W at hW hlo hBm
      obtain ⟨hW1, hW2⟩ := hW
      obtain ⟨hB0, hB⟩ := sqHi_spec W.hi
      obtain ⟨hs0, hsq⟩ := sqLo_spec hlo
      have hx : 0 ≤ va := Rat.le_trans hlo hW1
      obtain ⟨r, hr, w, e, he0, he, hl0, hl, hhi, hre⟩ :=
        sqrt_val (b := b) (c := c) hu1 hs ha hx hB0 (Rat.le_trans hW2 hB) hBm
      obtain ⟨-, -, h1, h2⟩ := sqrt_bounds (Rat.le_of_lt (p2_pos _)) (uR_le dbl)
        (Rat.le_of_lt (p2_pos _)) hs0 (Rat.le_trans hsq hW1) hB0 (Rat.le_trans hW2 hB) he0 he hl0
        hl hhi hre
      exact ⟨r, hr, h1, h2⟩
    · cases h
  · cases h

/-- `|w1 − w2| ≤ h1 + h2 + g/(2s)` when `(wi − hi)² ≤ xi ≤ (wi + hi)²`, `s² ≤ xi`, `|x1 − x2| ≤ g`. -/
theorem sq_gap {w1 h1 x1 w2 h2 x2 s g : Rat} (hs : 0 < s) (hg : (x1 - x2).abs ≤ g)
    (hl1 : 0 ≤ w1 - h1) (hlo1 : (w1 - h1) * (w1 - h1) ≤ x1)
    (h20 : 0 ≤ h2) (hl2 : 0 ≤ w2 - h2)
    (hhi2 : x2 ≤ (w2 + h2) * (w2 + h2)) (hs2 : s * s ≤ x2) (h10 : 0 ≤ h1) :
    w1 - w2 ≤ h1 + h2 + g * (2 * s)⁻¹ := by
  have hg0 : 0 ≤ g := Rat.le_trans (abs_nonneg' _) hg
  have hi0 : 0 ≤ g * (2 * s)⁻¹ :=
    Rat.mul_nonneg hg0 (Rat.le_of_lt (Rat.inv_pos.2 (by grind)))
  by_cases hc : w1 - h1 ≤ w2 + h2
  · grind
  · have hlt : w2 + h2 < w1 - h1 := Rat.not_le.1 hc
    have hs2' : s ≤ w2 + h2 := le_of_sq_le (Rat.le_of_lt hs) (by grind) (Rat.le_trans hs2 hhi2)
    -- `(lo1 − hi2)·2s ≤ (lo1 − hi2)(lo1 + hi2) = lo1² − hi2² ≤ x1 − x2 ≤ g`
    have hd0 : 0 ≤ (w1 - h1) - (w2 + h2) := by grind
    have h1' : ((w1 - h1) - (w2 + h2)) * (2 * s) ≤ ((w1 - h1) - (w2 + h2)) * ((w1 - h1) + (w2 + h2)) :=
      mul_le_mul_l (by grind) hd0
    have h2' : ((w1 - h1) - (w2 + h2)) * ((w1 - h1) + (w2 + h2)) =
        (w1 - h1) * (w1 - h1) - (w2 + h2) * (w2 + h2) := by grind
    have hx := le_abs (x1 - x2)
    have h3 : ((w1 - h1) - (w2 + h2)) * (2 * s) ≤ g := by grind
    have h4 : (w1 - h1) - (w2 + h2) ≤ g * (2 * s)⁻¹ := by
      have := mul_le_mul_r h3 (Rat.le_of_lt (Rat.inv_pos.2 (show 0 < 2 * s by grind)))
      rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at this
    grind

/-! ### FCVT -/

theorem cvtOf_opOf {dbl : Bool} {k : Nat} (h : cvtOf dbl k = true) : opOf k = none := by
  cases dbl <;> simp only [cvtOf, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at h <;> subst h <;> rfl

theorem cvtOf_neg {dbl : Bool} {k : Nat} (h : cvtOf dbl k = true) : negOf dbl k = false := by
  cases dbl <;> simp only [cvtOf, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at h <;> subst h <;> decide

theorem absOf_cvt {dbl : Bool} {k : Nat} (h : absOf dbl k = true) : cvtOf dbl k = false := by
  cases dbl <;> simp only [absOf, beq_iff_eq] at h <;> subst h <;> decide

theorem divOf_cvt {dbl : Bool} {k : Nat} (h : divOf dbl k = true) : cvtOf dbl k = false := by
  cases dbl <;> simp only [divOf, beq_iff_eq] at h <;> subst h <;> decide

theorem sqrtOf_cvt {dbl : Bool} {k : Nat} (h : sqrtOf dbl k = true) : cvtOf dbl k = false := by
  cases dbl <;> simp only [sqrtOf, beq_iff_eq] at h <;> subst h <;> decide

theorem cvt_val {ρ : Env} {dbl : Bool} (hu1 : UfOk1 ρ.u) {k : Nat} {a b c : Tm} {va : Rat}
    (hc : cvtOf dbl k = true) (ha : valW (!dbl) (a.W ρ) = some va) (hm : va.abs ≤ maxFin (fmtOf dbl)) :
    ∃ r, valW dbl ((Tm.uf k a b c).W ρ) = some r ∧
      (r - va).abs ≤ uR (fmtOf dbl) * va.abs + etaR (fmtOf dbl) := by
  show ∃ r, fpVal _ (view dbl (ρ.u k (a.W ρ) (b.W ρ) (c.W ρ))) = some r ∧ _
  rw [(hu1 dbl _ _ _).2.2.2.2.1 hc]
  exact fpConvert_near _ _ (fmtOf_ok dbl) _ ha hm

/-! ### FMAX / FMIN -/

theorem mmOf_k {dbl : Bool} {k : Nat} {p : Bool × Bool} (h : mmOf dbl k = some p) :
    ∃ j, j < 4 ∧ k = 1 + 16 * (if dbl then 1 else 0) + 32 * (4 + j) := by
  by_cases h0 : k = 1 + 16 * (if dbl then 1 else 0) + 32 * 4
  · exact ⟨0, by omega, by omega⟩
  by_cases h1 : k = 1 + 16 * (if dbl then 1 else 0) + 32 * 5
  · exact ⟨1, by omega, by omega⟩
  by_cases h2 : k = 1 + 16 * (if dbl then 1 else 0) + 32 * 6
  · exact ⟨2, by omega, by omega⟩
  by_cases h3 : k = 1 + 16 * (if dbl then 1 else 0) + 32 * 7
  · exact ⟨3, by omega, by omega⟩
  simp only [mmOf, h0, h1, h2, h3, ↓reduceIte, reduceCtorEq] at h

theorem mmOf_ne {dbl : Bool} {k : Nat} {p : Bool × Bool} (h : mmOf dbl k = some p) :
    opOf k = none ∧ negOf dbl k = false ∧ absOf dbl k = false ∧ divOf dbl k = false ∧
      sqrtOf dbl k = false ∧ cvtOf dbl k = false := by
  obtain ⟨j, hj, rfl⟩ := mmOf_k h
  cases dbl <;> rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

def Range.maxR (a b : Range) : Range := ⟨max a.lo b.lo, max a.hi b.hi⟩
def Range.minR (a b : Range) : Range := ⟨min a.lo b.lo, min a.hi b.hi⟩

theorem Range.maxR_mem {a b : Range} {x y : Rat} (ha : a.Mem x) (hb : b.Mem y) :
    (a.maxR b).Mem (max x y) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  constructor <;> simp only [Range.maxR] <;> grind

theorem Range.minR_mem {a b : Range} {x y : Rat} (ha : a.Mem x) (hb : b.Mem y) :
    (a.minR b).Mem (min x y) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  constructor <;> simp only [Range.minR] <;> grind

/-- The range of FMAX/FMIN's value from its operands' computed values' ranges. -/
def mmRange (isMax : Bool) (a b : Range) : Range := if isMax then a.maxR b else a.minR b

theorem mm_val {ρ : Env} {dbl : Bool} (hu1 : UfOk1 ρ.u) {k : Nat} {a b c : Tm} {p : Bool × Bool}
    {va vb : Rat} (hm : mmOf dbl k = some p) (ha : valW dbl (a.W ρ) = some va)
    (hb : valW dbl (b.W ρ) = some vb) :
    valW dbl ((Tm.uf k a b c).W ρ) = some (if p.1 then max va vb else min va vb) := by
  show fpVal _ (view dbl (ρ.u k (a.W ρ) (b.W ρ) (c.W ρ))) = _
  rw [(hu1 dbl _ _ _).2.2.2.2.2 p hm]
  exact fpMinMax_val _ (fmtOf_ok dbl) _ _ _ _ ha hb

theorem mmRange_mem {isMax : Bool} {a b : Range} {x y : Rat} (ha : a.Mem x) (hb : b.Mem y) :
    (mmRange isMax a b).Mem (if isMax then max x y else min x y) := by
  unfold mmRange; cases isMax
  · exact Range.minR_mem ha hb
  · exact Range.maxR_mem ha hb

/-- The exact value, the subterms `K` opaque: their computed values are leaves. -/
def exK (ρ : Env) (dbl : Bool) (K : List Tm) : Tm → Rat
  | .uf k a b c =>
    match opOf k with
    | some (d, op) =>
      if d = dbl then
        if K.contains (.uf k a b c) then leafV ρ dbl (.uf k a b c)
        else exOp op (exK ρ dbl K a) (exK ρ dbl K b) (exK ρ dbl K c)
      else leafV ρ dbl (.uf k a b c)
    | none =>
      if negOf dbl k then -exK ρ dbl K a
      else if cvtOf dbl k then exK ρ (!dbl) K a
      else leafV ρ dbl (.uf k a b c)
  | t => leafV ρ dbl t

theorem exK_op {ρ : Env} {dbl : Bool} {K : List Tm} {k : Nat} {op : FOp} {a b c : Tm}
    (hop : opOf k = some (dbl, op)) (hK : K.contains (.uf k a b c) = false) :
    exK ρ dbl K (.uf k a b c) = exOp op (exK ρ dbl K a) (exK ρ dbl K b) (exK ρ dbl K c) := by
  simp only [exK, hop, ↓reduceIte, hK, Bool.false_eq_true]

theorem exK_opaque {ρ : Env} {dbl : Bool} {K : List Tm} {k : Nat} {op : FOp} {a b c : Tm}
    (hop : opOf k = some (dbl, op)) (hK : K.contains (.uf k a b c) = true) :
    exK ρ dbl K (.uf k a b c) = leafV ρ dbl (.uf k a b c) := by
  simp only [exK, hop, ↓reduceIte, hK]

/-- A leaf's range: the declared input ranges. -/
def leafR (rng : List (Tm × Range)) (t : Tm) : Option (Range × Rat) :=
  match rng.find? (fun p => p.1 == t) with
  | some p => some (p.2, 0)
  | none => none

/-- A leaf's range, at the declared ranges' precision `D` only. -/
def leafD (rng : List (Tm × Range)) (D dbl : Bool) (t : Tm) : Option (Range × Rat) :=
  if dbl = D then leafR rng t else none

/-- Forward error analysis over ranges: for a term, the range of its exact value (`exK`) and a
    bound on its computed value's distance from it. An opaque subterm (in `K`) is a leaf: its
    range is its computed value's (the exact range widened by the error), its error 0. -/
def inferKD (rng : List (Tm × Range)) (D dbl : Bool) (K : List Tm) : Tm → Option (Range × Rat)
  | .uf k a b c =>
    match opOf k with
    | some (d, op) =>
      if d = dbl then
        match inferKD rng D dbl K a, inferKD rng D dbl K b,
            (match op with | .fma _ _ => inferKD rng D dbl K c | _ => some (Range.pt 0, 0)) with
        | some A, some B, some C =>
          match stepR dbl op A B C with
          | some R => if K.contains (.uf k a b c) then some (R.1.widen R.2, 0) else some R
          | none => none
        | _, _, _ => none
      else leafD rng D dbl (.uf k a b c)
    | none =>
      if negOf dbl k then (inferKD rng D dbl K a).map fun A => (A.1.neg, A.2)
      else if absOf dbl k then (inferKD rng D dbl K a).map fun A => ((A.1.widen A.2).absR, 0)
      else if divOf dbl k then
        match inferKD rng D dbl K a, inferKD rng D dbl K b with
        | some A, some B =>
          (divRange dbl A B).map fun I =>
            (I.widen (uR (fmtOf dbl) * I.mag + etaR (fmtOf dbl)), 0)
        | _, _ => none
      else if sqrtOf dbl k then
        match inferKD rng D dbl K a with
        | some A => (sqrtRange dbl A).map fun I => (I, 0)
        | none => none
      else if cvtOf dbl k then
        match inferKD rng D (!dbl) K a with
        | some A =>
          if (A.1.widen A.2).mag ≤ maxFin (fmtOf dbl) then
            some (A.1, A.2 + uR (fmtOf dbl) * (A.1.widen A.2).mag + etaR (fmtOf dbl))
          else none
        | none => none
      else
        match mmOf dbl k with
        | some p =>
          match inferKD rng D dbl K a, inferKD rng D dbl K b with
          | some A, some B => some (mmRange p.1 (A.1.widen A.2) (B.1.widen B.2), 0)
          | _, _ => none
        | none => leafD rng D dbl (.uf k a b c)
  | .lit w => match valW dbl w with | some v => some (.pt v, 0) | none => none
  | t => leafD rng D dbl t

/-- The analysis at the declared ranges' precision. -/
def inferK (rng : List (Tm × Range)) (dbl : Bool) (K : List Tm) (t : Tm) : Option (Range × Rat) :=
  inferKD rng dbl dbl K t

/-- What `inferK` promises of a term. -/
def GoodK (ρ : Env) (dbl : Bool) (K : List Tm) (t : Tm) (b : Range × Rat) : Prop :=
  ∃ v, valW dbl (t.W ρ) = some v ∧ b.1.Mem (exK ρ dbl K t) ∧ (v - exK ρ dbl K t).abs ≤ b.2 ∧ 0 ≤ b.2

theorem zero_le_zero_abs : ((0 : Rat)).abs ≤ 0 := by decide

theorem leafR_sound {ρ : Env} {dbl : Bool} {K : List Tm} {rng : List (Tm × Range)}
    (hr : RangesOk ρ dbl rng) {t : Tm} {b : Range × Rat} (h : leafR rng t = some b)
    (hex : exK ρ dbl K t = leafV ρ dbl t) : GoodK ρ dbl K t b := by
  unfold leafR at h
  split at h
  · rename_i p hp
    cases h
    have hm := List.mem_of_find?_eq_some hp
    have he := List.find?_some hp
    simp only [beq_iff_eq] at he
    obtain ⟨v, hv, hb⟩ := hr p hm
    rw [he] at hv
    refine ⟨v, hv, ?_, ?_, Rat.le_refl⟩
    · rw [hex, leafV, hv]; exact hb
    · rw [hex, leafV, hv, Option.getD_some, Rat.sub_self]; exact zero_le_zero_abs
  · cases h

theorem leafD_sound {ρ : Env} {D dbl : Bool} {K : List Tm} {rng : List (Tm × Range)}
    (hr : RangesOk ρ D rng) {t : Tm} {b : Range × Rat} (h : leafD rng D dbl t = some b)
    (hex : exK ρ dbl K t = leafV ρ dbl t) : GoodK ρ dbl K t b := by
  unfold leafD at h
  split at h
  · rename_i hd; subst hd; exact leafR_sound hr h hex
  · cases h

theorem inferKD_sound {ρ : Env} {D : Bool} {K : List Tm} {rng : List (Tm × Range)}
    (hr : RangesOk ρ D rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) :
    ∀ (t : Tm) {dbl : Bool} {b : Range × Rat}, inferKD rng D dbl K t = some b → GoodK ρ dbl K t b := by
  intro t
  induction t
  case uf k a b c iha ihb ihc =>
    intro dbl bnd h
    unfold inferKD at h
    split at h
    · rename_i d op hop
      split at h
      · subst d
        split at h
        · rename_i A B C hA hB hC
          split at h
          · rename_i R hR
            obtain ⟨va, hva, hxa, hea, hea0⟩ := iha hA
            obtain ⟨vb, hvb, hxb, heb, heb0⟩ := ihb hB
            -- the third operand: an fma's addend, else nothing
            have hC' : ∃ vc xc, (∀ o1 o0, op = .fma o1 o0 → valW dbl (c.W ρ) = some vc ∧
                xc = exK ρ dbl K c) ∧ C.1.Mem xc ∧ (vc - xc).abs ≤ C.2 ∧ 0 ≤ C.2 := by
              cases op with
              | fma o1 o0 =>
                obtain ⟨vc, hvc, hxc, hec, hec0⟩ := ihc hC
                exact ⟨vc, _, fun _ _ _ => ⟨hvc, rfl⟩, hxc, hec, hec0⟩
              | _ =>
                simp only [Option.some.injEq] at hC; subst hC
                refine ⟨0, 0, fun _ _ h => ?_, Range.pt_mem 0, ?_, Rat.le_refl⟩
                · cases h
                · rw [Rat.sub_self]; exact zero_le_zero_abs
            obtain ⟨vc, xc, hcc, hxc, hec, hec0⟩ := hC'
            have hW : (Tm.uf k a b c).W ρ = ρ.u k (a.W ρ) (b.W ρ) (c.W ρ) := rfl
            unfold valW at hva hvb
            have hop' : exOp op (exK ρ dbl K a) (exK ρ dbl K b) (exK ρ dbl K c) =
                exOp op (exK ρ dbl K a) (exK ρ dbl K b) xc := by
              cases op with
              | fma o1 o0 => rw [(hcc o1 o0 rfl).2]
              | _ => rfl
            obtain ⟨r, hr', hxr, hre, hre0⟩ := stepR_sound (c := Approx.view dbl (c.W ρ)) hva hvb
              (fun o1 o0 h => (hcc o1 o0 h).1) hxa hxb hxc hea heb hec hea0 heb0 hec0 hR
            have hvr : valW dbl ((Tm.uf k a b c).W ρ) = some r := by
              unfold valW; rw [hW, hu hop]; exact hr'
            split at h
            · rename_i hK
              cases h
              have hex : exK ρ dbl K (.uf k a b c) = r := by
                rw [exK_opaque hop hK, leafV, hvr, Option.getD_some]
              refine ⟨r, hvr, ?_, ?_, Rat.le_refl⟩
              · rw [hex]; exact Range.widen_mem hxr hre
              · rw [hex, Rat.sub_self]; exact zero_le_zero_abs
            · cases h
              rename_i hK
              have hex : exK ρ dbl K (.uf k a b c) =
                  exOp op (exK ρ dbl K a) (exK ρ dbl K b) xc := by
                rw [← hop']; exact exK_op hop (by simpa using hK)
              refine ⟨r, hvr, ?_, ?_, hre0⟩
              · rw [hex]; exact hxr
              · rw [hex]; exact hre
          · cases h
        · cases h
      · exact leafD_sound hr h (by simp [exK, hop, *])
    · rename_i hop
      split at h
      · rename_i hn
        cases hA : inferKD rng D dbl K a with
        | none => rw [hA] at h; cases h
        | some A =>
          rw [hA] at h; cases h
          obtain ⟨va, hva, hxa, hea, hea0⟩ := iha hA
          have hex : exK ρ dbl K (.uf k a b c) = -exK ρ dbl K a := by simp [exK, hop, hn]
          refine ⟨-va, neg_val hu1 hn hva, ?_, ?_, hea0⟩
          · rw [hex]; exact Range.neg_mem hxa
          · rw [hex, show -va - -exK ρ dbl K a = -(va - exK ρ dbl K a) by grind, abs_neg']
            exact hea
      · rename_i hn
        split at h
        · rename_i hb
          cases hA : inferKD rng D dbl K a with
          | none => rw [hA] at h; cases h
          | some A =>
            rw [hA] at h; cases h
            obtain ⟨va, hva, hxa, hea, -⟩ := iha hA
            have hv := abs_val (b := b) (c := c) hu1 hb hva
            have hex : exK ρ dbl K (.uf k a b c) = va.abs := by
              simp only [exK, hop, hn, absOf_cvt hb, Bool.false_eq_true, ↓reduceIte, leafV, hv,
                Option.getD_some]
            refine ⟨va.abs, hv, ?_, ?_, Rat.le_refl⟩
            · rw [hex]; exact Range.absR_mem (Range.widen_mem hxa hea)
            · rw [hex, Rat.sub_self]; exact zero_le_zero_abs
        · rename_i hb
          split at h
          · rename_i hd
            split at h
            · rename_i A B hA hB
              cases hI : divRange dbl A B with
              | none => rw [hI] at h; cases h
              | some I =>
                rw [hI] at h; cases h
                obtain ⟨va, hva, hxa, hea, -⟩ := iha hA
                obtain ⟨vb, hvb, hxb, heb, -⟩ := ihb hB
                obtain ⟨hb0, -, hq, hm⟩ := divRange_sound hxa hea hxb heb hI
                have hqm := Range.abs_le_mag hq
                obtain ⟨r, hr', hre⟩ := div_val (c := c) hu1 hd hva hvb hb0 (Rat.le_trans hqm hm)
                have hex : exK ρ dbl K (.uf k a b c) = r := by
                  simp only [exK, hop, hn, divOf_cvt hd, Bool.false_eq_true, ↓reduceIte, leafV, hr',
                    Option.getD_some]
                have hu0 : 0 ≤ uR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
                have := mul_le_mul_l hqm hu0
                refine ⟨r, hr', ?_, ?_, Rat.le_refl⟩
                · rw [hex]; exact Range.widen_mem hq (Rat.le_trans hre (by grind))
                · rw [hex, Rat.sub_self]; exact zero_le_zero_abs
            · cases h
          · rename_i hd
            split at h
            · rename_i hs
              split at h
              · rename_i A hA
                cases hI : sqrtRange dbl A with
                | none => rw [hI] at h; cases h
                | some I =>
                  rw [hI] at h; cases h
                  obtain ⟨va, hva, hxa, hea, -⟩ := iha hA
                  obtain ⟨r, hr', hI'⟩ := sqrtRange_sound (b := b) (c := c) hu1 hs hva hxa hea hI
                  have hex : exK ρ dbl K (.uf k a b c) = r := by
                    simp only [exK, hop, hn, sqrtOf_cvt hs, Bool.false_eq_true, ↓reduceIte, leafV, hr',
                      Option.getD_some]
                  refine ⟨r, hr', ?_, ?_, Rat.le_refl⟩
                  · rw [hex]; exact hI'
                  · rw [hex, Rat.sub_self]; exact zero_le_zero_abs
              · cases h
            · rename_i hsq
              split at h
              · rename_i hc
                split at h
                · rename_i A hA
                  split at h
                  · rename_i hV
                    cases h
                    obtain ⟨va, hva, hxa, hea, hea0⟩ := iha hA
                    have hW := Range.widen_mem hxa hea
                    have hvm := Range.abs_le_mag hW
                    obtain ⟨r, hr', hre⟩ := cvt_val (b := b) (c := c) hu1 hc hva (Rat.le_trans hvm hV)
                    have hex : exK ρ dbl K (.uf k a b c) = exK ρ (!dbl) K a := by
                      simp [exK, hop, hn, hc]
                    have hu0 : 0 ≤ uR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
                    have hη0 : 0 ≤ etaR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
                    have hmag := Range.mag_nonneg (A.1.widen A.2)
                    refine ⟨r, hr', ?_, ?_, ?_⟩
                    · rw [hex]; exact hxa
                    · rw [hex]
                      have := abs_sub_tri r va (exK ρ (!dbl) K a)
                      have := mul_le_mul_l hvm hu0
                      grind
                    · have := Rat.mul_nonneg hu0 hmag; grind
                  · cases h
                · cases h
              · rename_i hc
                split at h
                · rename_i p hm
                  split at h
                  · rename_i A B hA hB
                    cases h
                    obtain ⟨va, hva, hxa, hea, -⟩ := iha hA
                    obtain ⟨vb, hvb, hxb, heb, -⟩ := ihb hB
                    have hr' := mm_val (c := c) hu1 hm hva hvb
                    have hex : exK ρ dbl K (.uf k a b c) = (if p.1 then max va vb else min va vb) := by
                      simp only [exK, hop, hn, hc, Bool.false_eq_true, ↓reduceIte, leafV, hr',
                        Option.getD_some]
                    refine ⟨_, hr', ?_, ?_, Rat.le_refl⟩
                    · rw [hex]; exact mmRange_mem (Range.widen_mem hxa hea) (Range.widen_mem hxb heb)
                    · rw [hex, Rat.sub_self]; exact zero_le_zero_abs
                  · cases h
                · exact leafD_sound hr h (by simp [exK, hop, hn, hc])
  case lit w =>
    intro dbl bnd h
    simp only [inferKD] at h
    split at h
    · rename_i v hv
      cases h
      have hv' : valW dbl ((Tm.lit w).W ρ) = some v := hv
      have hx : exK ρ dbl K (.lit w) = v := by simp only [exK, leafV, hv', Option.getD_some]
      refine ⟨v, hv', ?_, ?_, Rat.le_refl⟩
      · rw [hx]; exact Range.pt_mem v
      · rw [hx, Rat.sub_self]; exact zero_le_zero_abs
    · cases h
  all_goals
    intro dbl bnd h
    exact leafD_sound hr (by simpa [inferKD] using h) (by simp [exK])

theorem inferK_sound {ρ : Env} {dbl : Bool} {K : List Tm} {rng : List (Tm × Range)}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) :
    ∀ (t : Tm) {b : Range × Rat}, inferK rng dbl K t = some b → GoodK ρ dbl K t b :=
  fun t _ h => inferKD_sound hr hu hu1 t h

/-! ## Exact values as sparse polynomials with rational coefficients -/

/-- A monomial: a rational coefficient and a product of leaves (kept sorted). -/
abbrev RMono := Rat × List Tm

def rmonoV (ρ : Env) (dbl : Bool) (m : RMono) : Rat := m.1 * prodL ρ dbl m.2

def rpolyV (ρ : Env) (dbl : Bool) (p : List RMono) : Rat := p.foldr (fun m acc => rmonoV ρ dbl m + acc) 0

/-- The order of monomials (any order is sound; a total one makes equal monomials meet). -/
def cmpL : List Tm → List Tm → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: l, b :: m => match Tm.cmp a b with | .eq => cmpL l m | o => o

/-- Add a monomial: merged with an equal one (dropped if the sum is 0), else inserted in order. -/
def addM (m : RMono) : List RMono → List RMono
  | [] => if m.1 = 0 then [] else [m]
  | n :: p =>
    if n.2 == m.2 then (if n.1 + m.1 = 0 then p else (n.1 + m.1, n.2) :: p)
    else if cmpL m.2 n.2 == .lt then (if m.1 = 0 then n :: p else m :: n :: p)
    else n :: addM m p

theorem addM_sound (ρ : Env) (dbl : Bool) (m : RMono) :
    ∀ p, rpolyV ρ dbl (addM m p) = rmonoV ρ dbl m + rpolyV ρ dbl p
  | [] => by
    unfold addM; split
    · rename_i h; simp only [rpolyV, rmonoV, h, List.foldr_nil, Rat.zero_mul]; grind
    · simp [rpolyV]
  | n :: p => by
    unfold addM
    split
    · rename_i he
      simp only [beq_iff_eq] at he
      split
      · rename_i h0
        simp only [rpolyV, List.foldr_cons, rmonoV, he]
        have : n.1 * prodL ρ dbl m.2 + m.1 * prodL ρ dbl m.2 = 0 := by
          rw [← Rat.add_mul, h0, Rat.zero_mul]
        grind
      · simp only [rpolyV, List.foldr_cons, rmonoV, he]; rw [Rat.add_mul]; grind
    · split
      · split
        · rename_i h0; simp only [rpolyV, rmonoV, h0, List.foldr_cons, Rat.zero_mul]; grind
        · simp [rpolyV]
      · simp only [rpolyV, List.foldr_cons] at *
        rw [show List.foldr (fun m acc => rmonoV ρ dbl m + acc) 0 (addM m p) = rpolyV ρ dbl (addM m p)
          from rfl, addM_sound ρ dbl m p]
        simp only [rpolyV]; grind

/-- Add the monomials of `l` to `acc`. -/
def addAll (l acc : List RMono) : List RMono := l.foldr addM acc

theorem addAll_sound (ρ : Env) (dbl : Bool) (acc : List RMono) :
    ∀ l, rpolyV ρ dbl (addAll l acc) = rpolyV ρ dbl l + rpolyV ρ dbl acc
  | [] => by simp only [addAll, rpolyV, List.foldr_nil]; grind
  | m :: l => by
    show rpolyV ρ dbl (addM m (addAll l acc)) = _
    rw [addM_sound, addAll_sound ρ dbl acc l]
    simp only [rpolyV, List.foldr_cons]; grind

def rneg (p : List RMono) : List RMono := p.map fun m => (-m.1, m.2)

theorem rneg_sound (ρ : Env) (dbl : Bool) : ∀ p, rpolyV ρ dbl (rneg p) = -rpolyV ρ dbl p
  | [] => by simp [rneg, rpolyV]
  | m :: p => by
    have := rneg_sound ρ dbl p
    simp only [rneg, rpolyV, List.map_cons, List.foldr_cons, rmonoV] at this ⊢
    rw [this, Rat.neg_mul]; grind

def rsgn (s : Bool) (p : List RMono) : List RMono := if s then rneg p else p

theorem rsgn_sound (ρ : Env) (dbl : Bool) (s : Bool) (p : List RMono) :
    rpolyV ρ dbl (rsgn s p) = if s then -rpolyV ρ dbl p else rpolyV ρ dbl p := by
  cases s
  · rfl
  · exact rneg_sound ρ dbl p

/-- `m · q`, each product's leaves sorted. -/
def scaleM (m : RMono) (q : List RMono) : List RMono :=
  q.map fun n => (m.1 * n.1, isort (m.2 ++ n.2))

theorem scaleM_sound (ρ : Env) (dbl : Bool) (m : RMono) :
    ∀ q, rpolyV ρ dbl (scaleM m q) = rmonoV ρ dbl m * rpolyV ρ dbl q
  | [] => by simp [scaleM, rpolyV]
  | n :: q => by
    have := scaleM_sound ρ dbl m q
    simp only [scaleM, rpolyV, List.map_cons, List.foldr_cons, rmonoV] at this ⊢
    rw [this, prodL_perm ρ dbl (isort_perm _), prodL_append]
    grind

def rmul (p q : List RMono) : List RMono := p.foldr (fun m acc => addAll (scaleM m q) acc) []

theorem rmul_sound (ρ : Env) (dbl : Bool) (q : List RMono) :
    ∀ p, rpolyV ρ dbl (rmul p q) = rpolyV ρ dbl p * rpolyV ρ dbl q
  | [] => by simp [rmul, rpolyV]
  | m :: p => by
    show rpolyV ρ dbl (addAll (scaleM m q) (rmul p q)) = _
    rw [addAll_sound, scaleM_sound, rmul_sound ρ dbl q p]
    simp only [rpolyV, List.foldr_cons]; grind

/-- A constant. -/
def constP (x : Rat) : List RMono := if x = 0 then [] else [(x, [])]

theorem constP_sound (ρ : Env) (dbl : Bool) (x : Rat) : rpolyV ρ dbl (constP x) = x := by
  unfold constP; split
  · rename_i h; simp [rpolyV, h]
  · simp only [rpolyV, rmonoV, prodL, List.foldr_cons, List.foldr_nil]; grind

/-- An operation on the operands' polynomials. -/
def combR : FOp → List RMono → List RMono → List RMono → List RMono
  | .mul, pa, pb, _ => rmul pa pb
  | .add, pa, pb, _ => addAll pa pb
  | .sub, pa, pb, _ => addAll pa (rneg pb)
  | .fma o1 o0, pa, pb, pc => addAll (rmul (rsgn (o1 != o0) pa) pb) (rsgn o1 pc)

theorem combR_sound (ρ : Env) (dbl : Bool) (op : FOp) (pa pb pc : List RMono) :
    rpolyV ρ dbl (combR op pa pb pc) = exOp op (rpolyV ρ dbl pa) (rpolyV ρ dbl pb) (rpolyV ρ dbl pc) := by
  cases op with
  | mul => exact rmul_sound ρ dbl pb pa
  | add => exact addAll_sound ρ dbl pb pa
  | sub => simp only [combR, exOp]; rw [addAll_sound, rneg_sound]; grind
  | fma o1 o0 =>
    simp only [combR, exOp]; rw [addAll_sound, rmul_sound, rsgn_sound, rsgn_sound]

/-- The most monomials an exact value may have (past it, the polynomial check gives up). -/
def polyCap : Nat := 4096

/-- The exact value (`exK`) as a normalized polynomial, if it has at most `polyCap` monomials at
    each step. -/
def monosKD (D dbl : Bool) (K : List Tm) : Tm → Option (List RMono)
  | .uf k a b c =>
    match opOf k with
    | some (d, op) =>
      if d = dbl then
        if K.contains (.uf k a b c) then (if dbl = D then some [(1, [.uf k a b c])] else none)
        else
          match monosKD D dbl K a, monosKD D dbl K b,
              (match op with | .fma _ _ => monosKD D dbl K c | _ => some []) with
          | some pa, some pb, some pc =>
            let r := combR op pa pb pc
            if r.length ≤ polyCap then some r else none
          | _, _, _ => none
      else if dbl = D then some [(1, [.uf k a b c])] else none
    | none =>
      if negOf dbl k then (monosKD D dbl K a).map rneg
      else if cvtOf dbl k then monosKD D (!dbl) K a
      else if dbl = D then some [(1, [.uf k a b c])] else none
  | .lit w => some (constP ((valW dbl w).getD 0))
  | t => if dbl = D then some [(1, [t])] else none

/-- The polynomial at the declared precision (leaves valued there; FCVT transparent). -/
def monosK (dbl : Bool) (K : List Tm) (t : Tm) : Option (List RMono) := monosKD dbl dbl K t

theorem rpolyV_leaf (ρ : Env) (dbl : Bool) (t : Tm) : rpolyV ρ dbl [(1, [t])] = leafV ρ dbl t := by
  simp only [rpolyV, rmonoV, prodL, List.foldr_cons, List.foldr_nil]; grind

theorem monosKD_sound (ρ : Env) (D : Bool) (K : List Tm) :
    ∀ (t : Tm) {dbl : Bool} {p : List RMono}, monosKD D dbl K t = some p →
      rpolyV ρ D p = exK ρ dbl K t := by
  intro t
  induction t
  case uf k a b c iha ihb ihc =>
    intro dbl p h
    unfold monosKD at h
    split at h
    · rename_i d op hop
      split at h
      · subst d
        split at h
        · rename_i hK
          split at h
          · rename_i hD; subst hD
            cases h; rw [rpolyV_leaf, exK_opaque hop hK]
          · cases h
        · rename_i hK
          split at h
          · rename_i pa pb pc hA hB hC
            simp only at h
            split at h
            · cases h
              rw [combR_sound, iha hA, ihb hB]
              rw [exK_op hop (by simpa using hK)]
              cases op with
              | fma o1 o0 => rw [ihc hC]
              | _ => rfl
            · cases h
          · cases h
      · split at h
        · rename_i hD; subst hD
          cases h; rw [rpolyV_leaf]; simp [exK, hop, *]
        · cases h
    · rename_i hop
      split at h
      · rename_i hn
        cases hA : monosKD D dbl K a with
        | none => rw [hA] at h; cases h
        | some pa =>
          rw [hA] at h; cases h
          rw [rneg_sound, iha hA]; simp [exK, hop, hn]
      · rename_i hn
        split at h
        · rename_i hc
          rw [iha h]; simp [exK, hop, hn, hc]
        · rename_i hc
          split at h
          · rename_i hD; subst hD
            cases h; rw [rpolyV_leaf]; simp [exK, hop, hn, hc]
          · cases h
  case lit w =>
    intro dbl p h
    simp only [monosKD, Option.some.injEq] at h
    subst h
    rw [constP_sound]; rfl
  all_goals
    intro dbl p h
    simp only [monosKD] at h
    split at h
    · rename_i hD; subst hD
      simp only [Option.some.injEq] at h
      subst h
      rw [rpolyV_leaf]; simp [exK]
    · cases h

theorem monosK_sound (ρ : Env) (dbl : Bool) (K : List Tm) :
    ∀ (t : Tm) {p : List RMono}, monosK dbl K t = some p → rpolyV ρ dbl p = exK ρ dbl K t :=
  fun t _ h => monosKD_sound ρ dbl K t h

/-! ## A nonzero difference of the exact values -/

/-- A leaf of the polynomials (`monosK`): its exact value is its computed one. -/
def isLeafK (dbl : Bool) (K : List Tm) : Tm → Bool
  | .uf k a b c =>
    match opOf k with
    | some (d, _) => d != dbl || K.contains (.uf k a b c)
    | none => !negOf dbl k && !cvtOf dbl k
  | _ => true

theorem isLeafK_ex {ρ : Env} {dbl : Bool} {K : List Tm} (t : Tm)
    (h : isLeafK dbl K t = true) : exK ρ dbl K t = leafV ρ dbl t := by
  cases t
  case uf k a b c =>
    cases hop : opOf k with
    | none =>
      simp only [isLeafK, hop, Bool.and_eq_true, Bool.not_eq_true'] at h
      simp [exK, hop, h.1, h.2]
    | some p =>
      obtain ⟨d, op⟩ := p
      simp only [isLeafK, hop] at h
      by_cases hd : d = dbl
      · subst hd
        have hK : K.contains (.uf k a b c) = true := by simpa using h
        exact exK_opaque hop hK
      · simp [exK, hop, hd]
  all_goals rfl

/-- A leaf's range (its computed value's). -/
def leafRng (rng : List (Tm × Range)) (dbl : Bool) (K : List Tm) (t : Tm) : Option Range :=
  if isLeafK dbl K t then (inferK rng dbl K t).map (·.1) else none

theorem leafRng_sound {ρ : Env} {dbl : Bool} {K : List Tm} {rng : List (Tm × Range)}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) {t : Tm} {R : Range}
    (h : leafRng rng dbl K t = some R) : R.Mem (leafV ρ dbl t) := by
  unfold leafRng at h
  split at h
  · rename_i hl
    cases hi : inferK rng dbl K t with
    | none => rw [hi] at h; cases h
    | some b =>
      rw [hi] at h; cases h
      obtain ⟨v, -, hm, -, -⟩ := inferK_sound hr hu hu1 t hi
      rw [isLeafK_ex t hl] at hm; exact hm
  · cases h

/-- The range of a product of leaves. -/
def prodRng (rng : List (Tm × Range)) (dbl : Bool) (K : List Tm) : List Tm → Option Range
  | [] => some (.pt 1)
  | t :: l =>
    match leafRng rng dbl K t, prodRng rng dbl K l with
    | some a, some b => some (a.mul b)
    | _, _ => none

theorem prodRng_sound {ρ : Env} {dbl : Bool} {K : List Tm} {rng : List (Tm × Range)}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) :
    ∀ (l : List Tm) {R : Range}, prodRng rng dbl K l = some R → R.Mem (prodL ρ dbl l)
  | [], R, h => by cases h; exact Range.pt_mem 1
  | t :: l, R, h => by
    unfold prodRng at h
    split at h
    · rename_i a b ha hb
      cases h
      exact Range.mul_mem (leafRng_sound hr hu hu1 ha) (prodRng_sound hr hu hu1 l hb)
    · cases h

/-- The range of a polynomial's value. -/
def polyRng (rng : List (Tm × Range)) (dbl : Bool) (K : List Tm) : List RMono → Option Range
  | [] => some (.pt 0)
  | m :: p =>
    match prodRng rng dbl K m.2, polyRng rng dbl K p with
    | some a, some b => some (((Range.pt m.1).mul a).add b)
    | _, _ => none

theorem polyRng_sound {ρ : Env} {dbl : Bool} {K : List Tm} {rng : List (Tm × Range)}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) :
    ∀ (p : List RMono) {R : Range}, polyRng rng dbl K p = some R → R.Mem (rpolyV ρ dbl p)
  | [], R, h => by cases h; exact Range.pt_mem 0
  | m :: p, R, h => by
    unfold polyRng at h
    split at h
    · rename_i a b ha hb
      cases h
      exact Range.add_mem (Range.mul_mem (Range.pt_mem m.1) (prodRng_sound hr hu hu1 m.2 ha))
        (polyRng_sound hr hu hu1 p hb)
    · cases h

/-- A bound on the difference of the exact values (with the opaque subterms `K`): their
    polynomials' difference, its range over the leaves' ranges (0 when it cancels). -/
def algDiff (rng : List (Tm × Range)) (dbl : Bool) (K : List Tm) (a b : Tm) : Option Rat :=
  match monosK dbl K a, monosK dbl K b with
  | some pa, some pb => (polyRng rng dbl K (addAll pa (rneg pb))).map (·.mag)
  | _, _ => none

theorem algDiff_sound {ρ : Env} {dbl : Bool} {K : List Tm} {rng : List (Tm × Range)}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) {a b : Tm} {g : Rat}
    (h : algDiff rng dbl K a b = some g) : (exK ρ dbl K a - exK ρ dbl K b).abs ≤ g := by
  unfold algDiff at h
  split at h
  · rename_i pa pb hA hB
    cases hR : polyRng rng dbl K (addAll pa (rneg pb)) with
    | none => rw [hR] at h; cases h
    | some R =>
      rw [hR] at h; cases h
      have hm := Range.abs_le_mag (polyRng_sound hr hu hu1 _ hR)
      rw [addAll_sound, rneg_sound, monosK_sound ρ dbl K a hA, monosK_sound ρ dbl K b hB] at hm
      rw [Rat.sub_eq_add_neg]; exact hm
  · cases h

/-! ## The difference -/

/-- A bound on the difference of two terms with the opaque subterms `K`:
    `|v_a − v_b| ≤ E_a + |x_a − x_b| + E_b` (the errors relative to the exact values and the
    exact values' difference, 0 when the polynomials cancel). -/
def diffK (rng : List (Tm × Range)) (dbl : Bool) (K : List Tm) (a b : Tm) : Option Rat :=
  match algDiff rng dbl K a b, inferK rng dbl K a, inferK rng dbl K b with
  | some g, some A, some B => some (A.2 + g + B.2)
  | _, _, _ => none

theorem diffK_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {K : List Tm} {a b : Tm}
    {d : Rat} (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (h : diffK rng dbl K a b = some d) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ (va - vb).abs ≤ d := by
  unfold diffK at h
  split at h
  · rename_i g A B hg hA hB
    cases h
    obtain ⟨va, hva, -, hea, -⟩ := inferK_sound hr hu hu1 a hA
    obtain ⟨vb, hvb, -, heb, -⟩ := inferK_sound hr hu hu1 b hB
    have hx := algDiff_sound hr hu hu1 hg
    refine ⟨va, vb, hva, hvb, ?_⟩
    have t1 := abs_sub_tri va (exK ρ dbl K a) vb
    have t2 := abs_sub_tri (exK ρ dbl K a) (exK ρ dbl K b) vb
    have e : (exK ρ dbl K b - vb).abs = (vb - exK ρ dbl K b).abs := by
      rw [show exK ρ dbl K b - vb = -(vb - exK ρ dbl K b) by grind, abs_neg']
    grind
  · cases h

/-- The covered operations of the precision among a term's subterms. -/
def opsOf (dbl : Bool) : Tm → List Tm
  | .uf k a b c =>
    match opOf k with
    | some (d, _) =>
      if d = dbl then .uf k a b c :: (opsOf dbl a ++ opsOf dbl b ++ opsOf dbl c) else []
    | none => if negOf dbl k || absOf dbl k then opsOf dbl a else []
  | _ => []

/-- The operations both terms compute: their roundings are the same on both sides. -/
def common (dbl : Bool) (a b : Tm) : List Tm :=
  let ob := opsOf dbl b
  (opsOf dbl a).filter ob.contains

/-- The smaller of two optional bounds. -/
def minO : Option Rat → Option Rat → Option Rat
  | some a, some b => some (minR a b)
  | some a, none => some a
  | none, b => b

theorem minO_cases {x y : Option Rat} {d : Rat} (h : minO x y = some d) : x = some d ∨ y = some d := by
  unfold minO at h
  split at h
  · rename_i a b; cases h; unfold minR; split <;> simp
  · left; exact h
  · right; exact h

/-- A bound on `|value of a − value of b|`, computed once: the shared operations opaque or not,
    the better of the two. -/
def diffBoth (rng : List (Tm × Range)) (dbl : Bool) (a b : Tm) : Option Rat :=
  let K := common dbl a b
  if K.isEmpty then diffK rng dbl [] a b
  else minO (diffK rng dbl K a b) (diffK rng dbl [] a b)

theorem diffBoth_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {a b : Tm} {d : Rat}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (h : diffBoth rng dbl a b = some d) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ (va - vb).abs ≤ d := by
  unfold diffBoth at h
  simp only at h
  split at h
  · exact diffK_sound hr hu hu1 h
  · rcases minO_cases h with h | h <;> exact diffK_sound hr hu hu1 h

theorem abs_abs_sub (x y : Rat) : (x.abs - y.abs).abs ≤ (x - y).abs := by
  have h1 := abs_sub_tri x y 0
  have h2 := abs_sub_tri y x 0
  rw [show x - 0 = x by grind, show y - 0 = y by grind] at h1 h2
  have e : (y - x).abs = (x - y).abs := by
    rw [show y - x = -(x - y) by grind, abs_neg']
  rw [abs_le_iff]; constructor <;> grind

/-- FABS on both sides: `||x| − |y|| ≤ |x − y|`, the operation exact. -/
def absArg (dbl : Bool) : Tm → Option Tm
  | .uf k a _ _ => if absOf dbl k then some a else none
  | _ => none

theorem absArg_val {ρ : Env} {dbl : Bool} (hu1 : UfOk1 ρ.u) {t a : Tm} (h : absArg dbl t = some a)
    {v : Rat} (hv : valW dbl (a.W ρ) = some v) : valW dbl (t.W ρ) = some v.abs := by
  cases t <;> simp only [absArg, reduceCtorEq] at h
  split at h
  · rename_i hb; cases h; exact abs_val hu1 hb hv
  · cases h

/-- FNEG of a term. -/
def negT (dbl : Bool) (t : Tm) : Tm := .uf (3 + 16 * ((if dbl then 1 else 0) + 2 * 2)) t (.lit 0) (.lit 0)

theorem negT_val {ρ : Env} {dbl : Bool} (hu1 : UfOk1 ρ.u) {t : Tm} {w : Rat}
    (h : valW dbl ((negT dbl t).W ρ) = some w) : valW dbl (t.W ρ) = some (-w) := by
  have hn : negOf dbl (3 + 16 * ((if dbl then 1 else 0) + 2 * 2)) = true := by simp [negOf]
  have e : valW dbl ((negT dbl t).W ρ) = (valW dbl (t.W ρ)).map (fun v => -v) := by
    show fpVal _ (view dbl (ρ.u _ (t.W ρ) _ _)) = _
    rw [(hu1 dbl _ _ _).1 hn, fpVal_neg _ (fmtOf_ok dbl)]; rfl
  rw [e] at h
  cases hv : valW dbl (t.W ρ) with
  | none => rw [hv] at h; cases h
  | some v => rw [hv] at h; cases h; simp

/-- FDIV's operands. -/
def divArgs (dbl : Bool) : Tm → Option (Nat × Tm × Tm × Tm)
  | .uf k a b c => if divOf dbl k then some (k, a, b, c) else none
  | _ => none

theorem divArgs_eq {dbl : Bool} {t : Tm} {k : Nat} {a b c : Tm} (h : divArgs dbl t = some (k, a, b, c)) :
    t = .uf k a b c ∧ divOf dbl k = true := by
  cases t <;> simp only [divArgs, reduceCtorEq] at h
  split at h
  · rename_i hd; cases h; exact ⟨rfl, hd⟩
  · cases h

/-- FDIV on both sides by the same denominator `d`: `|n1/d − n2/d| ≤ |n1 − n2| / min |d|`, and
    the two roundings. -/
def divCongr (rng : List (Tm × Range)) (dbl : Bool) (a b : Tm) : Option Rat :=
  match divArgs dbl a, divArgs dbl b with
  | some (_, n1, d1, _), some (_, n2, d2, _) =>
    if d1 = d2 then
      match diffBoth rng dbl n1 n2, inferK rng dbl [] n1, inferK rng dbl [] n2, inferK rng dbl [] d1 with
      | some g, some N1, some N2, some D =>
        match divRange dbl N1 D, divRange dbl N2 D with
        | some I1, some I2 =>
          let m := (D.1.widen D.2).minAbs
          if 0 < m then
            some (g * m⁻¹ + uR (fmtOf dbl) * (I1.mag + I2.mag) + 2 * etaR (fmtOf dbl))
          else none
        | _, _ => none
      | _, _, _, _ => none
    else none
  | _, _ => none

theorem valW_uniq {dbl : Bool} {w : Word} {x y : Rat} (hx : valW dbl w = some x)
    (hy : valW dbl w = some y) : x = y := by rw [hx] at hy; cases hy; rfl

theorem divCongr_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {a b : Tm} {d : Rat}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (h : divCongr rng dbl a b = some d) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ (va - vb).abs ≤ d := by
  unfold divCongr at h
  split at h
  · rename_i k1 n1 d1 c1 k2 n2 d2 c2 ha hb
    obtain ⟨rfl, hd1⟩ := divArgs_eq ha
    obtain ⟨rfl, hd2⟩ := divArgs_eq hb
    split at h
    · rename_i hdd
      subst hdd
      split at h
      · rename_i g N1 N2 D hg hN1 hN2 hD
        split at h
        · rename_i I1 I2 hI1 hI2
          simp only at h
          split at h
          · rename_i hm
            cases h
            obtain ⟨w1, w2, hw1, hw2, hgl⟩ := diffBoth_sound hr hu hu1 hg
            obtain ⟨v1, hv1, hx1, he1, -⟩ := inferK_sound hr hu hu1 n1 hN1
            obtain ⟨v2, hv2, hx2, he2, -⟩ := inferK_sound hr hu hu1 n2 hN2
            obtain ⟨vd, hvd, hxd, hed, -⟩ := inferK_sound hr hu hu1 d1 hD
            rw [valW_uniq hw1 hv1] at hgl; rw [valW_uniq hw2 hv2] at hgl
            obtain ⟨hd0, hW, hq1, hm1⟩ := divRange_sound hx1 he1 hxd hed hI1
            obtain ⟨-, -, hq2, hm2⟩ := divRange_sound hx2 he2 hxd hed hI2
            have hq1m := Range.abs_le_mag hq1
            have hq2m := Range.abs_le_mag hq2
            obtain ⟨r1, hr1, hre1⟩ := div_val (c := c1) hu1 hd1 hv1 hvd hd0 (Rat.le_trans hq1m hm1)
            obtain ⟨r2, hr2, hre2⟩ := div_val (c := c2) hu1 hd2 hv2 hvd hd0 (Rat.le_trans hq2m hm2)
            refine ⟨r1, r2, hr1, hr2, ?_⟩
            -- `|v1/vd − v2/vd| = |v1 − v2| · |vd|⁻¹ ≤ g · m⁻¹`
            have hmin := Range.minAbs_le hW
            generalize (D.1.widen D.2).minAbs = m at hm hmin
            have hvdpos : 0 < vd.abs := by grind
            have hinv : vd.abs⁻¹ ≤ m⁻¹ := inv_anti hmin (Rat.mul_pos hm hvdpos)
            have habsinv : (vd⁻¹).abs = vd.abs⁻¹ := by
              have h1 : vd.abs * (vd⁻¹).abs = 1 := by
                rw [← abs_mul', Rat.mul_inv_cancel vd hd0]; decide
              have h2 : vd.abs * vd.abs⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
              have : vd.abs * ((vd⁻¹).abs - vd.abs⁻¹) = 0 := by
                rw [show vd.abs * ((vd⁻¹).abs - vd.abs⁻¹) = vd.abs * (vd⁻¹).abs - vd.abs * vd.abs⁻¹ by grind, h1, h2]; grind
              rcases Rat.mul_eq_zero.1 this with h | h
              · grind
              · grind
            have hdiff : (v1 / vd - v2 / vd).abs ≤ g * m⁻¹ := by
              rw [Rat.div_def, Rat.div_def, show v1 * vd⁻¹ - v2 * vd⁻¹ = (v1 - v2) * vd⁻¹ by grind, abs_mul', habsinv]
              exact mul_le_mul' hgl hinv (abs_nonneg' _) (Rat.le_of_lt (Rat.inv_pos.2 hvdpos))
            have hu0 : 0 ≤ uR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
            have t1 := mul_le_mul_l hq1m hu0
            have t2 := mul_le_mul_l hq2m hu0
            have tri1 := abs_sub_tri r1 (v1 / vd) r2
            have tri2 := abs_sub_tri (v1 / vd) (v2 / vd) r2
            have e : (v2 / vd - r2).abs = (r2 - v2 / vd).abs := by
              rw [show v2 / vd - r2 = -(r2 - v2 / vd) by grind, abs_neg']
            grind
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- `t` is the literal 1 in the precision (`fmov s2, #1.0`). -/
def isOne (dbl : Bool) : Tm → Bool
  | .lit w => valW dbl w == some 1
  | _ => false

theorem isOne_val {ρ : Env} {dbl : Bool} {t : Tm} (h : isOne dbl t = true) :
    valW dbl (t.W ρ) = some 1 := by
  cases t <;> simp only [isOne, reduceCtorEq] at h
  rename_i w
  show valW dbl w = some 1
  simpa using h

/-- FMUL's operands. -/
def mulArgs (dbl : Bool) : Tm → Option (Nat × Tm × Tm × Tm)
  | .uf k a b c => if opOf k = some (dbl, .mul) then some (k, a, b, c) else none
  | _ => none

theorem mulArgs_eq {dbl : Bool} {t : Tm} {k : Nat} {a b c : Tm}
    (h : mulArgs dbl t = some (k, a, b, c)) : t = .uf k a b c ∧ opOf k = some (dbl, .mul) := by
  cases t <;> simp only [mulArgs, reduceCtorEq] at h
  split at h
  · rename_i hd; cases h; exact ⟨rfl, hd⟩
  · cases h

theorem mul_val {ρ : Env} {dbl : Bool} (hu : UfOk ρ.u) {k : Nat} {a b c : Tm} {va vb : Rat}
    (hk : opOf k = some (dbl, .mul)) (ha : valW dbl (a.W ρ) = some va)
    (hb : valW dbl (b.W ρ) = some vb) (hm : (va * vb).abs ≤ maxFin (fmtOf dbl)) :
    ∃ r, valW dbl ((Tm.uf k a b c).W ρ) = some r ∧
      (r - va * vb).abs ≤ uR (fmtOf dbl) * (va * vb).abs + etaR (fmtOf dbl) := by
  show ∃ r, fpVal _ (view dbl (ρ.u k (a.W ρ) (b.W ρ) (c.W ρ))) = some r ∧ _
  rw [hu hk]
  exact opBits_near dbl .mul (z := 0) ha hb (fun _ _ h => by cases h) hm

/-- A division against a multiplication by the reciprocal (`n1 / d` against `n2 · (1 / d)`, the
    same `d`): `|n1/d − n2/d| ≤ |n1 − n2| / min |d|`, `|n2/d − n2 · fl(1/d)| ≤ |n2| · |1/d − fl(1/d)|`,
    and the three roundings. -/
def recipCongr (rng : List (Tm × Range)) (dbl : Bool) (a b : Tm) : Option Rat :=
  match divArgs dbl a, mulArgs dbl b with
  | some (_, n1, d1, _), some (_, n2, r, _) =>
    match divArgs dbl r with
    | some (_, o, d2, _) =>
      if isOne dbl o && d1 == d2 then
        match diffBoth rng dbl n1 n2, inferK rng dbl [] n1, inferK rng dbl [] n2,
            inferK rng dbl [] d1 with
        | some g, some N1, some N2, some D =>
          match divRange dbl N1 D, divRange dbl (⟨1, 1⟩, 0) D with
          | some I1, some J =>
            let m := (D.1.widen D.2).minAbs
            let u := uR (fmtOf dbl)
            let η := etaR (fmtOf dbl)
            let V2 := (N2.1.widen N2.2).mag
            let R' := J.mag + (u * J.mag + η)
            if 0 < m ∧ V2 * R' ≤ maxFin (fmtOf dbl) then
              some ((u * I1.mag + η) + g * m⁻¹ + V2 * (u * J.mag + η) + (u * (V2 * R') + η))
            else none
          | _, _ => none
        | _, _, _, _ => none
      else none
    | none => none
  | _, _ => none

theorem recipCongr_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {a b : Tm} {d : Rat}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u)
    (h : recipCongr rng dbl a b = some d) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ (va - vb).abs ≤ d := by
  unfold recipCongr at h
  split at h
  · rename_i k1 n1 d1 c1 km n2 r c2 ha hb
    obtain ⟨rfl, hd1⟩ := divArgs_eq ha
    obtain ⟨rfl, hkm⟩ := mulArgs_eq hb
    split at h
    · rename_i kr o d2 c3 hrr
      obtain ⟨rfl, hdr⟩ := divArgs_eq hrr
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨ho, rfl⟩ := hc
        split at h
        · rename_i g N1 N2 D hg hN1 hN2 hD
          split at h
          · rename_i I1 J hI1 hJ
            simp only at h
            split at h
            · rename_i hcond
              obtain ⟨hm, hfin⟩ := hcond
              cases h
              obtain ⟨w1, w2, hw1, hw2, hgl⟩ := diffBoth_sound hr hu hu1 hg
              obtain ⟨v1, hv1, hx1, he1, -⟩ := inferK_sound hr hu hu1 n1 hN1
              obtain ⟨v2, hv2, hx2, he2, -⟩ := inferK_sound hr hu hu1 n2 hN2
              obtain ⟨vd, hvd, hxd, hed, -⟩ := inferK_sound hr hu hu1 d1 hD
              rw [valW_uniq hw1 hv1] at hgl; rw [valW_uniq hw2 hv2] at hgl
              have hone := isOne_val (ρ := ρ) ho
              obtain ⟨hd0, hW, hq1, hm1⟩ := divRange_sound hx1 he1 hxd hed hI1
              have hJ1 : (⟨1, 1⟩ : Range).Mem 1 := ⟨Rat.le_refl, Rat.le_refl⟩
              have hJe : ((1 : Rat) - 1).abs ≤ 0 := by rw [Rat.sub_self]; exact zero_le_zero_abs
              obtain ⟨-, -, hqJ, hmJ⟩ := divRange_sound (A := (⟨1, 1⟩, 0)) hJ1 hJe hxd hed hJ
              have hq1m := Range.abs_le_mag hq1
              have hqJm := Range.abs_le_mag hqJ
              obtain ⟨r1, hr1, hre1⟩ := div_val (c := c1) hu1 hd1 hv1 hvd hd0 (Rat.le_trans hq1m hm1)
              obtain ⟨vr, hvr, hrer⟩ := div_val (c := c3) hu1 hdr hone hvd hd0 (Rat.le_trans hqJm hmJ)
              have hu0 : 0 ≤ uR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
              have hη0 : 0 ≤ etaR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
              have hJm0 := Range.mag_nonneg J
              -- `|fl(1/d) − 1/d| ≤ u · J.mag + η`, so `|fl(1/d)| ≤ R'`
              have hrerJ : (vr - 1 / vd).abs ≤ uR (fmtOf dbl) * J.mag + etaR (fmtOf dbl) :=
                Rat.le_trans hrer (by have := mul_le_mul_l hqJm hu0; grind)
              have hvrb : vr.abs ≤ J.mag + (uR (fmtOf dbl) * J.mag + etaR (fmtOf dbl)) := by
                have := abs_le_add hrerJ hqJm; grind
              have hv2b : v2.abs ≤ (N2.1.widen N2.2).mag := Range.abs_le_mag (Range.widen_mem hx2 he2)
              have hV0 : 0 ≤ (N2.1.widen N2.2).mag := Range.mag_nonneg _
              have hprod : (v2 * vr).abs ≤ (N2.1.widen N2.2).mag *
                  (J.mag + (uR (fmtOf dbl) * J.mag + etaR (fmtOf dbl))) := by
                rw [abs_mul']; exact mul_le_mul' hv2b hvrb (abs_nonneg' _) (abs_nonneg' _)
              obtain ⟨rb, hrb, hreb⟩ := mul_val (c := c2) hu hkm hv2 hvr (Rat.le_trans hprod hfin)
              refine ⟨r1, rb, hr1, hrb, ?_⟩
              -- `|v1/vd − v2/vd| ≤ g · m⁻¹` (as `divCongr`)
              have hmin := Range.minAbs_le hW
              generalize (D.1.widen D.2).minAbs = m at hm hmin
              have hvdpos : 0 < vd.abs := by grind
              have hinv : vd.abs⁻¹ ≤ m⁻¹ := inv_anti hmin (Rat.mul_pos hm hvdpos)
              have habsinv : (vd⁻¹).abs = vd.abs⁻¹ := by
                have h1 : vd.abs * (vd⁻¹).abs = 1 := by
                  rw [← abs_mul', Rat.mul_inv_cancel vd hd0]; decide
                have h2 : vd.abs * vd.abs⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
                have : vd.abs * ((vd⁻¹).abs - vd.abs⁻¹) = 0 := by
                  rw [show vd.abs * ((vd⁻¹).abs - vd.abs⁻¹) = vd.abs * (vd⁻¹).abs - vd.abs * vd.abs⁻¹ by grind, h1, h2]; grind
                rcases Rat.mul_eq_zero.1 this with h | h
                · grind
                · grind
              have hdiff : (v1 / vd - v2 / vd).abs ≤ g * m⁻¹ := by
                rw [Rat.div_def, Rat.div_def, show v1 * vd⁻¹ - v2 * vd⁻¹ = (v1 - v2) * vd⁻¹ by grind,
                  abs_mul', habsinv]
                exact mul_le_mul' hgl hinv (abs_nonneg' _) (Rat.le_of_lt (Rat.inv_pos.2 hvdpos))
              -- `|v2/vd − v2 · fl(1/d)| = |v2| · |1/vd − fl(1/d)|`
              have hrec : (v2 / vd - v2 * vr).abs ≤
                  (N2.1.widen N2.2).mag * (uR (fmtOf dbl) * J.mag + etaR (fmtOf dbl)) := by
                rw [show v2 / vd - v2 * vr = v2 * (1 / vd - vr) by rw [Rat.div_def, Rat.div_def]; grind,
                  abs_mul']
                have e : (1 / vd - vr).abs = (vr - 1 / vd).abs := by
                  rw [show 1 / vd - vr = -(vr - 1 / vd) by grind, abs_neg']
                rw [e]
                exact mul_le_mul' hv2b hrerJ (abs_nonneg' _) (abs_nonneg' _)
              have t1 := mul_le_mul_l hq1m hu0
              have t3 := mul_le_mul_l hprod hu0
              have hb3 : (rb - v2 * vr).abs ≤ uR (fmtOf dbl) * ((N2.1.widen N2.2).mag *
                  (J.mag + (uR (fmtOf dbl) * J.mag + etaR (fmtOf dbl)))) + etaR (fmtOf dbl) := by grind
              have tri1 := abs_sub_tri r1 (v1 / vd) rb
              have tri2 := abs_sub_tri (v1 / vd) (v2 / vd) rb
              have tri3 := abs_sub_tri (v2 / vd) (v2 * vr) rb
              have e3 : (v2 * vr - rb).abs = (rb - v2 * vr).abs := by
                rw [show v2 * vr - rb = -(rb - v2 * vr) by grind, abs_neg']
              grind
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- FSQRT's operands. -/
def sqrtArgs (dbl : Bool) : Tm → Option (Nat × Tm × Tm × Tm)
  | .uf k a b c => if sqrtOf dbl k then some (k, a, b, c) else none
  | _ => none

theorem sqrtArgs_eq {dbl : Bool} {t : Tm} {k : Nat} {a b c : Tm}
    (h : sqrtArgs dbl t = some (k, a, b, c)) : t = .uf k a b c ∧ sqrtOf dbl k = true := by
  cases t <;> simp only [sqrtArgs, reduceCtorEq] at h
  split at h
  · rename_i hd; cases h; exact ⟨rfl, hd⟩
  · cases h

/-- FSQRT on both sides: `|√x1 − √x2| ≤ |x1 − x2| / (2s)` for `x1, x2 ≥ s²`, with the
    roundings (`sq_gap`; in squares, no irrational value). -/
def sqrtCongr (rng : List (Tm × Range)) (dbl : Bool) (a b : Tm) : Option Rat :=
  match sqrtArgs dbl a, sqrtArgs dbl b with
  | some (_, n1, _, _), some (_, n2, _, _) =>
    match diffBoth rng dbl n1 n2, inferK rng dbl [] n1, inferK rng dbl [] n2 with
    | some g, some A1, some A2 =>
      let W1 := A1.1.widen A1.2
      let W2 := A2.1.widen A2.2
      let sv := minR (sqLo W1.lo) (sqLo W2.lo)
      let B1 := sqHi W1.hi
      let B2 := sqHi W2.hi
      if 0 ≤ W1.lo ∧ 0 ≤ W2.lo ∧ 0 < sv ∧ 2 * B1 ≤ maxFin (fmtOf dbl) ∧ 2 * B2 ≤ maxFin (fmtOf dbl) then
        some (g * (2 * sv)⁻¹ + 5 / 4 * uR (fmtOf dbl) * (B1 + B2) + 2 * etaR (fmtOf dbl))
      else none
    | _, _, _ => none
  | _, _ => none

theorem sqrtCongr_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {a b : Tm} {d : Rat}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (h : sqrtCongr rng dbl a b = some d) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ (va - vb).abs ≤ d := by
  unfold sqrtCongr at h
  split at h
  · rename_i k1 n1 d1 c1 k2 n2 d2 c2 ha hb
    obtain ⟨rfl, hs1⟩ := sqrtArgs_eq ha
    obtain ⟨rfl, hs2⟩ := sqrtArgs_eq hb
    split at h
    · rename_i g A1 A2 hg hA1 hA2
      simp only at h
      split at h
      · rename_i hc
        obtain ⟨hlo1, hlo2, hsv, hB1m, hB2m⟩ := hc
        cases h
        obtain ⟨w1, w2, hw1, hw2, hgl⟩ := diffBoth_sound hr hu hu1 hg
        obtain ⟨v1, hv1, hx1, he1, -⟩ := inferK_sound hr hu hu1 n1 hA1
        obtain ⟨v2, hv2, hx2, he2, -⟩ := inferK_sound hr hu hu1 n2 hA2
        rw [valW_uniq hw1 hv1, valW_uniq hw2 hv2] at hgl
        obtain ⟨hW1a, hW1b⟩ := Range.widen_mem hx1 he1
        obtain ⟨hW2a, hW2b⟩ := Range.widen_mem hx2 he2
        generalize A1.1.widen A1.2 = W1 at hW1a hW1b hlo1 hB1m hsv
        generalize A2.1.widen A2.2 = W2 at hW2a hW2b hlo2 hB2m hsv
        obtain ⟨hB10, hB1⟩ := sqHi_spec W1.hi
        obtain ⟨hB20, hB2⟩ := sqHi_spec W2.hi
        obtain ⟨hs10, hs1q⟩ := sqLo_spec hlo1
        obtain ⟨hs20, hs2q⟩ := sqLo_spec hlo2
        have hx1 : 0 ≤ v1 := Rat.le_trans hlo1 hW1a
        have hx2 : 0 ≤ v2 := Rat.le_trans hlo2 hW2a
        obtain ⟨r1, hr1, m1, e1, he10, he1', hl10, hl1, hh1, hre1⟩ :=
          sqrt_val (b := d1) (c := c1) hu1 hs1 hv1 hx1 hB10 (Rat.le_trans hW1b hB1) hB1m
        obtain ⟨r2, hr2, m2, e2, he20, he2', hl20, hl2, hh2, hre2⟩ :=
          sqrt_val (b := d2) (c := c2) hu1 hs2 hv2 hx2 hB20 (Rat.le_trans hW2b hB2) hB2m
        have hu0 : 0 ≤ uR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
        have hη0 : 0 ≤ etaR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
        obtain ⟨hm10, hm1B, -, -⟩ := sqrt_bounds hu0 (uR_le dbl) hη0 hs10 (Rat.le_trans hs1q hW1a)
          hB10 (Rat.le_trans hW1b hB1) he10 he1' hl10 hl1 hh1 hre1
        obtain ⟨hm20, hm2B, -, -⟩ := sqrt_bounds hu0 (uR_le dbl) hη0 hs20 (Rat.le_trans hs2q hW2a)
          hB20 (Rat.le_trans hW2b hB2) he20 he2' hl20 hl2 hh2 hre2
        generalize hsvd : minR (sqLo W1.lo) (sqLo W2.lo) = sv at hsv
        have hsv1 : sv ≤ sqLo W1.lo := hsvd ▸ minR_le_l _ _
        have hsv2 : sv ≤ sqLo W2.lo := hsvd ▸ minR_le_r _ _
        have hss1 : sv * sv ≤ v1 :=
          Rat.le_trans (mul_le_mul' hsv1 hsv1 (Rat.le_of_lt hsv) (Rat.le_of_lt hsv))
            (Rat.le_trans hs1q hW1a)
        have hss2 : sv * sv ≤ v2 :=
          Rat.le_trans (mul_le_mul' hsv2 hsv2 (Rat.le_of_lt hsv) (Rat.le_of_lt hsv))
            (Rat.le_trans hs2q hW2a)
        have hgl' : (v2 - v1).abs ≤ g := by
          rw [show v2 - v1 = -(v1 - v2) by grind, abs_neg']; exact hgl
        have g12 := sq_gap hsv hgl hl10 hl1 he20 hl20 hh2 hss2 he10
        have g21 := sq_gap hsv hgl' hl20 hl2 he10 hl10 hh1 hss1 he20
        refine ⟨r1, r2, hr1, hr2, ?_⟩
        generalize sqHi W1.hi = B1 at hB10 hB1 hm1B hB1m
        generalize sqHi W2.hi = B2 at hB20 hB2 hm2B hB2m
        have t1 := mul_le_mul_l hm1B hu0
        have t2 := mul_le_mul_l hm2B hu0
        have q1 := le_abs (r1 - m1)
        have q1' := neg_le_abs (r1 - m1)
        have q2 := le_abs (r2 - m2)
        have q2' := neg_le_abs (r2 - m2)
        have hab : (r1 - r2).abs ≤ (r1 - m1).abs + (m1 - m2).abs + (m2 - r2).abs := by
          have := abs_sub_tri r1 m1 r2
          have := abs_sub_tri m1 m2 r2
          grind
        have hmm : (m1 - m2).abs ≤ e1 + e2 + g * (2 * sv)⁻¹ := by
          unfold Rat.abs; split <;> grind
        have hm2r : (m2 - r2).abs = (r2 - m2).abs := by
          rw [show m2 - r2 = -(r2 - m2) by grind, abs_neg']
        grind
      · cases h
    · cases h
  · cases h

/-- FMAX/FMIN's operands: the same operation on both sides. -/
def mmArgs (dbl : Bool) : Tm → Option (Nat × Bool × Bool × Tm × Tm × Tm)
  | .uf k a b c => (mmOf dbl k).map fun p => (k, p.1, p.2, a, b, c)
  | _ => none

theorem mmArgs_spec {dbl : Bool} {t : Tm} {k : Nat} {m n : Bool} {a b c : Tm}
    (h : mmArgs dbl t = some (k, m, n, a, b, c)) : t = .uf k a b c ∧ mmOf dbl k = some (m, n) := by
  cases t <;> simp only [mmArgs, reduceCtorEq] at h
  rename_i k' a' b' c'
  cases hm : mmOf dbl k' with
  | none => rw [hm] at h; cases h
  | some p => rw [hm] at h; cases h; exact ⟨rfl, hm⟩

theorem max_sub_le (x y x' y' : Rat) :
    (max x y - max x' y').abs ≤ max (x - x').abs (y - y').abs := by
  have := le_abs (x - x'); have := neg_le_abs (x - x'); have := le_abs (y - y'); have := neg_le_abs (y - y')
  rw [abs_le_iff]; constructor <;> grind

theorem min_sub_le (x y x' y' : Rat) :
    (min x y - min x' y').abs ≤ max (x - x').abs (y - y').abs := by
  have := le_abs (x - x'); have := neg_le_abs (x - x'); have := le_abs (y - y'); have := neg_le_abs (y - y')
  rw [abs_le_iff]; constructor <;> grind

/-- FMAX (FMIN) on both sides: at most the larger of the operands' differences
    (`|max(x, y) − max(x', y')| ≤ max(|x − x'|, |y − y'|)`), exact otherwise. -/
def mmCongr (rng : List (Tm × Range)) (dbl : Bool) (a b : Tm) : Option Rat :=
  match mmArgs dbl a, mmArgs dbl b with
  | some (_, m1, n1, x1, y1, _), some (_, m2, n2, x2, y2, _) =>
    if m1 = m2 ∧ n1 = n2 then
      match diffBoth rng dbl x1 x2, diffBoth rng dbl y1 y2 with
      | some d1, some d2 => some (max d1 d2)
      | _, _ => none
    else none
  | _, _ => none

theorem mmCongr_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {a b : Tm} {d : Rat}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (h : mmCongr rng dbl a b = some d) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ (va - vb).abs ≤ d := by
  unfold mmCongr at h
  split at h
  · rename_i k1 m1 n1 x1 y1 c1 k2 m2 n2 x2 y2 c2 h1 h2
    obtain ⟨rfl, hm1⟩ := mmArgs_spec h1
    obtain ⟨rfl, hm2⟩ := mmArgs_spec h2
    split at h
    · rename_i hmn
      obtain ⟨rfl, rfl⟩ := hmn
      split at h
      · rename_i d1 d2 hd1 hd2
        cases h
        obtain ⟨vx1, vx2, hx1, hx2, ex⟩ := diffBoth_sound hr hu hu1 hd1
        obtain ⟨vy1, vy2, hy1, hy2, ey⟩ := diffBoth_sound hr hu hu1 hd2
        refine ⟨_, _, mm_val (c := c1) hu1 hm1 hx1 hy1, mm_val (c := c2) hu1 hm2 hx2 hy2, ?_⟩
        have hM : max (vx1 - vx2).abs (vy1 - vy2).abs ≤ max d1 d2 := by grind
        cases m1
        · exact Rat.le_trans (min_sub_le _ _ _ _) hM
        · exact Rat.le_trans (max_sub_le _ _ _ _) hM
      · cases h
    · cases h
  · cases h

/-- A bound on `|value of a − value of b|`, computed once (`diffBoth`), or, when both are FABS,
    from their operands' (`||x| − |y|| ≤ |x − y|` and `≤ |x + y|`); FDIV by the same denominator
    on both sides by `divCongr`, FSQRT on both sides by `sqrtCongr`. -/
def inferDiff (rng : List (Tm × Range)) (dbl : Bool) (a b : Tm) : Option Rat :=
  minO (match absArg dbl a, absArg dbl b with
    | some a', some b' =>
      minO (diffBoth rng dbl a b) (minO (diffBoth rng dbl a' b') (diffBoth rng dbl a' (negT dbl b')))
    | _, _ => diffBoth rng dbl a b)
    (minO (divCongr rng dbl a b) (minO (sqrtCongr rng dbl a b) (minO (mmCongr rng dbl a b)
      (minO (recipCongr rng dbl a b) (recipCongr rng dbl b a)))))

theorem inferDiff_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {a b : Tm} {d : Rat}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (h : inferDiff rng dbl a b = some d) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ (va - vb).abs ≤ d := by
  unfold inferDiff at h
  rcases minO_cases h with h | h
  case inr =>
    rcases minO_cases h with h | h
    · exact divCongr_sound hr hu hu1 h
    rcases minO_cases h with h | h
    · exact sqrtCongr_sound hr hu hu1 h
    rcases minO_cases h with h | h
    · exact mmCongr_sound hr hu hu1 h
    rcases minO_cases h with h | h
    · exact recipCongr_sound hr hu hu1 h
    · obtain ⟨vb, va, hvb, hva, hle⟩ := recipCongr_sound hr hu hu1 h
      refine ⟨va, vb, hva, hvb, ?_⟩
      rw [show va - vb = -(vb - va) by grind, abs_neg']; exact hle
  split at h
  · rename_i a' b' ha hb
    rcases minO_cases h with h | h
    · exact diffBoth_sound hr hu hu1 h
    rcases minO_cases h with h | h
    · obtain ⟨va, vb, hva, hvb, hle⟩ := diffBoth_sound hr hu hu1 h
      exact ⟨va.abs, vb.abs, absArg_val hu1 ha hva, absArg_val hu1 hb hvb,
        Rat.le_trans (abs_abs_sub va vb) hle⟩
    · obtain ⟨va, vw, hva, hvw, hle⟩ := diffBoth_sound hr hu hu1 h
      have hvb := negT_val hu1 hvw
      refine ⟨va.abs, (-vw).abs, absArg_val hu1 ha hva, absArg_val hu1 hb hvb, ?_⟩
      rw [abs_neg']; exact Rat.le_trans (abs_abs_sub va vw) hle
  · exact diffBoth_sound hr hu hu1 h

/-- `uf k` a binary32 operation whose result's binary32 value depends only on its operands'
    (`UfOk`, `UfOk1`; not a conversion, which reads binary64). -/
def sp32 (k : Nat) : Bool :=
  (match opOf k with | some (d, _) => !d | none => false) || negOf false k || absOf false k ||
    divOf false k || sqrtOf false k || (mmOf false k).isSome

/-- A binary32 term with its operands' low-32-bit masks dropped (`x & 0xffffffff`, a vector lane
    read as a scalar's register): the same binary32 value (`strip32_view`). -/
def strip32 : Tm → Tm
  | .rop .and x (.lit m) => if m = 0xffffffff#64 then strip32 x else .rop .and x (.lit m)
  | .rop .and (.lit m) x => if m = 0xffffffff#64 then strip32 x else .rop .and (.lit m) x
  -- a word of two equal lanes (`dup v1.2s, v0.s[0]`): its low lane
  | .rop .or a (.rop .mul (.lit m) b) => if m = 0x100000000#64 then strip32 a
      else .rop .or a (.rop .mul (.lit m) b)
  -- the same with the lanes in the other order (a `.2s` operation's result, `fmul v1.2s`, read
  -- as a scalar operand)
  | .rop .or (.rop .mul (.lit m) b) a => if m = 0x100000000#64 then strip32 a
      else .rop .or (.rop .mul (.lit m) b) a
  | .uf k a b c => if sp32 k then .uf k (strip32 a) (strip32 b) (strip32 c) else .uf k a b c
  | t => t

theorem view32_and (x : Word) : view false (x &&& 0xffffffff#64) = view false x := by
  show (x &&& 0xffffffff#64).truncate 32 = x.truncate 32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [show (0xffffffff#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide)]

theorem view32_or_hi (a b : Word) : view false (a ||| 0x100000000#64 * b) = view false a := by
  show (a ||| 0x100000000#64 * b).truncate 32 = a.truncate 32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, hi,
    decide_true, Bool.true_and]
  have : (0x100000000#64 * b) = b <<< 32 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]; rfl
  rw [this, BitVec.getLsbD_shiftLeft]
  simp [show i < 32 from hi]

theorem strip32_view {ρ : Env} (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (t : Tm) :
    view false ((strip32 t).W ρ) = view false (t.W ρ) := by
  fun_induction strip32 t with
  | case1 x ih =>
    rw [ih]
    exact (view32_and _).symm
  | case2 x m hm => rfl
  | case3 x hx ih =>
    rw [ih]
    show _ = view false (0xffffffff#64 &&& x.W ρ)
    rw [BitVec.and_comm]
    exact (view32_and _).symm
  | case4 m x hm => rfl
  | case5 a b ih =>
    rw [ih]
    show _ = view false (a.W ρ ||| 0x100000000#64 * b.W ρ)
    exact (view32_or_hi _ _).symm
  | case6 a m b hm => rfl
  | case7 b a hne ih =>
    rw [ih]
    show _ = view false (0x100000000#64 * b.W ρ ||| a.W ρ)
    rw [BitVec.or_comm]
    exact (view32_or_hi _ _).symm
  | case8 m b a hne hm => rfl
  | case9 k a b c hk ea eb ec =>
    show view false (ρ.u k ((strip32 a).W ρ) ((strip32 b).W ρ) ((strip32 c).W ρ)) =
      view false (ρ.u k (a.W ρ) (b.W ρ) (c.W ρ))
    simp only [sp32, Bool.or_eq_true] at hk
    rcases hk with ((((hop | hn) | ha) | hd) | hs) | hm
    · split at hop
      · rename_i d op hk'
        have hd : d = false := by simpa using hop
        subst hd
        rw [hu hk', hu hk', ea, eb, ec]
      · cases hop
    · rw [(hu1 false _ _ _).1 hn, (hu1 false _ _ _).1 hn, ea]
    · rw [(hu1 false _ _ _).2.1 ha, (hu1 false _ _ _).2.1 ha, ea]
    · rw [(hu1 false _ _ _).2.2.1 hd, (hu1 false _ _ _).2.2.1 hd, ea, eb]
    · rw [(hu1 false _ _ _).2.2.2.1 hs, (hu1 false _ _ _).2.2.2.1 hs, ea]
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hm
      rw [(hu1 false _ _ _).2.2.2.2.2 p hp, (hu1 false _ _ _).2.2.2.2.2 p hp, ea, eb]
  | case10 k a b c hk => rfl
  | case11 t h1 h2 h3 h4 h5 => rfl

/-- The low lane of a word of two lanes: `a` when the word normalizes to `a | 2^32·b` (a lane
    broadcast by `dup`, as the executor joins it), under a low-32-bit mask (`loLane_and`). -/
def loLane (x : Tm) : Tm :=
  match norm x with
  | .rop .or a (.rop .mul (.lit m) _) => if m = 0x100000000#64 then a else x
  -- its high lane: `(a & 0xffffffff | 2^32·b) >> 32`
  | .sh .srli (.rop .or (.rop .and _ (.lit m1)) (.rop .mul (.lit m) b)) 32 =>
    if m1 = 0xffffffff#64 ∧ m = 0x100000000#64 then b else x
  | _ => x

theorem and_or_hi (a b : Word) :
    (a ||| 0x100000000#64 * b) &&& 0xffffffff#64 = a &&& 0xffffffff#64 := by
  have : (0x100000000#64 * b) = b <<< 32 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]; rfl
  rw [this]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 32
  · simp [h]
  · have : (0xffffffff#64).getLsbD i = false := by
      rw [show (0xffffffff#64) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one]
      simp [h]
    simp [this]

theorem and_or_hi_shr (a b : Word) :
    ((a &&& 0xffffffff#64 ||| 0x100000000#64 * b) >>> 32) &&& 0xffffffff#64 = b &&& 0xffffffff#64 := by
  have : (0x100000000#64 * b) = b <<< 32 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]; rfl
  rw [this]
  have hm : ∀ i, (0xffffffff#64).getLsbD i = decide (i < 32) := by
    intro i
    rw [show (0xffffffff#64) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one]
    by_cases h : i < 32
    · simp [h]; omega
    · simp [h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, hm]
  by_cases h : i < 32
  · have h1 : ¬ (32 + i < 32) := by omega
    have h2 : 32 + i < 64 := by omega
    simp [h, h1, h2]
  · simp [h]

theorem loLane_and (ρ : Env) (x : Tm) :
    (loLane x).W ρ &&& 0xffffffff#64 = x.W ρ &&& 0xffffffff#64 := by
  unfold loLane
  split
  · rename_i a m b h
    split
    · rename_i hm
      subst hm
      have e := norm_W ρ x
      rw [h] at e
      rw [← e]
      exact (and_or_hi _ _).symm
    · rfl
  · rename_i a m1 m b h
    split
    · rename_i hm
      obtain ⟨h1, h2⟩ := hm
      subst h1 h2
      have e := norm_W ρ x
      rw [h] at e
      rw [← e]
      exact (and_or_hi_shr _ _).symm
    · rfl
  · rfl

/-- Each low-32-bit mask of a binary32 operand applied to its word's low lane (`loLane`): the
    same word. -/
def lanes32 : Tm → Tm
  | .rop .and x (.lit m) => if m = 0xffffffff#64 then .rop .and (loLane x) (.lit m) else .rop .and x (.lit m)
  | .rop .and (.lit m) x => if m = 0xffffffff#64 then .rop .and (loLane x) (.lit m) else .rop .and (.lit m) x
  | .uf k a b c => if sp32 k then .uf k (lanes32 a) (lanes32 b) (lanes32 c) else .uf k a b c
  | t => t

theorem lanes32_W (ρ : Env) (t : Tm) : (lanes32 t).W ρ = t.W ρ := by
  fun_induction lanes32 t with
  | case1 x => exact loLane_and ρ x
  | case2 x m hm => rfl
  | case3 x hx =>
    show (loLane x).W ρ &&& 0xffffffff#64 = 0xffffffff#64 &&& x.W ρ
    rw [loLane_and, BitVec.and_comm]
  | case4 m x hm => rfl
  | case5 k a b c hk ea eb ec =>
    show ρ.u k ((lanes32 a).W ρ) ((lanes32 b).W ρ) ((lanes32 c).W ρ) = ρ.u k (a.W ρ) (b.W ρ) (c.W ρ)
    rw [ea, eb, ec]
  | case6 k a b c hk => rfl
  | case7 t h1 h2 h3 => rfl

/-- Both sides finite and within `ε` (binary32 terms compared with their operands' low-32-bit
    masks dropped, `strip32`, a broadcast word read as its low lane, `lanes32`). -/
def prep32 (dbl : Bool) (t : Tm) : Tm := if dbl then t else strip32 (lanes32 t)

def approxOk (rng : List (Tm × Range)) (dbl : Bool) (ε : Rat) (a b : Tm) : Bool :=
  match inferDiff rng dbl (prep32 dbl a) (prep32 dbl b) with
  | some d => decide (d ≤ ε)
  | none => false

theorem approxOk_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {ε : Rat} {a b : Tm}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (h : approxOk rng dbl ε a b = true) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ (va - vb).abs ≤ ε := by
  unfold approxOk at h
  have hs : ∀ t, valW dbl ((prep32 dbl t).W ρ) = valW dbl (t.W ρ) := fun t => by
    cases dbl
    · show fpVal _ (view false ((strip32 (lanes32 t)).W ρ)) = fpVal _ (view false _)
      rw [strip32_view hu hu1, lanes32_W]
    · rfl
  split at h
  · rename_i d hd
    obtain ⟨va, vb, hva, hvb, hle⟩ := inferDiff_sound hr hu hu1 hd
    rw [hs] at hva hvb
    exact ⟨va, vb, hva, hvb, Rat.le_trans hle (of_decide_eq_true h)⟩
  · cases h

/-! ## Relative and mixed tolerances -/

/-- A tolerance: the outputs may differ by `abs + rel · |left|` (absolute: `rel = 0`). -/
structure Tol where
  abs : Rat
  rel : Rat := 0
  deriving Repr

/-- Two values within a tolerance. -/
def Tol.Ok (t : Tol) (vL vR : Rat) : Prop := (vL - vR).abs ≤ t.abs + t.rel * vL.abs

theorem Tol.ok_of_abs {t : Tol} {vL vR : Rat} (hr : 0 ≤ t.rel) (h : (vL - vR).abs ≤ t.abs) :
    t.Ok vL vR := by
  have : 0 ≤ t.rel * vL.abs := Rat.mul_nonneg hr (abs_nonneg' _)
  unfold Tol.Ok; grind

/-- A lower bound of a computed value's magnitude: its exact value's least magnitude over its
    range, less the rounding error (`inferK`). -/
def magLo (rng : List (Tm × Range)) (dbl : Bool) (t : Tm) : Rat :=
  match inferK rng dbl [] t with
  | some (I, e) => max 0 (I.minAbs - e)
  | none => 0

theorem magLo_le {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {t : Tm} {v : Rat}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (hv : valW dbl (t.W ρ) = some v) :
    magLo rng dbl t ≤ v.abs := by
  unfold magLo
  split
  · rename_i I e h
    obtain ⟨v', hv', hI, he, -⟩ := inferK_sound hr hu hu1 t h
    rw [hv] at hv'; cases hv'
    have m := Range.minAbs_le hI
    have t1 := abs_sub_tri (exK ρ dbl [] t) v 0
    have t2 : (exK ρ dbl [] t - v).abs = (v - exK ρ dbl [] t).abs := by
      rw [← abs_neg', show -(exK ρ dbl [] t - v) = v - exK ρ dbl [] t by grind]
    rw [show exK ρ dbl [] t - 0 = exK ρ dbl [] t by grind, show v - 0 = v by grind] at t1
    have := abs_nonneg' v
    grind
  · exact abs_nonneg' v

/-- Two outputs within a tolerance: the difference's bound (`inferDiff`) at most
    `abs + rel · magLo`. -/
def tolOk (rng : List (Tm × Range)) (dbl : Bool) (t : Tol) (a b : Tm) : Bool :=
  match inferDiff rng dbl a b with
  | some d => decide (0 ≤ t.rel) && decide (d ≤ t.abs + t.rel * magLo rng dbl a)
  | none => false

theorem tolOk_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {t : Tol} {a b : Tm}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (h : tolOk rng dbl t a b = true) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ t.Ok va vb := by
  unfold tolOk at h
  split at h
  · rename_i d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨va, vb, hva, hvb, hle⟩ := inferDiff_sound hr hu hu1 hd
    have m := magLo_le hr hu hu1 hva
    have := Rat.mul_le_mul_of_nonneg_left m h.1
    exact ⟨va, vb, hva, hvb, by unfold Tol.Ok; grind⟩
  · cases h

end NoCompiler.Rel.Approx
