import NoCompiler.Rel.Approx.Infer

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

/-- What the analysis needs of the unary operations: FNEG and FABS on the operand's bits. -/
def UfOk1 (u : Nat → Word → Word → Word → Word) : Prop :=
  ∀ (dbl : Bool) {k : Nat} (a b c : Word),
    (negOf dbl k = true → view dbl (u k a b c) = fpNeg (fmtOf dbl) (view dbl a)) ∧
    (absOf dbl k = true → view dbl (u k a b c) = fpAbs (fmtOf dbl) (view dbl a))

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
  rw [(hu1 dbl _ _ _).2 hn, fpVal_abs]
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

/-- The exact value, the subterms `K` opaque: their computed values are leaves. -/
def exK (ρ : Env) (dbl : Bool) (K : List Tm) : Tm → Rat
  | .uf k a b c =>
    match opOf k with
    | some (d, op) =>
      if d = dbl then
        if K.contains (.uf k a b c) then leafV ρ dbl (.uf k a b c)
        else exOp op (exK ρ dbl K a) (exK ρ dbl K b) (exK ρ dbl K c)
      else leafV ρ dbl (.uf k a b c)
    | none => if negOf dbl k then -exK ρ dbl K a else leafV ρ dbl (.uf k a b c)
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

/-- Forward error analysis over ranges: for a term, the range of its exact value (`exK`) and a
    bound on its computed value's distance from it. An opaque subterm (in `K`) is a leaf: its
    range is its computed value's (the exact range widened by the error), its error 0. -/
def inferK (rng : List (Tm × Range)) (dbl : Bool) (K : List Tm) : Tm → Option (Range × Rat)
  | .uf k a b c =>
    match opOf k with
    | some (d, op) =>
      if d = dbl then
        match inferK rng dbl K a, inferK rng dbl K b,
            (match op with | .fma _ _ => inferK rng dbl K c | _ => some (Range.pt 0, 0)) with
        | some A, some B, some C =>
          match stepR dbl op A B C with
          | some R => if K.contains (.uf k a b c) then some (R.1.widen R.2, 0) else some R
          | none => none
        | _, _, _ => none
      else leafR rng (.uf k a b c)
    | none =>
      if negOf dbl k then (inferK rng dbl K a).map fun A => (A.1.neg, A.2)
      else if absOf dbl k then (inferK rng dbl K a).map fun A => ((A.1.widen A.2).absR, 0)
      else leafR rng (.uf k a b c)
  | .lit w => match valW dbl w with | some v => some (.pt v, 0) | none => none
  | t => leafR rng t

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

theorem inferK_sound {ρ : Env} {dbl : Bool} {K : List Tm} {rng : List (Tm × Range)}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) :
    ∀ (t : Tm) {b : Range × Rat}, inferK rng dbl K t = some b → GoodK ρ dbl K t b := by
  intro t
  induction t
  case uf k a b c iha ihb ihc =>
    intro bnd h
    unfold inferK at h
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
      · exact leafR_sound hr h (by simp [exK, hop, *])
    · rename_i hop
      split at h
      · rename_i hn
        cases hA : inferK rng dbl K a with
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
          cases hA : inferK rng dbl K a with
          | none => rw [hA] at h; cases h
          | some A =>
            rw [hA] at h; cases h
            obtain ⟨va, hva, hxa, hea, -⟩ := iha hA
            have hv := abs_val (b := b) (c := c) hu1 hb hva
            have hex : exK ρ dbl K (.uf k a b c) = va.abs := by
              simp only [exK, hop, hn, Bool.false_eq_true, ↓reduceIte, leafV, hv, Option.getD_some]
            refine ⟨va.abs, hv, ?_, ?_, Rat.le_refl⟩
            · rw [hex]; exact Range.absR_mem (Range.widen_mem hxa hea)
            · rw [hex, Rat.sub_self]; exact zero_le_zero_abs
        · exact leafR_sound hr h (by simp [exK, hop, hn])
  case lit w =>
    intro bnd h
    simp only [inferK] at h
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
    intro bnd h
    exact leafR_sound hr (by simpa [inferK] using h) (by simp [exK])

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
def monosK (dbl : Bool) (K : List Tm) : Tm → Option (List RMono)
  | .uf k a b c =>
    match opOf k with
    | some (d, op) =>
      if d = dbl then
        if K.contains (.uf k a b c) then some [(1, [.uf k a b c])]
        else
          match monosK dbl K a, monosK dbl K b,
              (match op with | .fma _ _ => monosK dbl K c | _ => some []) with
          | some pa, some pb, some pc =>
            let r := combR op pa pb pc
            if r.length ≤ polyCap then some r else none
          | _, _, _ => none
      else some [(1, [.uf k a b c])]
    | none => if negOf dbl k then (monosK dbl K a).map rneg else some [(1, [.uf k a b c])]
  | .lit w => some (constP ((valW dbl w).getD 0))
  | t => some [(1, [t])]

theorem rpolyV_leaf (ρ : Env) (dbl : Bool) (t : Tm) : rpolyV ρ dbl [(1, [t])] = leafV ρ dbl t := by
  simp only [rpolyV, rmonoV, prodL, List.foldr_cons, List.foldr_nil]; grind

theorem monosK_sound (ρ : Env) (dbl : Bool) (K : List Tm) :
    ∀ (t : Tm) {p : List RMono}, monosK dbl K t = some p → rpolyV ρ dbl p = exK ρ dbl K t := by
  intro t
  induction t
  case uf k a b c iha ihb ihc =>
    intro p h
    unfold monosK at h
    split at h
    · rename_i d op hop
      split at h
      · subst d
        split at h
        · rename_i hK
          cases h; rw [rpolyV_leaf, exK_opaque hop hK]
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
      · cases h; rw [rpolyV_leaf]; simp [exK, hop, *]
    · rename_i hop
      split at h
      · rename_i hn
        cases hA : monosK dbl K a with
        | none => rw [hA] at h; cases h
        | some pa =>
          rw [hA] at h; cases h
          rw [rneg_sound, iha hA]; simp [exK, hop, hn]
      · rename_i hn
        cases h; rw [rpolyV_leaf]; simp [exK, hop, hn]
  case lit w =>
    intro p h
    simp only [monosK, Option.some.injEq] at h
    subst h
    rw [constP_sound]; rfl
  all_goals
    intro p h
    simp only [monosK, Option.some.injEq] at h
    subst h
    rw [rpolyV_leaf]; simp [exK]

/-! ## A nonzero difference of the exact values -/

/-- A leaf of the polynomials (`monosK`): its exact value is its computed one. -/
def isLeafK (dbl : Bool) (K : List Tm) : Tm → Bool
  | .uf k a b c =>
    match opOf k with
    | some (d, _) => d != dbl || K.contains (.uf k a b c)
    | none => !negOf dbl k
  | _ => true

theorem isLeafK_ex {ρ : Env} {dbl : Bool} {K : List Tm} (t : Tm)
    (h : isLeafK dbl K t = true) : exK ρ dbl K t = leafV ρ dbl t := by
  cases t
  case uf k a b c =>
    cases hop : opOf k with
    | none =>
      simp only [isLeafK, hop, Bool.not_eq_true'] at h
      simp [exK, hop, h]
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

/-- A bound on `|value of a − value of b|`, computed once (`diffBoth`), or, when both are FABS,
    from their operands' (`||x| − |y|| ≤ |x − y|` and `≤ |x + y|`). -/
def inferDiff (rng : List (Tm × Range)) (dbl : Bool) (a b : Tm) : Option Rat :=
  match absArg dbl a, absArg dbl b with
  | some a', some b' =>
    minO (diffBoth rng dbl a b) (minO (diffBoth rng dbl a' b') (diffBoth rng dbl a' (negT dbl b')))
  | _, _ => diffBoth rng dbl a b

theorem inferDiff_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {a b : Tm} {d : Rat}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (h : inferDiff rng dbl a b = some d) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ (va - vb).abs ≤ d := by
  unfold inferDiff at h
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

/-- Both sides finite and within `ε`. -/
def approxOk (rng : List (Tm × Range)) (dbl : Bool) (ε : Rat) (a b : Tm) : Bool :=
  match inferDiff rng dbl a b with
  | some d => decide (d ≤ ε)
  | none => false

theorem approxOk_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {ε : Rat} {a b : Tm}
    (hr : RangesOk ρ dbl rng) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (h : approxOk rng dbl ε a b = true) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ (va - vb).abs ≤ ε := by
  unfold approxOk at h
  split at h
  · rename_i d hd
    obtain ⟨va, vb, hva, hvb, hle⟩ := inferDiff_sound hr hu hu1 hd
    exact ⟨va, vb, hva, hvb, Rat.le_trans hle (of_decide_eq_true h)⟩
  · cases h

end NoCompiler.Rel.Approx
