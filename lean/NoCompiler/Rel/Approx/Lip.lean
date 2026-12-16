import NoCompiler.Rel.Approx.Diff

/-!
# Two terms of the same shape compared operation by operation (`lipDiff`)

The inputs may differ between the two sides by a known amount (`prox`: the left reads `t`, the
right `t'`, `|t − t'| ≤ δ`, e.g. a function's argument and a perturbed one: a Lipschitz-style
contract `|g(x) − g(x')| ≤ K·δ + c`). `lip` walks the two terms in lockstep: equal subterms differ
by 0, a `prox` pair by its `δ`, the same IEEE operation on both sides by the difference of the
exact operations on the operands' values plus the two roundings
(`|x₁x₂ − y₁y₂| ≤ |x₁ − y₁|·|x₂| + |y₁|·|x₂ − y₂|`), anything else by `inferDiff`. All on the
values the two sides compute (no exact values), with magnitude bounds from `inferK`.
-/
namespace NoCompiler.Rel.Approx
open NoCompiler.FP

/-- The inputs' differences hold: each `(a, b, δ)` has finite values within `δ`. -/
def ProxOk (ρ : Env) (dbl : Bool) (prox : List (Tm × Tm × Rat)) : Prop :=
  ∀ p ∈ prox, ∃ v w, valW dbl (p.1.W ρ) = some v ∧ valW dbl (p.2.1.W ρ) = some w ∧
    (v - w).abs ≤ p.2.2

/-- A magnitude bound of a term's value. -/
def magK (rng : List (Tm × Range)) (dbl : Bool) (t : Tm) : Option Rat :=
  (inferK rng dbl [] t).map fun b => (b.1.widen b.2).mag

theorem magK_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} (hr : RangesOk ρ dbl rng)
    (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) {t : Tm} {M : Rat} (h : magK rng dbl t = some M) :
    ∃ v, valW dbl (t.W ρ) = some v ∧ v.abs ≤ M := by
  unfold magK at h
  cases hi : inferK rng dbl [] t with
  | none => rw [hi] at h; cases h
  | some b =>
    rw [hi] at h; cases h
    obtain ⟨v, hv, hx, he, -⟩ := inferK_sound hr hu hu1 t hi
    exact ⟨v, hv, Range.abs_le_mag (Range.widen_mem hx he)⟩

/-- The two sides of an operation: bounds of `|exOp x|`, `|exOp y|` and `|exOp x − exOp y|`
    from the operands' (`|xᵢ| ≤ Aᵢ`, `|yᵢ| ≤ Bᵢ`, `|xᵢ − yᵢ| ≤ Dᵢ`). -/
def opD : FOp → Rat × Rat × Rat → Rat × Rat × Rat → Rat × Rat × Rat → Rat × Rat × Rat
  | .mul, (A1, B1, D1), (A2, B2, D2), _ => (A1 * A2, B1 * B2, D1 * A2 + B1 * D2)
  | .add, (A1, B1, D1), (A2, B2, D2), _ => (A1 + A2, B1 + B2, D1 + D2)
  | .sub, (A1, B1, D1), (A2, B2, D2), _ => (A1 + A2, B1 + B2, D1 + D2)
  | .fma _ _, (A1, B1, D1), (A2, B2, D2), (A3, B3, D3) =>
    (A1 * A2 + A3, B1 * B2 + B3, D1 * A2 + B1 * D2 + D3)

theorem sgn_sub (s : Bool) (x y : Rat) :
    (if s then -x else x) - (if s then -y else y) = if s then -(x - y) else x - y := by
  cases s <;> simp <;> grind

theorem opD_sound (op : FOp) {x1 x2 x3 y1 y2 y3 : Rat} {q1 q2 q3 : Rat × Rat × Rat}
    (h1 : x1.abs ≤ q1.1 ∧ y1.abs ≤ q1.2.1 ∧ (x1 - y1).abs ≤ q1.2.2)
    (h2 : x2.abs ≤ q2.1 ∧ y2.abs ≤ q2.2.1 ∧ (x2 - y2).abs ≤ q2.2.2)
    (h3 : ∀ o1 o0, op = .fma o1 o0 → x3.abs ≤ q3.1 ∧ y3.abs ≤ q3.2.1 ∧ (x3 - y3).abs ≤ q3.2.2) :
    (exOp op x1 x2 x3).abs ≤ (opD op q1 q2 q3).1 ∧ (exOp op y1 y2 y3).abs ≤ (opD op q1 q2 q3).2.1 ∧
      (exOp op x1 x2 x3 - exOp op y1 y2 y3).abs ≤ (opD op q1 q2 q3).2.2 := by
  obtain ⟨A1, B1, D1⟩ := q1
  obtain ⟨A2, B2, D2⟩ := q2
  obtain ⟨A3, B3, D3⟩ := q3
  obtain ⟨a1, b1, d1⟩ := h1
  obtain ⟨a2, b2, d2⟩ := h2
  simp only at a1 b1 d1 a2 b2 d2
  have n1 := abs_nonneg' x1; have n2 := abs_nonneg' x2; have m1 := abs_nonneg' y1
  have m2 := abs_nonneg' y2
  -- `x₁x₂ − y₁y₂ = (x₁ − y₁)x₂ + y₁(x₂ − y₂)`
  have pm : (x1 * x2 - y1 * y2).abs ≤ D1 * A2 + B1 * D2 := by
    rw [show x1 * x2 - y1 * y2 = (x1 - y1) * x2 + y1 * (x2 - y2) by grind]
    have t := abs_add_le ((x1 - y1) * x2) (y1 * (x2 - y2))
    rw [abs_mul', abs_mul'] at t
    have t1 := mul_le_mul' d1 a2 (abs_nonneg' _) n2
    have t2 := mul_le_mul' b1 d2 m1 (abs_nonneg' _)
    grind
  have px : (x1 * x2).abs ≤ A1 * A2 := by rw [abs_mul']; exact mul_le_mul' a1 a2 n1 n2
  have py : (y1 * y2).abs ≤ B1 * B2 := by rw [abs_mul']; exact mul_le_mul' b1 b2 m1 m2
  cases op with
  | mul => exact ⟨px, py, pm⟩
  | add =>
    simp only [exOp, opD]
    refine ⟨Rat.le_trans (abs_add_le _ _) (by grind), Rat.le_trans (abs_add_le _ _) (by grind), ?_⟩
    rw [show x1 + x2 - (y1 + y2) = (x1 - y1) + (x2 - y2) by grind]
    exact Rat.le_trans (abs_add_le _ _) (by grind)
  | sub =>
    simp only [exOp, opD]
    have s1 := abs_add_le x1 (-x2); have s2 := abs_add_le y1 (-y2)
    rw [abs_neg', ← Rat.sub_eq_add_neg] at s1 s2
    refine ⟨Rat.le_trans s1 (by grind), Rat.le_trans s2 (by grind), ?_⟩
    rw [show x1 - x2 - (y1 - y2) = (x1 - y1) + -(x2 - y2) by grind]
    have := abs_add_le (x1 - y1) (-(x2 - y2))
    rw [abs_neg'] at this
    exact Rat.le_trans this (by grind)
  | fma o1 o0 =>
    obtain ⟨a3, b3, d3⟩ := h3 o1 o0 rfl
    simp only at a3 b3 d3
    simp only [exOp, opD]
    generalize (o1 != o0) = s1
    have e1 : (if s1 then -x1 else x1) * x2 = if s1 then -(x1 * x2) else x1 * x2 := by
      cases s1 <;> simp [Rat.neg_mul]
    have e2 : (if s1 then -y1 else y1) * y2 = if s1 then -(y1 * y2) else y1 * y2 := by
      cases s1 <;> simp [Rat.neg_mul]
    rw [e1, e2]
    refine ⟨?_, ?_, ?_⟩
    · have := abs_add_le (if s1 then -(x1 * x2) else x1 * x2) (if o1 then -x3 else x3)
      rw [sgn_abs, sgn_abs] at this; exact Rat.le_trans this (by grind)
    · have := abs_add_le (if s1 then -(y1 * y2) else y1 * y2) (if o1 then -y3 else y3)
      rw [sgn_abs, sgn_abs] at this; exact Rat.le_trans this (by grind)
    · rw [show (if s1 then -(x1 * x2) else x1 * x2) + (if o1 then -x3 else x3) -
          ((if s1 then -(y1 * y2) else y1 * y2) + (if o1 then -y3 else y3)) =
          ((if s1 then -(x1 * x2) else x1 * x2) - (if s1 then -(y1 * y2) else y1 * y2)) +
          ((if o1 then -x3 else x3) - (if o1 then -y3 else y3)) by grind, sgn_sub, sgn_sub]
      have := abs_add_le (if s1 then -(x1 * x2 - y1 * y2) else x1 * x2 - y1 * y2)
        (if o1 then -(x3 - y3) else x3 - y3)
      rw [sgn_abs, sgn_abs] at this; exact Rat.le_trans this (by grind)

/-- A `prox` entry for the pair (either order). -/
def proxOf (prox : List (Tm × Tm × Rat)) (a b : Tm) : Option Rat :=
  match prox.find? (fun p => p.1 == a && p.2.1 == b) with
  | some p => some p.2.2
  | none => (prox.find? (fun p => p.1 == b && p.2.1 == a)).map (·.2.2)

theorem proxOf_sound {ρ : Env} {dbl : Bool} {prox : List (Tm × Tm × Rat)} (hp : ProxOk ρ dbl prox)
    {a b : Tm} {d : Rat} (h : proxOf prox a b = some d) :
    ∃ v w, valW dbl (a.W ρ) = some v ∧ valW dbl (b.W ρ) = some w ∧ (v - w).abs ≤ d := by
  unfold proxOf at h
  split at h
  · rename_i p hf
    cases h
    have he := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨v, w, hv, hw, hle⟩ := hp p (List.mem_of_find?_eq_some hf)
    rw [he.1] at hv; rw [he.2] at hw
    exact ⟨v, w, hv, hw, hle⟩
  · cases hf : prox.find? (fun p => p.1 == b && p.2.1 == a) with
    | none => rw [hf] at h; cases h
    | some p =>
      rw [hf] at h; cases h
      have he := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨v, w, hv, hw, hle⟩ := hp p (List.mem_of_find?_eq_some hf)
      rw [he.1] at hv; rw [he.2] at hw
      refine ⟨w, v, hw, hv, ?_⟩
      rw [show w - v = -(v - w) by grind, abs_neg']; exact hle

/-- The leaves' and the fallback's bounds: both magnitudes and a difference. -/
def lipLeaf (rng : List (Tm × Range)) (prox : List (Tm × Tm × Rat)) (dbl : Bool) (a b : Tm) :
    Option (Rat × Rat × Rat) :=
  match magK rng dbl a, magK rng dbl b with
  | some A, some B =>
    if a == b then some (A, B, 0)
    else match proxOf prox a b with
      | some d => some (A, B, d)
      | none => (inferDiff rng dbl a b).map fun d => (A, B, d)
  | _, _ => none

/-- `lip a b = (A, B, D)`: `|a| ≤ A`, `|b| ≤ B`, `|a − b| ≤ D` (values). -/
def lip (rng : List (Tm × Range)) (prox : List (Tm × Tm × Rat)) (dbl : Bool) (a b : Tm) :
    Option (Rat × Rat × Rat) :=
  match a with
  | .uf k a1 a2 a3 =>
    match b with
    | .uf k' b1 b2 b3 =>
      match opOf k with
      | some (d, op) =>
        if d = dbl ∧ k = k' then
          match lip rng prox dbl a1 b1, lip rng prox dbl a2 b2,
              (match op with | .fma _ _ => lip rng prox dbl a3 b3 | _ => some (0, 0, 0)) with
          | some q1, some q2, some q3 =>
            let q := opD op q1 q2 q3
            let u := uR (fmtOf dbl)
            let η := etaR (fmtOf dbl)
            if 0 ≤ q1.2.2 ∧ 0 ≤ q2.2.2 ∧ 0 ≤ q3.2.2 ∧ q.1 ≤ maxFin (fmtOf dbl) ∧
                q.2.1 ≤ maxFin (fmtOf dbl) then
              some (q.1 + (u * q.1 + η), q.2.1 + (u * q.2.1 + η),
                q.2.2 + (u * q.1 + η) + (u * q.2.1 + η))
            else lipLeaf rng prox dbl a b
          | _, _, _ => lipLeaf rng prox dbl a b
        else lipLeaf rng prox dbl a b
      | none => lipLeaf rng prox dbl a b
    | _ => lipLeaf rng prox dbl a b
  | _ => lipLeaf rng prox dbl a b

/-- What `lip` promises. -/
def LipGood (ρ : Env) (dbl : Bool) (a b : Tm) (q : Rat × Rat × Rat) : Prop :=
  ∃ v w, valW dbl (a.W ρ) = some v ∧ valW dbl (b.W ρ) = some w ∧ v.abs ≤ q.1 ∧ w.abs ≤ q.2.1 ∧
    (v - w).abs ≤ q.2.2

theorem lipLeaf_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {prox : List (Tm × Tm × Rat)}
    (hr : RangesOk ρ dbl rng) (hp : ProxOk ρ dbl prox) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u)
    {a b : Tm} {q : Rat × Rat × Rat} (h : lipLeaf rng prox dbl a b = some q) : LipGood ρ dbl a b q := by
  unfold lipLeaf at h
  split at h
  · rename_i A B hA hB
    obtain ⟨v, hv, hvA⟩ := magK_sound hr hu hu1 hA
    obtain ⟨w, hw, hwB⟩ := magK_sound hr hu hu1 hB
    split at h
    · rename_i he
      cases h
      simp only [beq_iff_eq] at he; subst he
      rw [hv] at hw; cases hw
      exact ⟨v, v, hv, hv, hvA, hwB, by rw [Rat.sub_self]; exact zero_le_zero_abs⟩
    · split at h
      · rename_i d hd
        cases h
        obtain ⟨v', w', hv', hw', hle⟩ := proxOf_sound hp hd
        rw [hv] at hv'; cases hv'; rw [hw] at hw'; cases hw'
        exact ⟨v, w, hv, hw, hvA, hwB, hle⟩
      · cases hi : inferDiff rng dbl a b with
        | none => rw [hi] at h; cases h
        | some d =>
          rw [hi] at h; cases h
          obtain ⟨v', w', hv', hw', hle⟩ := inferDiff_sound hr hu hu1 hi
          rw [hv] at hv'; cases hv'; rw [hw] at hw'; cases hw'
          exact ⟨v, w, hv, hw, hvA, hwB, hle⟩
  · cases h

theorem lip_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {prox : List (Tm × Tm × Rat)}
    (hr : RangesOk ρ dbl rng) (hp : ProxOk ρ dbl prox) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) :
    ∀ (a b : Tm) {q : Rat × Rat × Rat}, lip rng prox dbl a b = some q → LipGood ρ dbl a b q := by
  intro a
  induction a
  case uf k a1 a2 a3 ih1 ih2 ih3 =>
    intro b q h
    cases b
    case uf k' b1 b2 b3 =>
      have leaf := fun (h : lipLeaf rng prox dbl (.uf k a1 a2 a3) (.uf k' b1 b2 b3) = some q) =>
        lipLeaf_sound hr hp hu hu1 h
      unfold lip at h
      cases hop : opOf k with
      | none => rw [hop] at h; exact leaf h
      | some p =>
        obtain ⟨d, op⟩ := p
        rw [hop] at h
        dsimp only at h
        split at h
        case isFalse => exact leaf h
        rename_i hc
        obtain ⟨hd, rfl⟩ := hc
        subst hd
        cases h1 : lip rng prox d a1 b1 with
        | none => rw [h1] at h; exact leaf h
        | some q1 =>
        cases h2 : lip rng prox d a2 b2 with
        | none => rw [h1, h2] at h; exact leaf h
        | some q2 =>
        cases h3 : (match op with | .fma _ _ => lip rng prox d a3 b3 | _ => some (0, 0, 0)) with
        | none => rw [h1, h2, h3] at h; exact leaf h
        | some q3 =>
        rw [h1, h2, h3] at h
        dsimp only at h
        split at h
        case isFalse => exact leaf h
        rename_i hb
        obtain ⟨hd1, hd2, hd3, hmx, hmy⟩ := hb
        cases h
        obtain ⟨x1, y1, hx1, hy1, ax1, ay1, dd1⟩ := ih1 b1 h1
        obtain ⟨x2, y2, hx2, hy2, ax2, ay2, dd2⟩ := ih2 b2 h2
        -- the third operand: an FMA's addend, else unused (`0`)
        have h3' : ∃ x3 y3, (∀ o1 o0, op = .fma o1 o0 →
            valW d (a3.W ρ) = some x3 ∧ valW d (b3.W ρ) = some y3) ∧
            (∀ o1 o0, op = .fma o1 o0 → x3.abs ≤ q3.1 ∧ y3.abs ≤ q3.2.1 ∧ (x3 - y3).abs ≤ q3.2.2) := by
          cases op with
          | fma o1 o0 =>
            obtain ⟨x3, y3, hx3, hy3, ax3, ay3, dd3⟩ := ih3 b3 h3
            exact ⟨x3, y3, ⟨fun _ _ _ => ⟨hx3, hy3⟩, fun _ _ _ => ⟨ax3, ay3, dd3⟩⟩⟩
          | _ => refine ⟨0, 0, ?_, ?_⟩ <;> intro _ _ e <;> cases e
        obtain ⟨x3, y3, hv3, hb3⟩ := h3'
        have hD := opD_sound op ⟨ax1, ay1, dd1⟩ ⟨ax2, ay2, dd2⟩ hb3
        obtain ⟨hX, hY, hXY⟩ := hD
        have hF := fmtOf_ok d
        have nx := opBits_near d op (a := view d (a1.W ρ)) (b := view d (a2.W ρ))
          (c := view d (a3.W ρ)) hx1 hx2 (fun o1 o0 e => (hv3 o1 o0 e).1) (Rat.le_trans hX hmx)
        have ny := opBits_near d op (a := view d (b1.W ρ)) (b := view d (b2.W ρ))
          (c := view d (b3.W ρ)) hy1 hy2 (fun o1 o0 e => (hv3 o1 o0 e).2) (Rat.le_trans hY hmy)
        obtain ⟨r, hr', hre⟩ := nx
        obtain ⟨t, ht', hte⟩ := ny
        have hu0 : 0 ≤ uR (fmtOf d) := Rat.le_of_lt (p2_pos _)
        have hη0 : 0 ≤ etaR (fmtOf d) := Rat.le_of_lt (p2_pos _)
        have er : (r - exOp op x1 x2 x3).abs ≤ uR (fmtOf d) * (opD op q1 q2 q3).1 + etaR (fmtOf d) :=
          Rat.le_trans hre (by have := mul_le_mul_l hX hu0; grind)
        have et : (t - exOp op y1 y2 y3).abs ≤ uR (fmtOf d) * (opD op q1 q2 q3).2.1 + etaR (fmtOf d) :=
          Rat.le_trans hte (by have := mul_le_mul_l hY hu0; grind)
        refine ⟨r, t, ?_, ?_, ?_, ?_, ?_⟩
        · show fpVal _ (view d (ρ.u k (a1.W ρ) (a2.W ρ) (a3.W ρ))) = some r
          rw [hu hop]; exact hr'
        · show fpVal _ (view d (ρ.u k (b1.W ρ) (b2.W ρ) (b3.W ρ))) = some t
          rw [hu hop]; exact ht'
        · have := abs_le_add er hX; grind
        · have := abs_le_add et hY; grind
        · have t1 := abs_sub_tri r (exOp op x1 x2 x3) t
          have t2 := abs_sub_tri (exOp op x1 x2 x3) (exOp op y1 y2 y3) t
          have e3 : (exOp op y1 y2 y3 - t).abs = (t - exOp op y1 y2 y3).abs := by
            rw [show exOp op y1 y2 y3 - t = -(t - exOp op y1 y2 y3) by grind, abs_neg']
          grind
    all_goals (unfold lip at h; exact lipLeaf_sound hr hp hu hu1 h)
  all_goals (intro b q h; unfold lip at h; exact lipLeaf_sound hr hp hu hu1 h)

/-- FDIV on both sides by the same denominator, the numerators compared by `lip` (inputs within
    `prox` of each other: an accumulator's two sides after a loop, `pairOutL`):
    `|n1/d − n2/d| ≤ |n1 − n2| / min |d|`, and the two roundings. -/
def lipDivDiff (rng : List (Tm × Range)) (prox : List (Tm × Tm × Rat)) (dbl : Bool) (a b : Tm)
    (leaf : Bool := false) : Option Rat :=
  match divArgs dbl a, divArgs dbl b with
  | some (_, n1, d1, _), some (_, n2, d2, _) =>
    if d1 = d2 then
      -- (`leaf`: the numerators compared as a whole, a pair `prox` bounds)
      match (if leaf then lipLeaf rng prox dbl n1 n2 else lip rng prox dbl n1 n2),
          inferK rng dbl [] d1 with
      | some q, some D =>
        let m := (D.1.widen D.2).minAbs
        if 0 < m ∧ q.1 * m⁻¹ ≤ maxFin (fmtOf dbl) ∧ q.2.1 * m⁻¹ ≤ maxFin (fmtOf dbl) then
          some (q.2.2 * m⁻¹ + (uR (fmtOf dbl) * (q.1 * m⁻¹) + etaR (fmtOf dbl)) +
            (uR (fmtOf dbl) * (q.2.1 * m⁻¹) + etaR (fmtOf dbl)))
        else none
      | _, _ => none
    else none
  | _, _ => none

theorem abs_inv_eq (v : Rat) (h : v ≠ 0) : (v⁻¹).abs = v.abs⁻¹ := by
  have h1 : v.abs * (v⁻¹).abs = 1 := by
    rw [← abs_mul', Rat.mul_inv_cancel v h]; decide
  have h2 : v.abs * v.abs⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have : v.abs * ((v⁻¹).abs - v.abs⁻¹) = 0 := by
    rw [show v.abs * ((v⁻¹).abs - v.abs⁻¹) = v.abs * (v⁻¹).abs - v.abs * v.abs⁻¹ by grind, h1, h2]; grind
  rcases Rat.mul_eq_zero.1 this with h | h
  · grind
  · grind

theorem lipDivDiff_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {prox : List (Tm × Tm × Rat)}
    (hr : RangesOk ρ dbl rng) (hp : ProxOk ρ dbl prox) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u)
    {a b : Tm} {d : Rat} {leaf : Bool} (h : lipDivDiff rng prox dbl a b leaf = some d) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ (va - vb).abs ≤ d := by
  unfold lipDivDiff at h
  split at h
  · rename_i k1 n1 d1 c1 k2 n2 d2 c2 ha hb
    obtain ⟨rfl, hd1⟩ := divArgs_eq ha
    obtain ⟨rfl, hd2⟩ := divArgs_eq hb
    split at h
    · rename_i hdd
      subst hdd
      split at h
      · rename_i q D hq hD
        dsimp only at h
        split at h
        · rename_i hc
          obtain ⟨hm, hA, hB⟩ := hc
          cases h
          have hg : LipGood ρ dbl n1 n2 q := by
            split at hq
            · exact lipLeaf_sound hr hp hu hu1 hq
            · exact lip_sound hr hp hu hu1 _ _ hq
          obtain ⟨x, y, hx, hy, ax, ay, dxy⟩ := hg
          obtain ⟨vd, hvd, hxd, hed, -⟩ := inferK_sound hr hu hu1 d1 hD
          have hW := Range.widen_mem hxd hed
          have hmin := Range.minAbs_le hW
          generalize (D.1.widen D.2).minAbs = m at hm hmin hA hB ⊢
          have hvdpos : 0 < vd.abs := by grind
          have hd0 : vd ≠ 0 := by intro e; subst e; simp at hvdpos
          have hinv : vd.abs⁻¹ ≤ m⁻¹ := inv_anti hmin (Rat.mul_pos hm hvdpos)
          have hi0 : 0 ≤ vd.abs⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 hvdpos)
          have hm0 : 0 ≤ m⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 hm)
          have q1 : (x / vd).abs ≤ q.1 * m⁻¹ := by
            rw [Rat.div_def, abs_mul', abs_inv_eq vd hd0]
            exact mul_le_mul' ax hinv (abs_nonneg' _) hi0
          have q2 : (y / vd).abs ≤ q.2.1 * m⁻¹ := by
            rw [Rat.div_def, abs_mul', abs_inv_eq vd hd0]
            exact mul_le_mul' ay hinv (abs_nonneg' _) hi0
          obtain ⟨r1, hr1, hre1⟩ := div_val (c := c1) hu1 hd1 hx hvd hd0 (Rat.le_trans q1 hA)
          obtain ⟨r2, hr2, hre2⟩ := div_val (c := c2) hu1 hd2 hy hvd hd0 (Rat.le_trans q2 hB)
          refine ⟨r1, r2, hr1, hr2, ?_⟩
          have hdiff : (x / vd - y / vd).abs ≤ q.2.2 * m⁻¹ := by
            rw [Rat.div_def, Rat.div_def, show x * vd⁻¹ - y * vd⁻¹ = (x - y) * vd⁻¹ by grind, abs_mul',
              abs_inv_eq vd hd0]
            exact mul_le_mul' dxy hinv (abs_nonneg' _) hi0
          have hu0 : 0 ≤ uR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
          have t1 := mul_le_mul_l q1 hu0
          have t2 := mul_le_mul_l q2 hu0
          have tri1 := abs_sub_tri r1 (x / vd) r2
          have tri2 := abs_sub_tri (x / vd) (y / vd) r2
          have e : (y / vd - r2).abs = (r2 - y / vd).abs := by
            rw [show y / vd - r2 = -(r2 - y / vd) by grind, abs_neg']
          grind
        · cases h
      · cases h
    · cases h
  · cases h

/-- The lockstep bound of an output pair. -/
def lipDiff (rng : List (Tm × Range)) (prox : List (Tm × Tm × Rat)) (dbl : Bool) (a b : Tm) :
    Option Rat :=
  (lip rng prox dbl a b).map (·.2.2)

theorem lipDiff_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {prox : List (Tm × Tm × Rat)}
    (hr : RangesOk ρ dbl rng) (hp : ProxOk ρ dbl prox) (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u)
    {a b : Tm} {d : Rat} (h : lipDiff rng prox dbl a b = some d) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ (va - vb).abs ≤ d := by
  unfold lipDiff at h
  cases hl : lip rng prox dbl a b with
  | none => rw [hl] at h; cases h
  | some q =>
    rw [hl] at h; cases h
    obtain ⟨v, w, hv, hw, -, -, hd⟩ := lip_sound hr hp hu hu1 a b hl
    exact ⟨v, w, hv, hw, hd⟩

end NoCompiler.Rel.Approx

namespace NoCompiler.Rel.Approx
open NoCompiler.FP

/-- An output within its tolerance by the lockstep bound. -/
def tolLip (rng : List (Tm × Range)) (prox : List (Tm × Tm × Rat)) (dbl : Bool) (t : Tol)
    (a b : Tm) : Bool :=
  match lipDiff rng prox dbl a b with
  | some d => decide (0 ≤ t.rel) && decide (d ≤ t.abs + t.rel * magLo rng dbl a)
  | none => false

theorem tolLip_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} {prox : List (Tm × Tm × Rat)}
    {t : Tol} {a b : Tm} (hr : RangesOk ρ dbl rng) (hp : ProxOk ρ dbl prox) (hu : UfOk ρ.u)
    (hu1 : UfOk1 ρ.u) (h : tolLip rng prox dbl t a b = true) :
    ∃ va vb, valW dbl (a.W ρ) = some va ∧ valW dbl (b.W ρ) = some vb ∧ t.Ok va vb := by
  unfold tolLip at h
  split at h
  · rename_i d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨va, vb, hva, hvb, hle⟩ := lipDiff_sound hr hp hu hu1 hd
    have m := magLo_le hr hu hu1 hva
    have := Rat.mul_le_mul_of_nonneg_left m h.1
    exact ⟨va, vb, hva, hvb, by unfold Tol.Ok; grind⟩
  · cases h

end NoCompiler.Rel.Approx
