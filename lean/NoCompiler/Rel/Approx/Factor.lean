import NoCompiler.Rel.Approx.Infer

/-!
# An accumulator's update with a factor (error recurrence)

An iteration's next accumulator `t`, exactly `α · a + r` with `a` the accumulator: the polynomial
`α` the same for every lane and on both sides, `|α| ≤ A ≤ 1` over the ranges (Horner's rule with
`|x| ≤ 1`, exponential smoothing). Then each lane's magnitude is at most `A |a| + |r| + e` and the
sums' difference `Δ` at most `A |Δ| + e_A + e_B`: the recurrence `E_{k+1} ≤ A E_k + β`. The loop's
invariant (`LInv`: `|Δ| ≤ D0 + k · d`) is kept when `A · D0 + β ≤ D0 + u · d`: linear growth
(`A = 1`, as an additive update, `lanesB`) or a constant bound `D0 = β / (1 - A)` (`A < 1`).
`lanesStep` takes either form and states what both give.
-/
namespace NoCompiler.Rel.Approx
open NoCompiler.Rel NoCompiler.FP

/-- `p` split on the leaf `a`: the monomials with `a` (one `a` taken out) and the others. -/
def factorP (a : Tm) : List Mono → List Mono × List Mono
  | [] => ([], [])
  | m :: p =>
    let fr := factorP a p
    if m.2.contains a then ((m.1, m.2.erase a) :: fr.1, fr.2) else (fr.1, m :: fr.2)

theorem factorP_sound (ρ : Env) (dbl : Bool) (a : Tm) : ∀ p : List Mono,
    polyV ρ dbl p = leafV ρ dbl a * polyV ρ dbl (factorP a p).1 + polyV ρ dbl (factorP a p).2
  | [] => by simp only [factorP, polyV, List.foldr_nil]; grind
  | m :: p => by
    have IH := factorP_sound ρ dbl a p
    simp only [factorP]
    split
    · rename_i hc
      have hp := prodL_perm ρ dbl (List.perm_cons_erase (List.contains_iff_mem.1 hc))
      simp only [polyV, List.foldr_cons] at IH ⊢
      have hm : monoV ρ dbl m = leafV ρ dbl a * monoV ρ dbl (m.1, m.2.erase a) := by
        simp only [monoV]
        rw [hp]; simp only [prodL, List.foldr_cons]; grind
      rw [hm, IH]; grind
    · simp only [polyV, List.foldr_cons] at IH ⊢
      rw [IH]; grind

/-- A next value's factor and rest on the accumulator `a`. -/
def factorOf (dbl : Bool) (a t : Tm) : List Mono × List Mono :=
  let fr := factorP a (canon (monos dbl t))
  (canon fr.1, fr.2)

theorem factorOf_sound {ρ : Env} {dbl : Bool} (a t : Tm) :
    exT ρ dbl t = leafV ρ dbl a * polyV ρ dbl (factorOf dbl a t).1 + polyV ρ dbl (factorOf dbl a t).2 := by
  rw [← monos_sound, ← polyV_canon ρ dbl (monos dbl t), factorP_sound ρ dbl a]
  simp only [factorOf, polyV_canon]

/-- Each lane's next value with the factor `F` (canonical): the rests, the largest growth of a
    lane's magnitude, the sum of the inferred errors. -/
def lanesF (rng : List (Tm × Range)) (dbl : Bool) (F : List Mono) :
    List (Tm × Tm) → Option (List Mono × Rat × Rat)
  | [] => some ([], 0, 0)
  | (a, t) :: l =>
    let fr := factorOf dbl a t
    if fr.1.isPerm F then
      match infer rng dbl t, polyB rng fr.2, lanesF rng dbl F l with
      | some i, some x, some (rs, g, es) => some (fr.2 ++ rs, maxR (x + i.2) g, i.2 + es)
      | _, _, _ => none
    else none

theorem lanesF_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} (hr : RangesOk ρ dbl rng)
    (hu : UfOk ρ.u) {F : List Mono} {A : Rat} (hF : (polyV ρ dbl F).abs ≤ A) :
    ∀ (l : List (Tm × Tm)) {rs : List Mono} {g es : Rat}, lanesF rng dbl F l = some (rs, g, es) →
      (∀ p ∈ l, ∃ v, valW dbl (p.2.W ρ) = some v ∧ v.abs ≤ A * (leafV ρ dbl p.1).abs + g) ∧
      (sumV ρ dbl (l.map (·.2)) - (polyV ρ dbl F * sumV ρ dbl (l.map (·.1)) + polyV ρ dbl rs)).abs
        ≤ es ∧ 0 ≤ g
  | [], rs, g, es, h => by
    simp only [lanesF, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨by simp, ?_, by decide⟩
    simp only [List.map_nil, sumV, List.foldr]
    rw [show ((0:Rat) - (polyV ρ dbl F * 0 + polyV ρ dbl [])) = 0 by simp only [polyV, List.foldr_nil, Rat.mul_zero]; grind]
    show (0:Rat).abs ≤ 0
    decide
  | (a, t) :: l, rs, g, es, h => by
    simp only [lanesF] at h
    split at h
    · rename_i hperm
      split at h
      · rename_i i x rs' g' es' hi hx hl
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨IH1, IH2, IH3⟩ := lanesF_sound hr hu hF l hl
        obtain ⟨v, hv, -, he, -⟩ := infer_sound hr hu t hi
        have hfv : polyV ρ dbl (factorOf dbl a t).1 = polyV ρ dbl F :=
          polyV_perm ρ dbl (List.isPerm_iff.1 hperm)
        rw [factorOf_sound a t, hfv] at he
        have hxb := polyB_sound hr _ hx
        have hlv : leafV ρ dbl t = v := by simp [leafV, hv]
        have hgrow : v.abs ≤ A * (leafV ρ dbl a).abs + (x + i.2) := by
          have h1 := abs_add_le (v - (leafV ρ dbl a * polyV ρ dbl F + polyV ρ dbl (factorOf dbl a t).2))
            (leafV ρ dbl a * polyV ρ dbl F + polyV ρ dbl (factorOf dbl a t).2)
          have h2 := abs_add_le (leafV ρ dbl a * polyV ρ dbl F) (polyV ρ dbl (factorOf dbl a t).2)
          have h3 : (leafV ρ dbl a * polyV ρ dbl F).abs ≤ A * (leafV ρ dbl a).abs := by
            rw [abs_mul']
            have := mul_le_mul_l hF (abs_nonneg' (leafV ρ dbl a))
            grind
          rw [show v - (leafV ρ dbl a * polyV ρ dbl F + polyV ρ dbl (factorOf dbl a t).2) +
            (leafV ρ dbl a * polyV ρ dbl F + polyV ρ dbl (factorOf dbl a t).2) = v by grind] at h1
          grind
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨v, hv, Rat.le_trans hgrow (by have := le_maxR_l (x + i.2) g'; grind)⟩
          · obtain ⟨w, hw, hb⟩ := IH1 p hp
            exact ⟨w, hw, Rat.le_trans hb (by have := le_maxR_r (x + i.2) g'; grind)⟩
        · simp only [List.map_cons, sumV, List.foldr, polyV_append] at IH2 ⊢
          rw [hlv]
          have := abs_add_le (v - (leafV ρ dbl a * polyV ρ dbl F + polyV ρ dbl (factorOf dbl a t).2))
            (List.foldr (fun a acc => leafV ρ dbl a + acc) 0 (l.map (·.2)) -
              (polyV ρ dbl F * List.foldr (fun a acc => leafV ρ dbl a + acc) 0 (l.map (·.1)) +
                polyV ρ dbl rs'))
          grind
        · exact Rat.le_trans IH3 (le_maxR_r _ _)
      · cases h
    · cases h

/-- The factor of the first lane's next value (the one every lane must have). -/
def factorHead (dbl : Bool) : List (Tm × Tm) → Option (List Mono)
  | (a, t) :: _ => some (factorOf dbl a t).1
  | [] => none

/-- One iteration of both sides' lanes: each lane's magnitude at most `A` times the previous
    one's plus `gA` / `gB`, the sums' difference at most `A` times the previous one's plus `e`
    (`0 ≤ A ≤ 1`). Additive (`lanesB`, the rests the same, `A = 1`) or with a factor (`lanesF`, the
    factor and the rests the same, `A` the factor's bound). -/
def lanesStep (rng : List (Tm × Range)) (dbl : Bool) (lA lB : List (Tm × Tm)) :
    Option (Rat × Rat × Rat × Rat) :=
  match lanesB rng dbl lA, lanesB rng dbl lB with
  | some (rA, gA, eA), some (rB, gB, eB) =>
    if rA.isPerm rB then some (1, gA, gB, eA + eB) else none
  | _, _ =>
    match factorHead dbl lA with
    | some F =>
      match polyB rng F, lanesF rng dbl F lA, lanesF rng dbl F lB with
      | some A, some (rA, gA, eA), some (rB, gB, eB) =>
        if decide (0 ≤ A ∧ A ≤ 1) && rA.isPerm rB then some (A, gA, gB, eA + eB) else none
      | _, _, _ => none
    | none => none

theorem abs_mix (vA vB oA oB f r A : Rat) (hf : f.abs ≤ A) :
    (vA - vB).abs ≤ A * (oA - oB).abs + ((vA - (f * oA + r)).abs + (vB - (f * oB + r)).abs) := by
  have e : vA - vB = (vA - (f * oA + r)) - (vB - (f * oB + r)) + f * (oA - oB) := by grind
  rw [e]
  have t1 := abs_add_le ((vA - (f * oA + r)) - (vB - (f * oB + r))) (f * (oA - oB))
  have t2 := abs_add_le (vA - (f * oA + r)) (-(vB - (f * oB + r)))
  rw [abs_neg', ← Rat.sub_eq_add_neg] at t2
  have t3 : (f * (oA - oB)).abs ≤ A * (oA - oB).abs := by
    rw [abs_mul']
    exact Rat.mul_le_mul_of_nonneg_right hf (abs_nonneg' _)
  grind

theorem lanesStep_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} (hr : RangesOk ρ dbl rng)
    (hu : UfOk ρ.u) {lA lB : List (Tm × Tm)} {A gA gB e : Rat}
    (h : lanesStep rng dbl lA lB = some (A, gA, gB, e)) :
    0 ≤ A ∧ A ≤ 1 ∧
    (∀ p ∈ lA, ∃ v, valW dbl (p.2.W ρ) = some v ∧ v.abs ≤ A * (leafV ρ dbl p.1).abs + gA) ∧
    (∀ p ∈ lB, ∃ v, valW dbl (p.2.W ρ) = some v ∧ v.abs ≤ A * (leafV ρ dbl p.1).abs + gB) ∧
    (sumV ρ dbl (lA.map (·.2)) - sumV ρ dbl (lB.map (·.2))).abs ≤
      A * (sumV ρ dbl (lA.map (·.1)) - sumV ρ dbl (lB.map (·.1))).abs + e := by
  -- the additive form is the factor 1
  have add_as (l : List (Tm × Tm)) {rs : List Mono} {g es : Rat} (hl : lanesB rng dbl l = some (rs, g, es)) :
      (∀ p ∈ l, ∃ v, valW dbl (p.2.W ρ) = some v ∧ v.abs ≤ 1 * (leafV ρ dbl p.1).abs + g) ∧
      (sumV ρ dbl (l.map (·.2)) - ((1 : Rat) * sumV ρ dbl (l.map (·.1)) + polyV ρ dbl rs)).abs ≤ es := by
    obtain ⟨s1, s2, -⟩ := lanesB_sound hr hu l hl
    refine ⟨fun p hp => ?_, by rw [Rat.one_mul]; exact s2⟩
    obtain ⟨v, hv, hb⟩ := s1 p hp
    refine ⟨v, hv, ?_⟩
    have := abs_add_le (v - leafV ρ dbl p.1) (leafV ρ dbl p.1)
    rw [show v - leafV ρ dbl p.1 + leafV ρ dbl p.1 = v by grind] at this
    grind
  unfold lanesStep at h
  split at h
  · rename_i rA gA' eA rB gB' eB hA hB
    split at h
    · rename_i hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨a1, a2⟩ := add_as lA hA
      obtain ⟨b1, b2⟩ := add_as lB hB
      rw [← polyV_perm ρ dbl (List.isPerm_iff.1 hp)] at b2
      refine ⟨by decide, by decide, a1, b1, ?_⟩
      have := abs_mix (sumV ρ dbl (lA.map (·.2))) (sumV ρ dbl (lB.map (·.2)))
        (sumV ρ dbl (lA.map (·.1))) (sumV ρ dbl (lB.map (·.1))) 1 (polyV ρ dbl rA) 1 (by decide)
      grind
    · cases h
  · split at h
    · rename_i F _
      split at h
      · rename_i A' rA gA' eA rB gB' eB hFb hA hB
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨hA0, hA1⟩, hp⟩ := hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          have hF : (polyV ρ dbl F).abs ≤ A' := polyB_sound hr F hFb
          obtain ⟨a1, a2, -⟩ := lanesF_sound hr hu hF lA hA
          obtain ⟨b1, b2, -⟩ := lanesF_sound hr hu hF lB hB
          rw [← polyV_perm ρ dbl (List.isPerm_iff.1 hp)] at b2
          refine ⟨hA0, hA1, a1, b1, ?_⟩
          have := abs_mix (sumV ρ dbl (lA.map (·.2))) (sumV ρ dbl (lB.map (·.2)))
            (sumV ρ dbl (lA.map (·.1))) (sumV ρ dbl (lB.map (·.1))) (polyV ρ dbl F) (polyV ρ dbl rA) A' hF
          grind
        · cases h
      · cases h
    · cases h

end NoCompiler.Rel.Approx
