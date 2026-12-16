import NoCompiler.FP.Round

/-
The rounding lemma for upstream's operations (Arm64/Trusted/ISA/Float.lean), round to nearest
even, finite operands, exact result at most the largest finite value in magnitude: the result is
finite and within `u·|exact| + η` of the exact result.
-/
namespace NoCompiler.FP
open Arm64

/-! ## Unpacked operands -/

theorem unpackRaw_sign (fmt : FpFormat) (x : BitVec fmt.width) :
    (fmt.unpackRaw x.toNat).1 = x.msb := by
  unfold FpFormat.unpackRaw
  rw [BitVec.msb_eq_getLsbD_last]
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow,
    Nat.and_one_is_mod]
  have : fmt.width - 1 = fmt.expBits + fmt.fracBits := by simp only [FpFormat.width]; omega
  rw [this]
  have hb := Nat.mod_lt (x.toNat / 2 ^ (fmt.expBits + fmt.fracBits)) (show 2 > 0 by decide)
  generalize x.toNat / 2 ^ (fmt.expBits + fmt.fracBits) % 2 = b at hb
  cases h : decide (b = 1) <;> simp at h ⊢ <;> omega

theorem unpackFp_finite (fmt : FpFormat) (x : BitVec fmt.width) {s : Bool} {sig : Nat} {e : Int}
    (h : fmt.unpackFp x = .finite s sig e) :
    s = x.msb ∧ sig ≠ 0 ∧ sig < 2 ^ (fmt.fracBits + 1) ∧ fmt.minExp2 ≤ e := by
  have hs := unpackRaw_sign fmt x
  unfold FpFormat.unpackFp at h
  generalize hr : fmt.unpackRaw x.toNat = r at h hs
  obtain ⟨sg, ex, fr⟩ := r
  have hfr : fr < 2 ^ fmt.fracBits := by
    have : fr = x.toNat % 2 ^ fmt.fracBits := by
      unfold FpFormat.unpackRaw at hr; simp only [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
        Prod.mk.injEq] at hr; exact hr.2.2.symm
    rw [this]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only at h hs
  split at h
  · split at h <;> cases h
  · split at h
    · cases h
    · unfold FpFormat.unpackFinite at h
      rw [hr] at h
      simp only at h
      split at h
      · cases h
        rename_i h1 h2
        refine ⟨hs, ?_, by rw [Nat.pow_succ]; omega, Int.le_refl _⟩
        simp_all
      · cases h
        rename_i h1 h2
        refine ⟨hs, ?_, ?_, ?_⟩
        · rw [or_two_pow _ _ hfr]; have := Nat.two_pow_pos fmt.fracBits; omega
        · rw [or_two_pow _ _ hfr, Nat.pow_succ]; omega
        · rw [minExp2_eq]; simp only [Int.ofNat_eq_natCast] at *; simp at h2; omega

theorem unpackFp_zero (fmt : FpFormat) (x : BitVec fmt.width) {s : Bool}
    (h : fmt.unpackFp x = .zero s) : s = x.msb := by
  have hs := unpackRaw_sign fmt x
  unfold FpFormat.unpackFp at h
  generalize fmt.unpackRaw x.toNat = r at h hs
  obtain ⟨sg, ex, fr⟩ := r
  simp only at h hs
  split at h
  · split at h <;> cases h
  · split at h
    · cases h; exact unpackRaw_sign fmt x
    · unfold FpFormat.unpackFinite at h; split at h <;> simp_all

/-- A finite operand: a finite number or a zero. -/
theorem fpVal_some (fmt : FpFormat) (x : BitVec fmt.width) {v : Rat} (h : fpVal fmt x = some v) :
    (∃ sig e, fmt.unpackFp x = .finite x.msb sig e ∧ v = sgnR x.msb * (sig : Rat) * p2 e ∧
        sig ≠ 0 ∧ sig < 2 ^ (fmt.fracBits + 1) ∧ fmt.minExp2 ≤ e) ∨
      (fmt.unpackFp x = .zero x.msb ∧ v = 0) := by
  unfold fpVal at h
  cases hu : fmt.unpackFp x with
  | finite s sig e =>
    obtain ⟨hs, h1, h2, h3⟩ := unpackFp_finite fmt x hu
    subst hs
    rw [hu] at h; simp only [valU, Option.some.injEq] at h
    exact Or.inl ⟨sig, e, rfl, h.symm, h1, h2, h3⟩
  | zero s =>
    have hs := unpackFp_zero fmt x hu
    subst hs
    rw [hu] at h; simp only [valU, Option.some.injEq] at h
    exact Or.inr ⟨rfl, h.symm⟩
  | nan _ => rw [hu] at h; simp [valU] at h
  | inf _ => rw [hu] at h; simp [valU] at h

theorem processNaNs2_none (fmt : FpFormat) (a b : BitVec fmt.width) {x y : Rat}
    (ha : fpVal fmt a = some x) (hb : fpVal fmt b = some y) : processNaNs2 fmt a b = none := by
  unfold processNaNs2
  rcases fpVal_some fmt a ha with ⟨_, _, hA, _⟩ | ⟨hA, _⟩ <;>
    rcases fpVal_some fmt b hb with ⟨_, _, hB, _⟩ | ⟨hB, _⟩ <;> simp [hA, hB]

/-! ## Rounding a signed value -/

/-- The rounding lemma with a sign: `X = ±(sig + δ)·2^exp2`. -/
theorem roundDyadic_near' (fmt : FpFormat) (hF : FmtOk fmt) (sign : Bool) (sig : Nat) (exp2 : Int)
    (st : Bool) (δ : Rat) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hst : st = false → δ = 0)
    (hbits : st = true → fmt.fracBits + 2 ≤ rdBits sig) (X : Rat)
    (hX : X = sgnR sign * (((sig : Rat) + δ) * p2 exp2)) (hmax : X.abs ≤ maxFin fmt) :
    ∃ r, fpVal fmt (BitVec.ofNat fmt.width (roundDyadic fmt .RNE sign sig exp2 st).1) = some r ∧
      (r - X).abs ≤ uR fmt * X.abs + etaR fmt := by
  have hm0 : 0 ≤ ((sig : Rat) + δ) * p2 exp2 :=
    Rat.mul_nonneg (by have : (0 : Rat) ≤ sig := by exact_mod_cast Nat.zero_le _
                       grind) (Rat.le_of_lt (p2_pos _))
  have hXa : X.abs = ((sig : Rat) + δ) * p2 exp2 := by
    rw [hX, abs_mul', sgnR_abs, abs_of_nonneg hm0, Rat.one_mul]
  rw [hXa] at hmax ⊢
  obtain ⟨r, hr, he⟩ := roundDyadic_near fmt hF sign sig exp2 st δ hδ0 hδ1 hst hbits hmax
  refine ⟨sgnR sign * r, hr, ?_⟩
  have e : sgnR sign * r - X = sgnR sign * (r - ((sig : Rat) + δ) * p2 exp2) := by rw [hX]; grind
  rw [e, abs_mul', sgnR_abs, Rat.one_mul]; exact he

theorem fpVal_zero (fmt : FpFormat) (hF : FmtOk fmt) (s : Bool) :
    fpVal fmt (BitVec.ofNat fmt.width (fmt.packZero s)) = some 0 := by
  unfold FpFormat.packZero
  rw [fpVal_pack fmt s 0 0 (by have := maxExp_ge fmt hF; omega) (Nat.two_pow_pos _)]
  simp

theorem near_zero (fmt : FpFormat) : ((0 : Rat) - 0).abs ≤ uR fmt * (0 : Rat).abs + etaR fmt := by
  have h0 : (0 : Rat).abs = 0 := by decide
  rw [Rat.sub_self, h0]; have := p2_pos (fmt.minExp2 - 1); unfold etaR; grind

theorem near_exact (fmt : FpFormat) (x : Rat) : (x - x).abs ≤ uR fmt * x.abs + etaR fmt := by
  rw [Rat.sub_self]
  have h0 : (0 : Rat).abs = 0 := by decide
  rw [h0]
  have := Rat.mul_nonneg (Rat.le_of_lt (p2_pos (-((fmt.fracBits : Int) + 1)))) (abs_nonneg' x)
  have := p2_pos (fmt.minExp2 - 1); unfold etaR uR at *; grind

/-! ## Multiplication -/

theorem fpMul_near (fmt : FpFormat) (hF : FmtOk fmt) (a b : BitVec fmt.width) {x y : Rat}
    (ha : fpVal fmt a = some x) (hb : fpVal fmt b = some y) (hmax : (x * y).abs ≤ maxFin fmt) :
    ∃ r, fpVal fmt (fpMul fmt .RNE a b).1 = some r ∧
      (r - x * y).abs ≤ uR fmt * (x * y).abs + etaR fmt := by
  unfold fpMul
  rw [processNaNs2_none fmt a b ha hb]
  simp only
  rcases fpVal_some fmt a ha with ⟨sA, eA, hA, hx, hsA, _⟩ | ⟨hA, hx⟩ <;>
    rcases fpVal_some fmt b hb with ⟨sB, eB, hB, hy, hsB, _⟩ | ⟨hB, hy⟩ <;>
    simp only [hA, hB]
  · apply roundDyadic_near' fmt hF _ _ _ false 0 Rat.le_refl (by decide) (fun _ => rfl)
      (by simp) _ _ hmax
    rw [hx, hy, p2_add]; push_cast
    cases a.msb <;> cases b.msb <;> simp [sgnR] <;> grind
  all_goals
    refine ⟨0, fpVal_zero fmt hF _, ?_⟩
    subst hx hy
    simp only [Rat.zero_mul, Rat.mul_zero]
    exact near_zero fmt

/-! ## Addition of finite dyadics -/

/-- `addFiniteDyadic` after ordering the operands (`e1 ≥ e2`). -/
def addBody (fmt : FpFormat) (s1 : Bool) (m1 : Nat) (e1 : Int) (s2 : Bool) (m2 : Nat) (e2 : Int) :
    Nat × BitVec 32 :=
  let diff : Nat := (e1 - e2).toNat
  let maxShift : Nat := 2 * fmt.fracBits + 6
  let (m1Aligned, m2Aligned, expAligned, sticky) : Nat × Nat × Int × Bool :=
    if diff ≤ maxShift then
      (m1 <<< diff, m2, e2, false)
    else
      let rshift := diff - maxShift
      let m2Shifted := if rshift > 256 then 0 else m2 >>> rshift
      let st := if rshift > 256 then (m2 != 0) else (m2 &&& ((1 <<< rshift) - 1)) != 0
      (m1 <<< maxShift, m2Shifted, e1 - Int.ofNat maxShift, st)
  if s1 == s2 then
    roundDyadic fmt .RNE s1 (m1Aligned + m2Aligned) expAligned sticky
  else if !sticky then
    if m1Aligned == m2Aligned then
      (fmt.packZero (FpRoundMode.RNE == .RTN), 0#32)
    else if m1Aligned > m2Aligned then
      roundDyadic fmt .RNE s1 (m1Aligned - m2Aligned) expAligned false
    else
      roundDyadic fmt .RNE s2 (m2Aligned - m1Aligned) expAligned false
  else
    roundDyadic fmt .RNE s1 (m1Aligned - m2Aligned - 1) expAligned true

theorem addFiniteDyadic_eq (fmt : FpFormat) (sA : Bool) (mA : Nat) (eA : Int) (sB : Bool) (mB : Nat)
    (eB : Int) :
    addFiniteDyadic fmt .RNE sA mA eA sB mB eB =
      if eA ≥ eB then addBody fmt sA mA eA sB mB eB else addBody fmt sB mB eB sA mA eA := by
  unfold addFiniteDyadic
  by_cases h : eA ≥ eB
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]; rfl

theorem natSubR {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have e : a - b + b = a := by omega
  have : ((a - b : Nat) : Rat) + (b : Rat) = (a : Rat) := by exact_mod_cast e
  grind

theorem rdBits_ge {n j : Nat} (h : 2 ^ j ≤ n) : j + 1 ≤ rdBits n := by
  have hn : n ≠ 0 := by have := Nat.two_pow_pos j; omega
  simp only [rdBits, hn, beq_iff_eq, ↓reduceIte]
  have := (Nat.le_log2 hn).mpr h; omega

theorem p2_neg_mul (r : Nat) : ((2 ^ r : Nat) : Rat) * p2 (-(r : Int)) = 1 := by
  rw [p2_natR, ← p2_add, show (r : Int) + -(r : Int) = 0 by omega, p2_zero]

/-- The rounding lemma for `addFiniteDyadic` with ordered operands. -/
theorem addBody_near (fmt : FpFormat) (hF : FmtOk fmt) (s1 : Bool) (m1 : Nat) (e1 : Int) (s2 : Bool)
    (m2 : Nat) (e2 : Int) (he : e2 ≤ e1) (h10 : m1 ≠ 0) (h2l : m2 < 2 ^ (2 * fmt.fracBits + 2))
    (X : Rat) (hX : X = sgnR s1 * (m1 : Rat) * p2 e1 + sgnR s2 * (m2 : Rat) * p2 e2)
    (hmax : X.abs ≤ maxFin fmt) :
    ∃ r, fpVal fmt (BitVec.ofNat fmt.width (addBody fmt s1 m1 e1 s2 m2 e2).1) = some r ∧
      (r - X).abs ≤ uR fmt * X.abs + etaR fmt := by
  unfold addBody
  dsimp only
  generalize hD : (e1 - e2).toNat = D
  have hDI : (D : Int) = e1 - e2 := by omega
  have hsg2 : s1 ≠ s2 → sgnR s2 = -sgnR s1 := by
    intro h; cases s1 <;> cases s2 <;> simp_all [sgnR] <;> grind
  by_cases hd : D ≤ 2 * fmt.fracBits + 6
  · simp only [hd, ↓reduceIte, Nat.shiftLeft_eq]
    have hp : p2 e1 = ((2 ^ D : Nat) : Rat) * p2 e2 := by
      rw [p2_natR, ← p2_add]; congr 1; omega
    by_cases hs : s1 = s2
    · subst hs
      simp only [beq_self_eq_true, ↓reduceIte]
      apply roundDyadic_near' fmt hF _ _ _ false 0 Rat.le_refl (by decide) (fun _ => rfl) (by simp) _ _ hmax
      rw [hX, hp]; push_cast; grind
    · have hb : (s1 == s2) = false := by simp [hs]
      simp only [hb, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      have hy := hsg2 hs
      by_cases heq : m1 * 2 ^ D = m2
      · simp only [heq, beq_self_eq_true, ↓reduceIte]
        refine ⟨0, fpVal_zero fmt hF _, ?_⟩
        have : X = 0 := by
          rw [hX, hp, hy]
          have : ((m1 : Rat) * ((2 ^ D : Nat) : Rat)) = (m2 : Rat) := by rw [← heq]; push_cast; rfl
          grind
        rw [this]; exact near_zero fmt
      · have hb2 : (m1 * 2 ^ D == m2) = false := by simp [heq]
        simp only [hb2, Bool.false_eq_true, ↓reduceIte]
        by_cases hgt : m1 * 2 ^ D > m2
        · simp only [hgt, ↓reduceIte]
          apply roundDyadic_near' fmt hF _ _ _ false 0 Rat.le_refl (by decide) (fun _ => rfl) (by simp) _ _ hmax
          rw [hX, hp, hy, natSubR (by omega)]; push_cast; grind
        · simp only [hgt, ↓reduceIte]
          apply roundDyadic_near' fmt hF _ _ _ false 0 Rat.le_refl (by decide) (fun _ => rfl) (by simp) _ _ hmax
          rw [hX, hp, hy, natSubR (by omega)]
          have : sgnR s1 * sgnR s1 = 1 := sgnR_mul_self s1
          push_cast; grind
  · simp only [hd, ↓reduceIte]
    generalize hr : D - (2 * fmt.fracBits + 6) = r
    have hr1 : 1 ≤ r := by omega
    have h256 : 2 ^ (2 * fmt.fracBits + 2) ≤ 2 ^ 256 :=
      Nat.pow_le_pow_right (by decide) (by have := hF.fracLe; omega)
    have hsh : (if r > 256 then 0 else m2 >>> r) = m2 / 2 ^ r := by
      split
      · have : 2 ^ 256 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
        exact (Nat.div_eq_of_lt (by omega)).symm
      · rw [Nat.shiftRight_eq_div_pow]
    have hst : (if r > 256 then (m2 != 0) else (m2 &&& ((1 <<< r) - 1)) != 0) = (m2 % 2 ^ r != 0) := by
      split
      · have : 2 ^ 256 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
    simp only [hsh, hst]
    simp only [Nat.shiftLeft_eq]
    generalize hM : 2 * fmt.fracBits + 6 = M at hr
    have hMf : fmt.fracBits + 2 ≤ M := by omega
    generalize hq2 : m2 / 2 ^ r = q2
    generalize hrem : m2 % 2 ^ r = rem
    have hm2 : q2 * 2 ^ r + rem = m2 := by rw [← hq2, ← hrem, Nat.mul_comm]; exact Nat.div_add_mod m2 _
    have hremlt : rem < 2 ^ r := by rw [← hrem]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    -- the far operand in units of the result's alignment
    have hq2l : q2 < 2 ^ (2 * fmt.fracBits + 1) := by
      rw [← hq2]; apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr
      have : 2 ^ (2 * fmt.fracBits + 2) ≤ 2 ^ (2 * fmt.fracBits + 1) * 2 ^ r := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hm1M : 2 ^ M ≤ m1 * 2 ^ M := Nat.le_mul_of_pos_left _ (by omega)
    have hMbig : 2 ^ (2 * fmt.fracBits + 1) * 2 ≤ 2 ^ M := by
      rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
    generalize hδd : (rem : Rat) * p2 (-(r : Int)) = δ
    have hδ0 : 0 ≤ δ := by
      rw [← hδd]; exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (p2_pos _))
    have hδ1 : δ < 1 := by
      rw [← hδd, ← p2_neg_mul r]
      apply Rat.mul_lt_mul_of_pos_right _ (p2_pos _)
      exact_mod_cast hremlt
    have hδz : rem = 0 → δ = 0 := by intro h; rw [← hδd, h]; simp
    have hδp : rem ≠ 0 → 0 < δ := by
      intro h; rw [← hδd]
      exact Rat.mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h) (p2_pos _)
    have hp1 : p2 e1 = ((2 ^ M : Nat) : Rat) * p2 (e1 - Int.ofNat M) := by
      rw [p2_natR, ← p2_add]; congr 1; simp; omega
    have hp2 : (m2 : Rat) * p2 e2 = ((q2 : Rat) + δ) * p2 (e1 - Int.ofNat M) := by
      rw [← hm2, ← hδd]
      have e : e2 = (e1 - Int.ofNat M) + (-(r : Int)) := by simp; omega
      rw [e, p2_add]
      have := p2_neg_mul r
      push_cast
      have e3 : ((q2 : Rat) * (2 : Rat) ^ r + (rem : Rat)) * (p2 (e1 - Int.ofNat M) * p2 (-(r : Int))) =
          ((q2 : Rat) * (((2 ^ r : Nat) : Rat) * p2 (-(r : Int))) + (rem : Rat) * p2 (-(r : Int))) *
            p2 (e1 - Int.ofNat M) := by push_cast; grind
      rw [e3, this]; grind
    by_cases hs : s1 = s2
    · subst hs
      simp only [beq_self_eq_true, ↓reduceIte]
      apply roundDyadic_near' fmt hF _ _ _ _ δ hδ0 hδ1 (by intro h; simp at h; exact hδz h)
        (fun _ => Nat.le_trans hMf (Nat.le_trans (Nat.le_succ M) (rdBits_ge (by omega)))) _ _ hmax
      rw [hX, Rat.mul_assoc (sgnR s1) (m2 : Rat), hp2, hp1]; push_cast; grind
    · have hb : (s1 == s2) = false := by simp [hs]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hy := hsg2 hs
      by_cases hz : rem = 0
      · have hz' : (rem != 0) = false := by simp [hz]
        have hne : (m1 * 2 ^ M == q2) = false := by simp; omega
        have hgt : m1 * 2 ^ M > q2 := by omega
        simp only [hz', Bool.not_false, ↓reduceIte, hne, Bool.false_eq_true, hgt]
        apply roundDyadic_near' fmt hF _ _ _ false 0 Rat.le_refl (by decide) (fun _ => rfl) (by simp) _ _ hmax
        rw [hX, Rat.mul_assoc (sgnR s2) (m2 : Rat), hp2, hp1, hy, hδz hz, natSubR (by omega)]
        push_cast; grind
      · have hz' : (rem != 0) = true := by simp [hz]
        simp only [hz', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hd0 := hδp hz
        apply roundDyadic_near' fmt hF _ _ _ true (1 - δ) (by grind) (by grind) (by simp)
          (fun _ => by
            have h2M : 2 ^ M = 2 ^ (M - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
            have : 2 ^ (M - 1) ≤ m1 * 2 ^ M - q2 - 1 := by omega
            have := rdBits_ge this
            omega) _ _ hmax
        rw [hX, Rat.mul_assoc (sgnR s2) (m2 : Rat), hp2, hp1, hy, natSubR (by omega), natSubR (by omega)]
        push_cast; grind

/-! ## Addition, negation, subtraction -/

theorem fpAdd_near (fmt : FpFormat) (hF : FmtOk fmt) (a b : BitVec fmt.width) {x y : Rat}
    (ha : fpVal fmt a = some x) (hb : fpVal fmt b = some y) (hmax : (x + y).abs ≤ maxFin fmt) :
    ∃ r, fpVal fmt (fpAdd fmt .RNE a b).1 = some r ∧
      (r - (x + y)).abs ≤ uR fmt * (x + y).abs + etaR fmt := by
  unfold fpAdd
  rw [processNaNs2_none fmt a b ha hb]
  simp only
  have hle : 2 ^ (fmt.fracBits + 1) ≤ 2 ^ (2 * fmt.fracBits + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rcases fpVal_some fmt a ha with ⟨sA, eA, hA, hx, hsA, hlA, _⟩ | ⟨hA, hx⟩ <;>
    rcases fpVal_some fmt b hb with ⟨sB, eB, hB, hy, hsB, hlB, _⟩ | ⟨hB, hy⟩ <;>
    simp only [hA, hB]
  · rw [addFiniteDyadic_eq]
    split
    · exact addBody_near fmt hF _ _ _ _ _ _ (by omega) hsA (by omega) _ (by rw [hx, hy]) hmax
    · refine addBody_near fmt hF _ _ _ _ _ _ (by omega) hsB (by omega) _ (by rw [hx, hy]; grind) hmax
  · subst hy; rw [Rat.add_zero]; exact ⟨x, ha, near_exact fmt x⟩
  · subst hx; rw [Rat.zero_add]; exact ⟨y, hb, near_exact fmt y⟩
  · subst hx hy; exact ⟨0, fpVal_zero fmt hF _, by rw [Rat.add_zero]; exact near_zero fmt⟩

theorem unpackRaw_neg (fmt : FpFormat) (hF : FmtOk fmt) (x : BitVec fmt.width) :
    fmt.unpackRaw (fpNeg fmt x).toNat =
      (!(fmt.unpackRaw x.toNat).1, (fmt.unpackRaw x.toNat).2) := by
  have hk : 2 ^ (fmt.expBits + fmt.fracBits) < 2 ^ fmt.width := by
    unfold FpFormat.width; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hx := x.isLt
  have hW : 2 ^ fmt.width = 2 ^ (fmt.expBits + fmt.fracBits) * 2 := by
    unfold FpFormat.width; rw [← Nat.pow_succ]; congr 1; omega
  unfold fpNeg FpFormat.unpackRaw
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.one_shiftLeft, Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.and_one_is_mod, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos _)]
    have : x.toNat / 2 ^ (fmt.expBits + fmt.fracBits) < 2 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [Nat.mul_comm]; omega)
    generalize x.toNat / 2 ^ (fmt.expBits + fmt.fracBits) = t at this
    rcases (show t = 0 ∨ t = 1 by omega) with h | h <;> subst h <;> decide
  · rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow]
    have : 2 ^ (fmt.expBits + fmt.fracBits) / 2 ^ fmt.fracBits % 2 ^ fmt.expBits = 0 := by
      rw [Nat.pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mod_self]
    rw [this, Nat.xor_zero]
  · rw [Nat.xor_mod_two_pow]
    have : 2 ^ (fmt.expBits + fmt.fracBits) % 2 ^ fmt.fracBits = 0 := by
      rw [Nat.pow_add]; exact Nat.mul_mod_left _ _
    rw [this, Nat.xor_zero]

theorem fpVal_neg (fmt : FpFormat) (hF : FmtOk fmt) (x : BitVec fmt.width) :
    fpVal fmt (fpNeg fmt x) = (fpVal fmt x).map (fun v => -v) := by
  have h := unpackRaw_neg fmt hF x
  unfold fpVal FpFormat.unpackFp FpFormat.unpackFinite
  dsimp only
  rw [h]
  generalize fmt.unpackRaw x.toNat = r
  obtain ⟨sg, ex, fr⟩ := r
  simp only
  split
  · split <;> simp [valU]
  · split
    · simp [valU]
    · split <;> simp [valU, sgnR] <;> cases sg <;> simp <;> grind

theorem fpSub_near (fmt : FpFormat) (hF : FmtOk fmt) (a b : BitVec fmt.width) {x y : Rat}
    (ha : fpVal fmt a = some x) (hb : fpVal fmt b = some y) (hmax : (x - y).abs ≤ maxFin fmt) :
    ∃ r, fpVal fmt (fpSub fmt .RNE a b).1 = some r ∧
      (r - (x - y)).abs ≤ uR fmt * (x - y).abs + etaR fmt := by
  unfold fpSub
  rw [processNaNs2_none fmt a b ha hb]
  have hb' : fpVal fmt (fpNeg fmt b) = some (-y) := by rw [fpVal_neg fmt hF, hb]; rfl
  have e : x - y = x + -y := by grind
  rw [e] at hmax ⊢
  exact fpAdd_near fmt hF a _ ha hb' hmax

/-! ## Division -/

theorem fpDiv_near (fmt : FpFormat) (hF : FmtOk fmt) (a b : BitVec fmt.width) {x y : Rat}
    (ha : fpVal fmt a = some x) (hb : fpVal fmt b = some y) (hy : y ≠ 0)
    (hmax : (x / y).abs ≤ maxFin fmt) :
    ∃ r, fpVal fmt (fpDiv fmt .RNE a b).1 = some r ∧
      (r - x / y).abs ≤ uR fmt * (x / y).abs + etaR fmt := by
  unfold fpDiv
  rw [processNaNs2_none fmt a b ha hb]
  simp only
  rcases fpVal_some fmt b hb with ⟨sB, eB, hB, hyv, hsB, hsB', _⟩ | ⟨hB, hyv⟩
  · rcases fpVal_some fmt a ha with ⟨sA, eA, hA, hxv, hsA, hsA', _⟩ | ⟨hA, hxv⟩
    · simp only [hA, hB]
      generalize hsh : 2 * fmt.fracBits + 4 = sh
      have hsB0 : 0 < sB := Nat.pos_of_ne_zero hsB
      have hdm := Nat.div_add_mod (sA <<< sh) sB
      have hrem := Nat.mod_lt (sA <<< sh) hsB0
      generalize hq : sA <<< sh / sB = q at hdm
      generalize hr : sA <<< sh % sB = rem at hdm hrem
      have hnum : sA <<< sh = sA * 2 ^ sh := Nat.shiftLeft_eq _ _
      have hBr : (0 : Rat) < (sB : Rat) := by exact_mod_cast hsB0
      have hBne : (sB : Rat) ≠ 0 := by grind
      -- the quotient's fraction
      refine roundDyadic_near' fmt hF _ q _ _ ((rem : Rat) / sB) ?_ ?_ ?_ ?_ _ ?_ hmax
      · rw [Rat.div_def]
        exact Rat.mul_nonneg (by exact_mod_cast Nat.zero_le _) (Rat.le_of_lt (Rat.inv_pos.2 hBr))
      · rw [Rat.div_lt_iff hBr, Rat.one_mul]; exact_mod_cast hrem
      · intro h
        have h' : rem = 0 := by simpa using h
        rw [h']; simp [Rat.div_def]
      · intro _
        -- `q ≥ 2^(f+1)`: `sA ≥ 1`, `sB < 2^(f+1)`
        apply rdBits_ge
        rw [← hq, Nat.le_div_iff_mul_le hsB0, hnum]
        have h1 : 2 ^ (fmt.fracBits + 1) * sB ≤ 2 ^ (fmt.fracBits + 1) * 2 ^ (fmt.fracBits + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hsB')
        have h2 : 2 ^ (fmt.fracBits + 1) * 2 ^ (fmt.fracBits + 1) ≤ 2 ^ sh := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2 ^ sh ≤ sA * 2 ^ sh := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hsA)
        omega
      · -- the value: `x / y = ±(q + rem/sB)·2^(eA − eB − sh)`
        have hqr : ((q : Rat) + (rem : Rat) / sB) * (sB : Rat) = (sA : Rat) * ((2 ^ sh : Nat) : Rat) := by
          rw [Rat.add_mul, Rat.div_mul_cancel hBne]
          have : ((q * sB + rem : Nat) : Rat) = ((sA * 2 ^ sh : Nat) : Rat) := by
            rw [← hnum, ← hdm, Nat.mul_comm]
          push_cast at this; grind
        have hp : p2 (eA - eB - (sh : Int)) * p2 eB * ((2 ^ sh : Nat) : Rat) = p2 eA := by
          rw [← p2_nat, ← p2_add, ← p2_add]; congr 1; omega
        rw [hxv, hyv]
        have hpB := p2_pos eB
        have hy' : sgnR b.msb * (sB : Rat) * p2 eB ≠ 0 := by rw [← hyv]; exact hy
        apply Eq.symm
        refine (Eq.trans ?_ (Rat.mul_div_cancel hy')).symm
        congr 1
        cases a.msb <;> cases b.msb <;> simp [sgnR] <;> grind
    · simp only [hA, hB]
      refine ⟨0, fpVal_zero fmt hF _, ?_⟩
      subst hxv
      rw [Rat.div_def, Rat.zero_mul]
      exact near_zero fmt
  · exact absurd hyv hy

/-! ## Square root -/

theorem natSqrtBits_spec (n : Nat) : ∀ (k acc : Nat), acc * acc ≤ n →
    n < (acc + 2 ^ k) * (acc + 2 ^ k) →
    natSqrtBits n k acc * natSqrtBits n k acc ≤ n ∧
      n < (natSqrtBits n k acc + 1) * (natSqrtBits n k acc + 1)
  | 0, acc, h1, h2 => by simp only [natSqrtBits]; simpa using ⟨h1, h2⟩
  | k + 1, acc, h1, h2 => by
    simp only [natSqrtBits, Nat.one_shiftLeft]
    have e : acc + 2 ^ (k + 1) = acc + 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    split
    · rename_i hc
      exact natSqrtBits_spec n k _ hc (by rw [← e]; exact h2)
    · rename_i hc
      exact natSqrtBits_spec n k _ h1 (by omega)

theorem natSqrt_spec (n : Nat) : natSqrt n * natSqrt n ≤ n ∧ n < (natSqrt n + 1) * (natSqrt n + 1) := by
  unfold natSqrt
  split
  · rename_i h; simp at h; subst h; decide
  · rename_i h
    have hn : n ≠ 0 := by simpa using h
    apply natSqrtBits_spec n _ 0 (by simp)
    rw [Nat.zero_add, ← Nat.pow_add]
    have := Nat.lt_log2_self (n := n)
    calc n < 2 ^ (Nat.log2 n + 1) := this
      _ ≤ 2 ^ (Nat.log2 n / 2 + 1 + (Nat.log2 n / 2 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)

theorem le_of_sq_le {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  apply Decidable.byContradiction; intro hn
  have hlt : b < a := Rat.not_le.1 hn
  have h1 : b * b ≤ b * a := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt) hb
  have h2 : b * a < a * a := Rat.mul_lt_mul_of_pos_right hlt (by grind)
  grind

/-- The rounded square root of `rad · 4^E` (`q = ⌊√rad⌋`, `rad ≥ 2^(2f+7)`), in squares: the
    rounding is that of a `w` with `(w − h)² ≤ x ≤ (w + h)²`, `h ≤ u·w/8`. -/
theorem sqrt_core (fmt : FpFormat) (hF : FmtOk fmt) (rad : Nat) (E : Int) {x B : Rat}
    (hrad : 2 ^ (2 * fmt.fracBits + 7) ≤ rad) (hxv : x = (rad : Rat) * (p2 E * p2 E))
    (hB0 : 0 ≤ B) (hB : x ≤ B * B) (hBm : 2 * B ≤ maxFin fmt) :
    ∃ r, fpVal fmt (BitVec.ofNat fmt.width (roundDyadic fmt .RNE false (natSqrt rad) E
        (rad - natSqrt rad * natSqrt rad != 0)).1) = some r ∧
      ∃ w h : Rat, 0 ≤ h ∧ 8 * h ≤ uR fmt * w ∧ 0 ≤ w - h ∧ (w - h) * (w - h) ≤ x ∧
        x ≤ (w + h) * (w + h) ∧ (r - w).abs ≤ uR fmt * w + etaR fmt := by
  obtain ⟨hq1, hq2⟩ := natSqrt_spec rad
  generalize natSqrt rad = q at hq1 hq2
  have hpE := p2_pos E
  have hq0 : (0 : Rat) ≤ q := by exact_mod_cast Nat.zero_le _
  -- `q ≥ 2^(f+3)`
  have hqb : 2 ^ (fmt.fracBits + 3) ≤ q := by
    apply Decidable.byContradiction; intro hn
    have h1 : q + 1 ≤ 2 ^ (fmt.fracBits + 3) := by omega
    have h2 := Nat.mul_le_mul h1 h1
    rw [← Nat.pow_add, show fmt.fracBits + 3 + (fmt.fracBits + 3) = 2 * fmt.fracBits + 6 by omega] at h2
    have h3 : 2 ^ (2 * fmt.fracBits + 6) < 2 ^ (2 * fmt.fracBits + 7) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hqR : p2 ((fmt.fracBits : Int) + 3) ≤ (q : Rat) := by
    rw [show ((fmt.fracBits : Int) + 3) = ((fmt.fracBits + 3 : Nat) : Int) by omega, p2_nat]
    exact_mod_cast hqb
  -- `u · q · p2 E ≥ 4 · p2 E`
  have hu4 : uR fmt * p2 ((fmt.fracBits : Int) + 3) = 4 := by
    unfold uR; rw [← p2_add, show -((fmt.fracBits : Int) + 1) + ((fmt.fracBits : Int) + 3) = 2 by omega]
    rw [show (2 : Int) = 1 + 1 by rfl, p2_add, p2_one]; grind
  have hu0 : 0 ≤ uR fmt := Rat.le_of_lt (p2_pos _)
  have huq : 4 * p2 E ≤ uR fmt * ((q : Rat) * p2 E) := by
    rw [← hu4, ← Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hqR hu0) (Rat.le_of_lt hpE)
  -- `q · p2 E ≤ B`
  have hsq : ((q : Rat) * p2 E) * ((q : Rat) * p2 E) ≤ x := by
    rw [hxv, show ((q : Rat) * p2 E) * ((q : Rat) * p2 E) = ((q * q : Nat) : Rat) * (p2 E * p2 E) by
      push_cast; grind]
    exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hq1) (Rat.le_of_lt (Rat.mul_pos hpE hpE))
  have hqB : (q : Rat) * p2 E ≤ B :=
    le_of_sq_le (Rat.mul_nonneg hq0 (Rat.le_of_lt hpE)) hB0 (Rat.le_trans hsq hB)
  have hup : x ≤ (((q : Rat) + 1) * p2 E) * (((q : Rat) + 1) * p2 E) := by
    rw [hxv, show (((q : Rat) + 1) * p2 E) * (((q : Rat) + 1) * p2 E) =
      (((q + 1) * (q + 1) : Nat) : Rat) * (p2 E * p2 E) by push_cast; grind]
    exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt hq2)
      (Rat.le_of_lt (Rat.mul_pos hpE hpE))
  have hq1R : (1 : Rat) ≤ q := by
    have : 1 ≤ q := Nat.le_trans (Nat.one_le_two_pow) hqb
    exact_mod_cast this
  have hpq : p2 E ≤ (q : Rat) * p2 E := by
    have := Rat.mul_le_mul_of_nonneg_right hq1R (Rat.le_of_lt hpE); rwa [Rat.one_mul] at this
  by_cases hex : rad - q * q = 0
  · have hst : (rad - q * q != 0) = false := by simp [hex]
    rw [hst]
    have hxq : x = ((q : Rat) * p2 E) * ((q : Rat) * p2 E) := by
      have : rad = q * q := by omega
      rw [hxv, this]; push_cast; grind
    obtain ⟨r, hr, he⟩ := roundDyadic_near' fmt hF false q E false 0 Rat.le_refl (by decide)
      (fun _ => rfl) (fun h => by cases h) ((q : Rat) * p2 E)
      (by rw [show sgnR false = 1 from rfl, Rat.one_mul, Rat.add_zero]) (by rw [abs_of_nonneg (Rat.mul_nonneg hq0 (Rat.le_of_lt hpE))]; grind)
    clear hst
    refine ⟨r, hr, (q : Rat) * p2 E, 0, Rat.le_refl, ?_, ?_, ?_, ?_, ?_⟩
    · have := Rat.mul_nonneg hu0 (Rat.mul_nonneg hq0 (Rat.le_of_lt hpE)); grind
    · have := Rat.mul_nonneg hq0 (Rat.le_of_lt hpE); grind
    · rw [hxq]; grind
    · rw [hxq]; grind
    · rwa [abs_of_nonneg (Rat.mul_nonneg hq0 (Rat.le_of_lt hpE))] at he
  · have hst : (rad - q * q != 0) = true := by simp [hex]
    rw [hst]
    have hw0 : 0 ≤ ((q : Rat) + 1 / 2) * p2 E :=
      Rat.mul_nonneg (by grind) (Rat.le_of_lt hpE)
    have hbits : fmt.fracBits + 2 ≤ rdBits q := by
      have h1 : 2 ^ (fmt.fracBits + 1) ≤ 2 ^ (fmt.fracBits + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      exact rdBits_ge (Nat.le_trans h1 hqb)
    have hwm : (((q : Rat) + 1 / 2) * p2 E).abs ≤ maxFin fmt := by
      rw [abs_of_nonneg hw0]
      have : ((q : Rat) + 1 / 2) * p2 E = (q : Rat) * p2 E + p2 E / 2 := by grind
      grind
    obtain ⟨r, hr, he⟩ := roundDyadic_near' fmt hF false q E true (1 / 2) (by grind) (by grind)
      (fun h => by cases h) (fun _ => hbits) (((q : Rat) + 1 / 2) * p2 E) (by simp [sgnR]) hwm
    refine ⟨r, hr, ((q : Rat) + 1 / 2) * p2 E, p2 E / 2, by grind, ?_, ?_, ?_, ?_, ?_⟩
    · have : uR fmt * (((q : Rat) + 1 / 2) * p2 E) =
          uR fmt * ((q : Rat) * p2 E) + uR fmt * (p2 E / 2) := by grind
      have := Rat.mul_nonneg hu0 (show 0 ≤ p2 E / 2 by grind)
      grind
    · grind
    · rw [show ((q : Rat) + 1 / 2) * p2 E - p2 E / 2 = (q : Rat) * p2 E by grind]; exact hsq
    · rw [show ((q : Rat) + 1 / 2) * p2 E + p2 E / 2 = ((q : Rat) + 1) * p2 E by grind]; exact hup
    · rwa [abs_of_nonneg hw0] at he

theorem fpSqrt_near (fmt : FpFormat) (hF : FmtOk fmt) (a : BitVec fmt.width) {x B : Rat}
    (ha : fpVal fmt a = some x) (hx : 0 ≤ x) (hB0 : 0 ≤ B) (hB : x ≤ B * B)
    (hBm : 2 * B ≤ maxFin fmt) :
    ∃ r, fpVal fmt (fpSqrt fmt .RNE a).1 = some r ∧
      ∃ w h : Rat, 0 ≤ h ∧ 8 * h ≤ uR fmt * w ∧ 0 ≤ w - h ∧ (w - h) * (w - h) ≤ x ∧
        x ≤ (w + h) * (w + h) ∧ (r - w).abs ≤ uR fmt * w + etaR fmt := by
  unfold fpSqrt
  rcases fpVal_some fmt a ha with ⟨sig, e, hA, hxv, hs, -, -⟩ | ⟨hA, hxv⟩
  · have hmsb : a.msb = false := by
      cases hm : a.msb
      · rfl
      · exfalso; rw [hm] at hxv
        have : (0 : Rat) < (sig : Rat) * p2 e :=
          Rat.mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hs) (p2_pos e)
        simp [sgnR] at hxv; grind
    rw [hmsb] at hA hxv
    rw [hA]
    dsimp only
    generalize hbs : (if sig.log2 + 1 < 2 * (fmt.fracBits + 3) + 2 then
      2 * (fmt.fracBits + 3) + 2 - (sig.log2 + 1) else 0) = bs
    generalize hsh : (if ((e - Int.ofNat bs) % 2 == 0) = true then bs else bs + 1) = sh
    have hev : (e - Int.ofNat sh) % 2 = 0 := by
      rw [← hsh]; split
      · rename_i h; simpa using h
      · rename_i h; simp only [beq_iff_eq] at h; simp only [Int.ofNat_eq_natCast] at h ⊢; push_cast; omega
    have hsig : 2 ^ sig.log2 ≤ sig := Nat.log2_self_le hs
    have hshl : sig <<< sh = sig * 2 ^ sh := Nat.shiftLeft_eq _ _
    refine sqrt_core fmt hF (sig <<< sh) ((e - Int.ofNat sh) / 2) ?_ ?_ hB0 hB hBm
    · rw [hshl]
      have hsb : 2 * fmt.fracBits + 7 ≤ sig.log2 + sh := by
        rw [← hsh, ← hbs]; split <;> split <;> omega
      calc 2 ^ (2 * fmt.fracBits + 7) ≤ 2 ^ (sig.log2 + sh) := Nat.pow_le_pow_right (by decide) hsb
        _ = 2 ^ sig.log2 * 2 ^ sh := Nat.pow_add _ _ _
        _ ≤ sig * 2 ^ sh := Nat.mul_le_mul_right _ hsig
    · rw [hxv, hshl, ← p2_add]
      have : (e - Int.ofNat sh) / 2 + (e - Int.ofNat sh) / 2 = e - Int.ofNat sh := by
        simp only [Int.ofNat_eq_natCast] at hev ⊢; omega
      rw [this]; push_cast
      rw [p2_natPow, show sgnR false = 1 from rfl, Rat.one_mul, Rat.mul_assoc, ← p2_add]
      congr 2; simp only [Int.ofNat_eq_natCast]; omega
  · rw [hA]
    dsimp only
    refine ⟨0, by rw [ha, hxv], 0, 0, Rat.le_refl, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (rw [hxv]; grind) | grind | exact near_zero fmt

/-! ## Conversion between formats -/

theorem fpConvert_near (src dst : FpFormat) (hD : FmtOk dst) (x : BitVec src.width) {v : Rat}
    (hx : fpVal src x = some v) (hmax : v.abs ≤ maxFin dst) :
    ∃ r, fpVal dst (fpConvert src dst .RNE x).1 = some r ∧
      (r - v).abs ≤ uR dst * v.abs + etaR dst := by
  unfold fpConvert
  have hs := unpackRaw_sign src x
  rcases hR : src.unpackRaw x.toNat with ⟨sg, ex, fr⟩
  rw [hR] at hs
  dsimp only at hs ⊢
  subst hs
  rcases fpVal_some src x hx with ⟨sig, e, hA, hv, -, -, -⟩ | ⟨hA, hv⟩
  · rw [hA]
    dsimp only
    exact roundDyadic_near' dst hD x.msb sig e false 0 Rat.le_refl (by decide) (fun _ => rfl)
      (fun h => by cases h) v (by rw [hv, Rat.add_zero, Rat.mul_assoc]) hmax
  · rw [hA]
    dsimp only
    refine ⟨0, fpVal_zero dst hD _, ?_⟩
    subst hv; exact near_zero dst

/-! ## The bit-level class tests on finite operands -/

theorem unpackRaw_spec (fmt : FpFormat) (raw : Nat) :
    fmt.unpackRaw raw = ((raw / 2 ^ (fmt.expBits + fmt.fracBits)) % 2 != 0,
      (raw / 2 ^ fmt.fracBits) % 2 ^ fmt.expBits, raw % 2 ^ fmt.fracBits) := by
  simp only [FpFormat.unpackRaw, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

theorem fpAbs_toNat (fmt : FpFormat) (x : BitVec fmt.width) :
    (fpAbs fmt x).toNat = 2 ^ fmt.fracBits * ((x.toNat / 2 ^ fmt.fracBits) % 2 ^ fmt.expBits) +
      x.toNat % 2 ^ fmt.fracBits := by
  have hk : 2 ^ (fmt.expBits + fmt.fracBits) - 1 < 2 ^ fmt.width := by
    have : 2 ^ (fmt.expBits + fmt.fracBits) < 2 ^ fmt.width := by
      unfold FpFormat.width; exact Nat.pow_lt_pow_right (by decide) (by omega)
    have := Nat.two_pow_pos (fmt.expBits + fmt.fracBits)
    omega
  unfold fpAbs
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.one_shiftLeft, Nat.mod_eq_of_lt hk,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.pow_add, Nat.mul_comm (2 ^ fmt.expBits), Nat.mod_mul]; omega

theorem unpackRaw_abs (fmt : FpFormat) (x : BitVec fmt.width) :
    fmt.unpackRaw (fpAbs fmt x).toNat = (false, (fmt.unpackRaw x.toNat).2) := by
  rw [unpackRaw_spec, unpackRaw_spec, fpAbs_toNat]
  have hF := Nat.two_pow_pos fmt.fracBits
  have hE := Nat.two_pow_pos fmt.expBits
  generalize hq : (x.toNat / 2 ^ fmt.fracBits) % 2 ^ fmt.expBits = q
  generalize hr : x.toNat % 2 ^ fmt.fracBits = r
  have hq' : q < 2 ^ fmt.expBits := hq ▸ Nat.mod_lt _ hE
  have hr' : r < 2 ^ fmt.fracBits := hr ▸ Nat.mod_lt _ hF
  have hd : (2 ^ fmt.fracBits * q + r) / 2 ^ fmt.fracBits = q := by
    rw [Nat.mul_add_div hF, Nat.div_eq_of_lt hr', Nat.add_zero]
  have hm : (2 ^ fmt.fracBits * q + r) % 2 ^ fmt.fracBits = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
  have hlt : 2 ^ fmt.fracBits * q + r < 2 ^ (fmt.expBits + fmt.fracBits) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ fmt.expBits)]
    have : 2 ^ fmt.fracBits * (q + 1) ≤ 2 ^ fmt.fracBits * 2 ^ fmt.expBits :=
      Nat.mul_le_mul_left _ hq'
    rw [Nat.mul_add] at this; omega
  rw [Nat.div_eq_of_lt hlt, hd, hm, Nat.mod_eq_of_lt hq']
  rfl

theorem sgnR_nat_abs (s : Bool) (n : Nat) (e : Int) :
    (sgnR s * (n : Rat) * p2 e).abs = sgnR false * (n : Rat) * p2 e := by
  have h0 : 0 ≤ (n : Rat) * p2 e :=
    Rat.mul_nonneg (by exact_mod_cast Nat.zero_le n) (Rat.le_of_lt (p2_pos e))
  have e1 : sgnR false * (n : Rat) * p2 e = (n : Rat) * p2 e := by simp [sgnR]
  rw [e1]
  cases s
  · rw [e1]; exact abs_of_nonneg h0
  · have e2 : sgnR true * (n : Rat) * p2 e = -((n : Rat) * p2 e) := by simp [sgnR]; grind
    rw [e2, abs_neg']; exact abs_of_nonneg h0

theorem fpVal_abs (fmt : FpFormat) (x : BitVec fmt.width) :
    fpVal fmt (fpAbs fmt x) = (fpVal fmt x).map Rat.abs := by
  have h := unpackRaw_abs fmt x
  unfold fpVal FpFormat.unpackFp FpFormat.unpackFinite
  dsimp only
  rw [h]
  generalize fmt.unpackRaw x.toNat = r
  obtain ⟨sg, ex, fr⟩ := r
  simp only
  split
  · split <;> simp [valU]
  · split
    · simp [valU]
    · split <;> simp only [valU, Option.map_some, Option.some.injEq] <;> rw [sgnR_nat_abs]

/-- `unpackFp` from the raw fields. -/
theorem unpackFp_raw (fmt : FpFormat) (x : BitVec fmt.width) {sg : Bool} {ex fr : Nat}
    (hr : fmt.unpackRaw x.toNat = (sg, ex, fr)) :
    fmt.unpackFp x =
      if ex = fmt.maxExp then (if fr = 0 then .inf sg else .nan (((fr >>> (fmt.fracBits - 1)) &&& 1) == 0))
      else if ex = 0 ∧ fr = 0 then .zero sg
      else if ex = 0 then .finite sg fr fmt.minExp2
      else .finite sg ((1 <<< fmt.fracBits) ||| fr) (Int.ofNat ex - fmt.bias - Int.ofNat fmt.fracBits) := by
  unfold FpFormat.unpackFp FpFormat.unpackFinite
  dsimp only
  rw [hr]
  dsimp only
  by_cases h1 : ex = fmt.maxExp
  · simp only [h1, beq_self_eq_true, ↓reduceIte]
    by_cases h2 : fr = 0 <;> simp [h2]
  · have : (ex == fmt.maxExp) = false := by simp [h1]
    simp only [this, h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ex = 0 <;> by_cases h3 : fr = 0 <;> simp [h2, h3]

/-- On a finite operand (a number or a zero): the raw exponent is below the maximum. -/
theorem raw_exp_lt (fmt : FpFormat) (x : BitVec fmt.width) {v : Rat} (h : fpVal fmt x = some v) :
    (x.toNat / 2 ^ fmt.fracBits) % 2 ^ fmt.expBits < fmt.maxExp := by
  have hm := maxExp_eq fmt
  have hE := Nat.mod_lt (x.toNat / 2 ^ fmt.fracBits) (Nat.two_pow_pos fmt.expBits)
  rcases Nat.lt_or_ge ((x.toNat / 2 ^ fmt.fracBits) % 2 ^ fmt.expBits) fmt.maxExp with h' | h'
  · exact h'
  · exfalso
    have he : (x.toNat / 2 ^ fmt.fracBits) % 2 ^ fmt.expBits = fmt.maxExp := by omega
    unfold fpVal at h
    rw [unpackFp_raw fmt x (unpackRaw_spec fmt x.toNat), if_pos he] at h
    split at h <;> simp [valU] at h

theorem maxExp_shift_lt (fmt : FpFormat) : fmt.maxExp <<< fmt.fracBits < 2 ^ fmt.width := by
  rw [Nat.shiftLeft_eq, maxExp_eq]; unfold FpFormat.width
  have : (2 ^ fmt.expBits - 1) * 2 ^ fmt.fracBits < 2 ^ fmt.expBits * 2 ^ fmt.fracBits :=
    Nat.mul_lt_mul_of_pos_right (by have := Nat.two_pow_pos fmt.expBits; omega) (Nat.two_pow_pos _)
  rw [← Nat.pow_add] at this
  have := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show fmt.expBits + fmt.fracBits ≤ 1 + fmt.expBits + fmt.fracBits by omega)
  omega

theorem abs_lt_max (fmt : FpFormat) (x : BitVec fmt.width) {v : Rat} (h : fpVal fmt x = some v) :
    (fpAbs fmt x).toNat < fmt.maxExp * 2 ^ fmt.fracBits := by
  have h1 := raw_exp_lt fmt x h
  have h2 := Nat.mod_lt x.toNat (Nat.two_pow_pos fmt.fracBits)
  rw [fpAbs_toNat]
  generalize (x.toNat / 2 ^ fmt.fracBits) % 2 ^ fmt.expBits = ex at h1
  generalize x.toNat % 2 ^ fmt.fracBits = fr at h2
  have := Nat.mul_le_mul_left (2 ^ fmt.fracBits) (show ex + 1 ≤ fmt.maxExp by omega)
  rw [Nat.mul_add, Nat.mul_comm (2 ^ fmt.fracBits) fmt.maxExp] at this
  omega

theorem fpIsNaN_false (fmt : FpFormat) (x : BitVec fmt.width) {v : Rat} (h : fpVal fmt x = some v) :
    fpIsNaN fmt x = false := by
  have := abs_lt_max fmt x h
  unfold fpIsNaN
  simp only [gt_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (maxExp_shift_lt fmt),
    decide_eq_false_iff_not, Nat.not_lt]
  rw [Nat.shiftLeft_eq]; omega

theorem fpIsInf_false (fmt : FpFormat) (x : BitVec fmt.width) {v : Rat} (h : fpVal fmt x = some v) :
    fpIsInf fmt x = false := by
  have := abs_lt_max fmt x h
  unfold fpIsInf
  simp only [beq_eq_false_iff_ne, ne_eq, BitVec.toNat_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (maxExp_shift_lt fmt)]
  rw [Nat.shiftLeft_eq]; omega

theorem fpIsSignalingNaN_false (fmt : FpFormat) (x : BitVec fmt.width) {v : Rat}
    (h : fpVal fmt x = some v) : fpIsSignalingNaN fmt x = false := by
  unfold fpIsSignalingNaN; rw [fpIsNaN_false fmt x h]; rfl

theorem fpIsZero_iff (fmt : FpFormat) (x : BitVec fmt.width) {v : Rat} (h : fpVal fmt x = some v) :
    fpIsZero fmt x = true ↔ fmt.unpackFp x = .zero x.msb := by
  have h1 := raw_exp_lt fmt x h
  have hs := unpackRaw_sign fmt x
  rw [unpackRaw_spec] at hs
  unfold fpIsZero
  simp only [beq_iff_eq, BitVec.toNat_eq, fpAbs_toNat, BitVec.toNat_ofNat, Nat.zero_mod]
  rw [unpackFp_raw fmt x (unpackRaw_spec fmt x.toNat), if_neg (by omega)]
  simp only at hs
  rw [hs]
  generalize (x.toNat / 2 ^ fmt.fracBits) % 2 ^ fmt.expBits = ex at h1
  generalize x.toNat % 2 ^ fmt.fracBits = fr
  have hp := Nat.two_pow_pos fmt.fracBits
  constructor
  · intro hz
    have hex : ex = 0 := by
      rcases Nat.eq_zero_or_pos ex with h | h
      · exact h
      · have := Nat.mul_le_mul_left (2 ^ fmt.fracBits) h; omega
    have hfr : fr = 0 := by omega
    simp [hex, hfr]
  · intro hz
    by_cases h0 : ex = 0 ∧ fr = 0
    · rw [h0.1, h0.2]; simp
    · rw [if_neg h0] at hz; split at hz <;> cases hz

theorem unpackFinite_of (fmt : FpFormat) (x : BitVec fmt.width) {s : Bool} {sig : Nat} {e : Int}
    (h : fmt.unpackFp x = .finite s sig e) : fmt.unpackFinite x.toNat = (s, sig, e) := by
  have hr := unpackRaw_spec fmt x.toNat
  rw [unpackFp_raw fmt x hr] at h
  unfold FpFormat.unpackFinite
  rw [hr]
  dsimp only
  split at h
  · split at h <;> cases h
  · split at h
    · cases h
    · split at h
      · cases h; simp_all
      · cases h; simp_all

/-! ## Fused multiply-add -/

theorem sgnR_bne (a b : Bool) : sgnR (a != b) = sgnR a * sgnR b := by
  cases a <;> cases b <;> simp [sgnR] <;> grind

theorem fpFma_near (fmt : FpFormat) (hF : FmtOk fmt) (c a b : BitVec fmt.width) {z x y : Rat}
    (hc : fpVal fmt c = some z) (ha : fpVal fmt a = some x) (hb : fpVal fmt b = some y)
    (hmax : (x * y + z).abs ≤ maxFin fmt) :
    ∃ r, fpVal fmt (fpFma fmt .RNE c a b).1 = some r ∧
      (r - (x * y + z)).abs ≤ uR fmt * (x * y + z).abs + etaR fmt := by
  unfold fpFma
  simp only [fpIsSignalingNaN_false fmt c hc, fpIsSignalingNaN_false fmt a ha,
    fpIsSignalingNaN_false fmt b hb, fpIsNaN_false fmt c hc, fpIsNaN_false fmt a ha,
    fpIsNaN_false fmt b hb, fpIsInf_false fmt c hc, fpIsInf_false fmt a ha, fpIsInf_false fmt b hb,
    Bool.false_and, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hzA := fpIsZero_iff fmt a ha
  have hzB := fpIsZero_iff fmt b hb
  have hzC := fpIsZero_iff fmt c hc
  have hle : 2 ^ (fmt.fracBits + 1) ≤ 2 ^ (2 * fmt.fracBits + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hab : (fpIsZero fmt a || fpIsZero fmt b) = true
  · have hxy : x * y = 0 := by
      simp only [Bool.or_eq_true] at hab
      rcases hab with h | h
      · rcases fpVal_some fmt a ha with ⟨_, _, hA, _⟩ | ⟨_, hx⟩
        · rw [hzA.mp h] at hA; cases hA
        · rw [hx, Rat.zero_mul]
      · rcases fpVal_some fmt b hb with ⟨_, _, hB, _⟩ | ⟨_, hy⟩
        · rw [hzB.mp h] at hB; cases hB
        · rw [hy, Rat.mul_zero]
    simp only [hab, ↓reduceIte, hxy, Rat.zero_add] at hmax ⊢
    split
    · rename_i h
      rcases fpVal_some fmt c hc with ⟨_, _, hC, _⟩ | ⟨_, hz⟩
      · rw [hzC.mp h] at hC; cases hC
      · subst hz; exact ⟨0, fpVal_zero fmt hF _, near_zero fmt⟩
    · exact ⟨z, hc, near_exact fmt z⟩
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hab
    obtain ⟨hza, hzb⟩ := hab
    rcases fpVal_some fmt a ha with ⟨sA, eA, hA, hx, hsA, hlA, _⟩ | ⟨hA, _⟩
    · rcases fpVal_some fmt b hb with ⟨sB, eB, hB, hy, hsB, hlB, _⟩ | ⟨hB, _⟩
      · split
        · rename_i h
          rcases fpVal_some fmt c hc with ⟨_, _, hC, _⟩ | ⟨_, hz⟩
          · rw [hzC.mp h] at hC; cases hC
          · subst hz; rw [Rat.add_zero] at hmax ⊢; exact fpMul_near fmt hF a b ha hb hmax
        · rename_i h
          rcases fpVal_some fmt c hc with ⟨sC, eC, hC, hz, hsC, hlC, _⟩ | ⟨hC, _⟩
          · rw [unpackFinite_of fmt a hA, unpackFinite_of fmt b hB, unpackFinite_of fmt c hC]
            dsimp only
            have hp : sA * sB < 2 ^ (2 * fmt.fracBits + 2) := by
              have := Nat.mul_lt_mul_of_lt_of_le hlA (Nat.le_of_lt hlB) (Nat.two_pow_pos _)
              rw [← Nat.pow_add] at this; rw [show 2 * fmt.fracBits + 2 = fmt.fracBits + 1 + (fmt.fracBits + 1) by omega]
              exact this
            have hp0 : sA * sB ≠ 0 := Nat.mul_ne_zero hsA hsB
            have hX : x * y + z = sgnR c.msb * (sC : Rat) * p2 eC +
                sgnR (a.msb != b.msb) * ((sA * sB : Nat) : Rat) * p2 (eA + eB) := by
              rw [hx, hy, hz, sgnR_bne, p2_add]; push_cast; grind
            rw [addFiniteDyadic_eq]
            split
            · exact addBody_near fmt hF _ _ _ _ _ _ (by omega) hsC hp _ hX hmax
            · exact addBody_near fmt hF _ _ _ _ _ _ (by omega) hp0 (by omega) _ (by rw [hX]; grind) hmax
          · exact absurd (hzC.mpr hC) h
      · exact absurd (hzB.mpr hB) (by simp [hzb])
    · exact absurd (hzA.mpr hA) (by simp [hza])

/-! ## The instruction dispatchers -/

theorem fp3Op_near (fmt : FpFormat) (hF : FmtOk fmt) (o1 o0 : Bool) (vn vm va : BitVec fmt.width)
    {n m a : Rat} (hn : fpVal fmt vn = some n) (hm : fpVal fmt vm = some m) (ha : fpVal fmt va = some a)
    (hmax : ((if o1 != o0 then -n else n) * m + (if o1 then -a else a)).abs ≤ maxFin fmt) :
    ∃ r, fpVal fmt (fp3Op fmt o1 o0 vn vm va).1 = some r ∧
      (r - ((if o1 != o0 then -n else n) * m + (if o1 then -a else a))).abs ≤
        uR fmt * ((if o1 != o0 then -n else n) * m + (if o1 then -a else a)).abs + etaR fmt := by
  unfold fp3Op
  have hn' : fpVal fmt (if o1 != o0 then fpNeg fmt vn else vn) = some (if o1 != o0 then -n else n) := by
    split
    · rw [fpVal_neg fmt hF, hn]; rfl
    · exact hn
  have ha' : fpVal fmt (if o1 then fpNeg fmt va else va) = some (if o1 then -a else a) := by
    split
    · rw [fpVal_neg fmt hF, ha]; rfl
    · exact ha
  exact fpFma_near fmt hF _ _ _ ha' hn' hm hmax

theorem fp2Op_mul (fmt : FpFormat) (a b : BitVec fmt.width) :
    (fp2Op fmt 0#4 a b) = fpMul fmt .RNE a b := rfl
theorem fp2Op_add (fmt : FpFormat) (a b : BitVec fmt.width) :
    (fp2Op fmt 2#4 a b) = fpAdd fmt .RNE a b := rfl
theorem fp2Op_sub (fmt : FpFormat) (a b : BitVec fmt.width) :
    (fp2Op fmt 3#4 a b) = fpSub fmt .RNE a b := rfl

/-! ## FMAX / FMIN: exact on finite values (`fpLt` is `<`) -/

/-- A nonnegative finite pattern's magnitude in units of the least subnormal. -/
def magG (F e m : Nat) : Nat := if e = 0 then m else (2 ^ F + m) * 2 ^ (e - 1)

theorem magG_lt_top (F e m : Nat) (hm : m < 2 ^ F) : magG F e m < 2 ^ F * 2 ^ e := by
  unfold magG; split
  · subst_vars; simp; exact hm
  · have : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    rw [this]
    have := Nat.two_pow_pos (e - 1)
    have h2 : 2 ^ F + m < 2 * 2 ^ F := by omega
    calc (2 ^ F + m) * 2 ^ (e - 1) < (2 * 2 ^ F) * 2 ^ (e - 1) := Nat.mul_lt_mul_of_pos_right h2 this
      _ = 2 ^ F * (2 * 2 ^ (e - 1)) := by rw [Nat.mul_comm 2, Nat.mul_assoc]

theorem magG_ge_bot (F e m : Nat) (he : 0 < e) : 2 ^ F * 2 ^ (e - 1) ≤ magG F e m := by
  unfold magG; rw [if_neg (show ¬ e = 0 by omega)]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem magG_mono (F e1 m1 e2 m2 : Nat) (h1 : m1 < 2 ^ F) (h2 : m2 < 2 ^ F)
    (h : 2 ^ F * e1 + m1 < 2 ^ F * e2 + m2) : magG F e1 m1 < magG F e2 m2 := by
  rcases Nat.lt_trichotomy e1 e2 with he | he | he
  · have t := magG_lt_top F e1 m1 h1
    have b := magG_ge_bot F e2 m2 (by omega)
    have : 2 ^ F * 2 ^ e1 ≤ 2 ^ F * 2 ^ (e2 - 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  · subst he
    have hm : m1 < m2 := by omega
    unfold magG; split
    · exact hm
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · exfalso
    have := Nat.mul_le_mul_left (2 ^ F) (show e2 + 1 ≤ e1 by omega)
    rw [Nat.mul_add] at this; omega

/-- The raw fields of a pattern. -/
def exOf (fmt : FpFormat) (x : BitVec fmt.width) : Nat := (x.toNat / 2 ^ fmt.fracBits) % 2 ^ fmt.expBits
def frOf (fmt : FpFormat) (x : BitVec fmt.width) : Nat := x.toNat % 2 ^ fmt.fracBits

theorem toNat_split (fmt : FpFormat) (x : BitVec fmt.width) :
    x.toNat = 2 ^ (fmt.expBits + fmt.fracBits) * (if x.msb then 1 else 0) +
      (2 ^ fmt.fracBits * exOf fmt x + frOf fmt x) := by
  have hw : fmt.width = fmt.expBits + fmt.fracBits + 1 := by unfold FpFormat.width; omega
  have hlt : x.toNat < 2 ^ (fmt.expBits + fmt.fracBits) * 2 := by
    have h1 := x.isLt
    have h2 : 2 ^ fmt.width = 2 ^ (fmt.expBits + fmt.fracBits) * 2 := by rw [hw, Nat.pow_succ]
    omega
  have hs := unpackRaw_sign fmt x
  rw [unpackRaw_spec] at hs
  simp only at hs
  have hP := Nat.two_pow_pos (fmt.expBits + fmt.fracBits)
  have hd : x.toNat / 2 ^ (fmt.expBits + fmt.fracBits) < 2 := Nat.div_lt_of_lt_mul hlt
  have e1 := Nat.div_add_mod x.toNat (2 ^ (fmt.expBits + fmt.fracBits))
  have e2 : x.toNat % 2 ^ (fmt.expBits + fmt.fracBits) = 2 ^ fmt.fracBits * exOf fmt x + frOf fmt x := by
    unfold exOf frOf
    rw [Nat.pow_add, Nat.mul_comm (2 ^ fmt.expBits), Nat.mod_mul]
    omega
  have e3 : (if x.msb then 1 else 0) = x.toNat / 2 ^ (fmt.expBits + fmt.fracBits) := by
    rw [← hs]
    rw [Nat.mod_eq_of_lt hd]
    generalize x.toNat / 2 ^ (fmt.expBits + fmt.fracBits) = d at hd ⊢
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> rfl
  rw [e3, ← e2]; exact e1.symm

/-- A finite pattern's value: its sign, the least subnormal and `magG`. -/
theorem fpVal_mag (fmt : FpFormat) (x : BitVec fmt.width) {v : Rat} (h : fpVal fmt x = some v) :
    v = sgnR x.msb * (p2 fmt.minExp2 * (magG fmt.fracBits (exOf fmt x) (frOf fmt x) : Nat)) := by
  have he : exOf fmt x < fmt.maxExp := raw_exp_lt fmt x h
  have hE : exOf fmt x < 2 ^ fmt.expBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hm : frOf fmt x < 2 ^ fmt.fracBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hx : x = BitVec.ofNat fmt.width (fmt.packNat x.msb (exOf fmt x) (frOf fmt x)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (packNat_lt fmt _ _ _ hE hm), packNat_eq fmt _ _ _ hE hm]
    exact toNat_split fmt x
  have hv := fpVal_pack fmt x.msb (exOf fmt x) (frOf fmt x) he hm
  rw [← hx, h] at hv
  cases hv
  congr 1
  unfold magG
  split
  · rw [Rat.mul_comm]
  · rename_i h0
    have : ((exOf fmt x : Nat) : Int) - fmt.bias - fmt.fracBits = fmt.minExp2 + ((exOf fmt x - 1 : Nat) : Int) := by
      rw [minExp2_eq]; omega
    rw [this, p2_add, p2_nat]
    push_cast
    generalize p2 fmt.minExp2 = P
    generalize (2 ^ (exOf fmt x - 1) : Rat) = Q
    generalize (2 ^ fmt.fracBits + (frOf fmt x : Rat)) = R
    rw [← Rat.mul_assoc, Rat.mul_comm R P, Rat.mul_assoc]

theorem fpAbs_toNat' (fmt : FpFormat) (x : BitVec fmt.width) :
    (fpAbs fmt x).toNat = 2 ^ fmt.fracBits * exOf fmt x + frOf fmt x := fpAbs_toNat fmt x

/-- The magnitudes of finite patterns compare as the patterns without their signs. -/
theorem abs_lt_iff (fmt : FpFormat) (a b : BitVec fmt.width) :
    fpAbs fmt a < fpAbs fmt b ↔
      magG fmt.fracBits (exOf fmt a) (frOf fmt a) < magG fmt.fracBits (exOf fmt b) (frOf fmt b) := by
  have ha : frOf fmt a < 2 ^ fmt.fracBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb : frOf fmt b < 2 ^ fmt.fracBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [BitVec.lt_def, fpAbs_toNat', fpAbs_toNat']
  constructor
  · exact magG_mono _ _ _ _ _ ha hb
  · intro h
    rcases Nat.lt_or_ge (2 ^ fmt.fracBits * exOf fmt a + frOf fmt a)
        (2 ^ fmt.fracBits * exOf fmt b + frOf fmt b) with h' | h'
    · exact h'
    · exfalso
      rcases Nat.lt_or_eq_of_le h' with h'' | h''
      · have := magG_mono _ _ _ _ _ hb ha h''; omega
      · have e1 : exOf fmt b = exOf fmt a := by
          have := congrArg (· / 2 ^ fmt.fracBits) h''
          simp only [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at this
          omega
        have e2 : frOf fmt b = frOf fmt a := by
          have := congrArg (· % 2 ^ fmt.fracBits) h''
          simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
          omega
        rw [e1, e2] at h; omega

theorem magG_zero_iff (F e m : Nat) : magG F e m = 0 ↔ e = 0 ∧ m = 0 := by
  unfold magG; split
  · simp_all
  · have := Nat.two_pow_pos (e - 1); have := Nat.two_pow_pos F
    constructor
    · intro h; exfalso; have := Nat.mul_pos (show 0 < 2 ^ F + m by omega) (Nat.two_pow_pos (e - 1)); omega
    · intro h; omega

theorem fpIsZero_mag (fmt : FpFormat) (a : BitVec fmt.width) :
    fpIsZero fmt a = decide (magG fmt.fracBits (exOf fmt a) (frOf fmt a) = 0) := by
  unfold fpIsZero
  have hp := Nat.two_pow_pos fmt.fracBits
  have key : fpAbs fmt a = 0#(fmt.width) ↔ magG fmt.fracBits (exOf fmt a) (frOf fmt a) = 0 := by
    rw [magG_zero_iff, ← BitVec.toNat_inj, fpAbs_toNat', BitVec.toNat_zero]
    constructor
    · intro h
      have h1 : 2 ^ fmt.fracBits * exOf fmt a = 0 := by omega
      rcases Nat.mul_eq_zero.1 h1 with h2 | h2 <;> omega
    · rintro ⟨h1, h2⟩; rw [h1, h2]; simp
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact key

/-- `fpLt` on finite values is `<`. -/
theorem fpLt_val (fmt : FpFormat) (a b : BitVec fmt.width) {x y : Rat}
    (ha : fpVal fmt a = some x) (hb : fpVal fmt b = some y) : fpLt fmt a b = decide (x < y) := by
  have vx := fpVal_mag fmt a ha
  have vy := fpVal_mag fmt b hb
  have na := fpIsNaN_false fmt a ha
  have nb := fpIsNaN_false fmt b hb
  have za := fpIsZero_mag fmt a
  have zb := fpIsZero_mag fmt b
  have lab := abs_lt_iff fmt a b
  have lba := abs_lt_iff fmt b a
  generalize magG fmt.fracBits (exOf fmt a) (frOf fmt a) = A at vx za lab lba
  generalize magG fmt.fracBits (exOf fmt b) (frOf fmt b) = B at vy zb lab lba
  have hc := p2_pos fmt.minExp2
  generalize p2 fmt.minExp2 = c at vx vy hc
  unfold fpLt
  rw [na, nb, za, zb]
  have hlt : ∀ P Q : Nat, ((P : Rat) < Q) ↔ P < Q := fun P Q => by exact_mod_cast Iff.rfl
  have cA : 0 ≤ c * (A : Rat) := Rat.mul_nonneg (Rat.le_of_lt hc) (by exact_mod_cast Nat.zero_le A)
  have cB : 0 ≤ c * (B : Rat) := Rat.mul_nonneg (Rat.le_of_lt hc) (by exact_mod_cast Nat.zero_le B)
  have mono : ∀ P Q : Nat, (c * (P : Rat) < c * Q) ↔ P < Q := fun P Q => by
    rw [← hlt]; constructor
    · intro h; exact (Rat.mul_lt_mul_left hc).1 h
    · intro h; exact (Rat.mul_lt_mul_left hc).2 h
  have z0 : ∀ P : Nat, c * (P : Rat) = 0 ↔ P = 0 := fun P => by
    constructor
    · intro h; rcases Rat.mul_eq_zero.1 h with h | h
      · exact absurd h (Rat.ne_of_gt hc)
      · exact_mod_cast h
    · intro h; subst h; simp
  cases sa : a.msb <;> cases sb : b.msb <;> simp only [sgnR, sa, sb] at vx vy <;> subst vx vy <;>
    simp only [Bool.not_false, Bool.true_and, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      bne_iff_ne, ne_eq, not_false_eq_true, reduceCtorEq, Bool.not_eq_true']
  all_goals
    have m1 := mono A B; have m2 := mono B A; have z1 := z0 A; have z2 := z0 B
    have dl : decide (fpAbs fmt a < fpAbs fmt b) = decide (A < B) := decide_eq_decide.2 lab
    have dr : decide (fpAbs fmt b < fpAbs fmt a) = decide (B < A) := decide_eq_decide.2 lba
    rw [Bool.eq_iff_iff]
    simp only [dl, dr, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
      decide_eq_false_iff_not, Bool.and_true, Bool.and_false, Bool.false_eq_true, iff_false]
    constructor
    all_goals intro h
    all_goals grind


theorem fpIsZero_val (fmt : FpFormat) (a : BitVec fmt.width) {x : Rat} (ha : fpVal fmt a = some x)
    (h : fpIsZero fmt a = true) : x = 0 := by
  rw [fpIsZero_mag, decide_eq_true_eq] at h
  rw [fpVal_mag fmt a ha, h]; simp

/-- FMAX/FMIN (and FMAXNM/FMINNM) of finite values: their maximum (minimum), exactly. -/
theorem fpMinMax_val (fmt : FpFormat) (hF : FmtOk fmt) (isMax isNum : Bool) (a b : BitVec fmt.width)
    {x y : Rat} (ha : fpVal fmt a = some x) (hb : fpVal fmt b = some y) :
    fpVal fmt (fpMinMaxVal fmt isMax isNum a b) = some (if isMax then max x y else min x y) := by
  have na := fpIsNaN_false fmt a ha
  have nb := fpIsNaN_false fmt b hb
  have lab := fpLt_val fmt a b ha hb
  have lba := fpLt_val fmt b a hb ha
  unfold fpMinMaxVal
  simp only [na, nb, Bool.not_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bool.and_true]
  have e : (if (isNum && !fpIsSignalingNaN fmt a && !fpIsSignalingNaN fmt b) = true then (a, b)
      else (a, b)) = (a, b) := by split <;> rfl
  rw [e]
  simp only [processNaNs2_none fmt a b ha hb]
  split
  · rename_i hz
    simp only [Bool.and_eq_true] at hz
    have hx := fpIsZero_val fmt a ha hz.1
    have hy := fpIsZero_val fmt b hb hz.2
    rw [fpVal_zero fmt hF]; subst hx hy; cases isMax <;> simp <;> grind
  · cases isMax <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [lab]; split
      · rename_i h; rw [ha]; simp only [decide_eq_true_eq] at h
        congr 1; grind
      · rename_i h; rw [hb]; simp only [decide_eq_true_eq] at h
        congr 1; grind
    · rw [lba]; split
      · rename_i h; rw [ha]; simp only [decide_eq_true_eq] at h
        congr 1; grind
      · rename_i h; rw [hb]; simp only [decide_eq_true_eq] at h
        congr 1; grind

end NoCompiler.FP
