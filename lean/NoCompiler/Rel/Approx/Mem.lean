import NoCompiler.Rel.Symbolic.Arithmetic.NormSound
import NoCompiler.Rel.Approx.Infer

/-!
# Memory for error-bounded equivalence (ISA-free): reading one memory as another, the arrays a map
  loop writes, floats in memory

At a map loop's cut each side has its own memory (they differ in the output elements written so
far). An iteration reads input elements, which lie outside those, so the right side's loads may
be read from the left memory: `swapM a b t` is `t` with memory `a` replaced by `b`, and when
every use of memory `a` in `t` is a load that `good` accepts (`ldsOnly`), and the two memories
agree on what those loads read, `t` has the same value (`swapM_eq`).
-/
namespace NoCompiler.Rel.Approx
open NoCompiler.Rel

/-- `t` with memory `a` replaced by memory `b`. -/
def swapM (a b : Nat) : Tm → Tm
  | .mvar j => .mvar (if j = a then b else j)
  | .rop op x y => .rop op (swapM a b x) (swapM a b y)
  | .rwop op x y => .rwop op (swapM a b x) (swapM a b y)
  | .uop op x => .uop op (swapM a b x)
  | .sh op x n => .sh op (swapM a b x) n
  | .shw op x n => .shw op (swapM a b x) n
  | .ld op m x => .ld op (swapM a b m) (swapM a b x)
  | .uf k x y z => .uf k (swapM a b x) (swapM a b y) (swapM a b z)
  | .b2w c => .b2w (swapM a b c)
  | .br op x y => .br op (swapM a b x) (swapM a b y)
  | .bnot c => .bnot (swapM a b c)
  | .ite c x y => .ite (swapM a b c) (swapM a b x) (swapM a b y)
  | .st w m x v => .st w (swapM a b m) (swapM a b x) (swapM a b v)
  | t => t

/-- Every use of memory `a` in `t` is a load `good` accepts. -/
def ldsOnly (a : Nat) (good : LdOp → Tm → Bool) : Tm → Bool
  | .mvar j => j != a
  | .ld op (.mvar j) x => (j != a || good op x) && ldsOnly a good x
  | .ld _ m x => ldsOnly a good m && ldsOnly a good x
  | .rop _ x y | .rwop _ x y | .br _ x y => ldsOnly a good x && ldsOnly a good y
  | .uop _ x | .sh _ x _ | .shw _ x _ | .b2w x | .bnot x => ldsOnly a good x
  | .uf _ x y z | .ite x y z => ldsOnly a good x && ldsOnly a good y && ldsOnly a good z
  | .st _ m x v => ldsOnly a good m && ldsOnly a good x && ldsOnly a good v
  | _ => true

/-- The valuation with memory `a` set to `M`. -/
def _root_.NoCompiler.Rel.Env.setM (ρ : Env) (a : Nat) (M : Mem) : Env :=
  { ρ with m := fun j => if j = a then M else ρ.m j }

theorem swapM_eval (ρ : Env) (a b : Nat) :
    ∀ t : Tm, (swapM a b t).eval ρ = t.eval (ρ.setM a (ρ.m b)) := by
  intro t
  induction t with
  | mvar j =>
    simp only [swapM, Tm.eval, Env.setM]
    split <;> simp_all
  | rop _ _ _ ih1 ih2 => simp only [swapM, Tm.eval, ih1, ih2]
  | rwop _ _ _ ih1 ih2 => simp only [swapM, Tm.eval, ih1, ih2]
  | uop _ _ ih => simp only [swapM, Tm.eval, ih]
  | sh _ _ _ ih => simp only [swapM, Tm.eval, ih]
  | shw _ _ _ ih => simp only [swapM, Tm.eval, ih]
  | ld _ _ _ ih1 ih2 => simp only [swapM, Tm.eval, ih1, ih2]
  | uf _ _ _ _ ih1 ih2 ih3 => simp only [swapM, Tm.eval, ih1, ih2, ih3]; rfl
  | b2w _ ih => simp only [swapM, Tm.eval, ih]
  | br _ _ _ ih1 ih2 => simp only [swapM, Tm.eval, ih1, ih2]
  | bnot _ ih => simp only [swapM, Tm.eval, ih]
  | ite _ _ _ ih1 ih2 ih3 => simp only [swapM, Tm.eval, ih1, ih2, ih3]
  | st _ _ _ _ ih1 ih2 ih3 => simp only [swapM, Tm.eval, ih1, ih2, ih3]
  | var _ => rfl
  | hv _ _ => rfl
  | lit _ => rfl
  | blit _ => rfl

theorem ldsOnly_eval (ρ : Env) (a : Nat) (good : LdOp → Tm → Bool) (M : Mem)
    (hg : ∀ op x, good op x = true → loadVal op (ρ.m a) (x.W ρ) = loadVal op M (x.W ρ)) :
    ∀ t : Tm, ldsOnly a good t = true → t.eval ρ = t.eval (ρ.setM a M) := by
  have hw : ∀ x : Tm, x.eval ρ = x.eval (ρ.setM a M) → x.W ρ = x.W (ρ.setM a M) := fun x h => by
    unfold Tm.W; rw [h]
  intro t
  induction t with
  | mvar j =>
    intro h
    simp only [ldsOnly, bne_iff_ne, ne_eq] at h
    simp [Tm.eval, Env.setM, h]
  | ld op m x ihm ihx =>
    intro h
    by_cases hm : ∃ j, m = .mvar j
    · obtain ⟨j, rfl⟩ := hm
      simp only [ldsOnly, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨hj, hx⟩ := h
      have ex := ihx hx
      simp only [Tm.eval]
      rw [← ex]
      by_cases hja : j = a
      · subst hja
        rcases hj with hj | hj
        · exact absurd rfl hj
        · simp only [Env.setM, if_pos rfl, V.M]
          exact congrArg V.w (hg op x hj)
      · simp [Env.setM, hja]
    · have h' : ldsOnly a good m = true ∧ ldsOnly a good x = true := by
        cases m <;> simp_all [ldsOnly]
      simp only [Tm.eval]
      rw [ihm h'.1, ihx h'.2]
  | rop _ _ _ ih1 ih2 =>
    intro h; simp only [ldsOnly, Bool.and_eq_true] at h; simp only [Tm.eval, ih1 h.1, ih2 h.2]
  | rwop _ _ _ ih1 ih2 =>
    intro h; simp only [ldsOnly, Bool.and_eq_true] at h; simp only [Tm.eval, ih1 h.1, ih2 h.2]
  | br _ _ _ ih1 ih2 =>
    intro h; simp only [ldsOnly, Bool.and_eq_true] at h; simp only [Tm.eval, ih1 h.1, ih2 h.2]
  | uop _ _ ih => intro h; simp only [ldsOnly] at h; simp only [Tm.eval, ih h]
  | sh _ _ _ ih => intro h; simp only [ldsOnly] at h; simp only [Tm.eval, ih h]
  | shw _ _ _ ih => intro h; simp only [ldsOnly] at h; simp only [Tm.eval, ih h]
  | b2w _ ih => intro h; simp only [ldsOnly] at h; simp only [Tm.eval, ih h]
  | bnot _ ih => intro h; simp only [ldsOnly] at h; simp only [Tm.eval, ih h]
  | uf _ _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [ldsOnly, Bool.and_eq_true] at h
    simp only [Tm.eval, ih1 h.1.1, ih2 h.1.2, ih3 h.2]; rfl
  | ite _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [ldsOnly, Bool.and_eq_true] at h
    simp only [Tm.eval, ih1 h.1.1, ih2 h.1.2, ih3 h.2]
  | st _ _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [ldsOnly, Bool.and_eq_true] at h
    simp only [Tm.eval, ih1 h.1.1, ih2 h.1.2, ih3 h.2]
  | var _ => intro _; rfl
  | hv _ _ => intro _; rfl
  | lit _ => intro _; rfl
  | blit _ => intro _; rfl

/-- The right memory's loads read from the left memory: the same value when the two agree on
    what those loads read. -/
theorem swapM_eq (ρ : Env) (a b : Nat) (good : LdOp → Tm → Bool)
    (hg : ∀ op x, good op x = true → loadVal op (ρ.m a) (x.W ρ) = loadVal op (ρ.m b) (x.W ρ))
    (t : Tm) (h : ldsOnly a good t = true) : (swapM a b t).W ρ = t.W ρ := by
  unfold Tm.W
  rw [swapM_eval, ← ldsOnly_eval ρ a good (ρ.m b) hg t h]

/-- Loads replaced by equal terms (`f`: a load's replacement, if any), elsewhere the term kept. -/
def ldRw (f : LdOp → Tm → Tm → Option Tm) : Tm → Tm
  | .ld op m x =>
    match f op m x with
    | some t => t
    | none => .ld op (ldRw f m) (ldRw f x)
  | .rop op x y => .rop op (ldRw f x) (ldRw f y)
  | .rwop op x y => .rwop op (ldRw f x) (ldRw f y)
  | .uop op x => .uop op (ldRw f x)
  | .sh op x n => .sh op (ldRw f x) n
  | .shw op x n => .shw op (ldRw f x) n
  | .uf k x y z => .uf k (ldRw f x) (ldRw f y) (ldRw f z)
  | .b2w c => .b2w (ldRw f c)
  | .br op x y => .br op (ldRw f x) (ldRw f y)
  | .bnot c => .bnot (ldRw f c)
  | .ite c x y => .ite (ldRw f c) (ldRw f x) (ldRw f y)
  | .st w m x v => .st w (ldRw f m) (ldRw f x) (ldRw f v)
  | t => t

theorem ldRw_eval (ρ : Env) (f : LdOp → Tm → Tm → Option Tm)
    (hf : ∀ op m x t, f op m x = some t → t.eval ρ = (Tm.ld op m x).eval ρ) :
    ∀ t : Tm, (ldRw f t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | ld op m x ihm ihx =>
    cases h : f op m x with
    | some t => simp only [ldRw, h]; exact hf op m x t h
    | none => simp only [ldRw, h, Tm.eval, ihm, ihx]
  | rop _ _ _ ih1 ih2 => simp only [ldRw, Tm.eval, ih1, ih2]
  | rwop _ _ _ ih1 ih2 => simp only [ldRw, Tm.eval, ih1, ih2]
  | uop _ _ ih => simp only [ldRw, Tm.eval, ih]
  | sh _ _ _ ih => simp only [ldRw, Tm.eval, ih]
  | shw _ _ _ ih => simp only [ldRw, Tm.eval, ih]
  | uf _ _ _ _ ih1 ih2 ih3 => simp only [ldRw, Tm.eval, ih1, ih2, ih3]
  | b2w _ ih => simp only [ldRw, Tm.eval, ih]
  | br _ _ _ ih1 ih2 => simp only [ldRw, Tm.eval, ih1, ih2]
  | bnot _ ih => simp only [ldRw, Tm.eval, ih]
  | ite _ _ _ ih1 ih2 ih3 => simp only [ldRw, Tm.eval, ih1, ih2, ih3]
  | st _ _ _ _ ih1 ih2 ih3 => simp only [ldRw, Tm.eval, ih1, ih2, ih3]
  | mvar _ => rfl
  | var _ => rfl
  | hv _ _ => rfl
  | lit _ => rfl
  | blit _ => rfl

theorem ldRw_W (ρ : Env) (f : LdOp → Tm → Tm → Option Tm)
    (hf : ∀ op m x t, f op m x = some t → t.eval ρ = (Tm.ld op m x).eval ρ) (t : Tm) :
    (ldRw f t).W ρ = t.W ρ := by
  unfold Tm.W; rw [ldRw_eval ρ f hf]

/-! ## Arrays written by a map loop -/

/-- `x` is a byte of the first `n` elements of `w` bytes from `A`. -/
def inArr (w n : Nat) (A x : Word) : Prop := (x - A).toNat < w * n

/-- An array read by the loop either is the output array (read at the element the iteration
    writes) or shares no byte with its first `n` elements. -/
def disjOk (w n : Nat) (A B : Word) : Prop :=
  B = A ∨ ∀ j, j < n → ∀ b, b < w → ¬ inArr w n A (B + BitVec.ofNat 64 (w * j) + BitVec.ofNat 64 b)

theorem off_add (B : Word) {x : Nat} (h : x < 2 ^ 64) : (B + BitVec.ofNat 64 x - B).toNat = x := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp; omega

/-- A byte of element `j` of an array the loop reads lies at least `j` elements past the output
    array's base. -/
theorem disj_off {w n j b : Nat} {A B : Word} (h : disjOk w n A B) (hj : j < n) (hb : b < w)
    (hn : w * n ≤ 2 ^ 64) : w * j ≤ (B + BitVec.ofNat 64 (w * j) + BitVec.ofNat 64 b - A).toNat := by
  rcases h with rfl | h
  · have : w * j + b < w * n := by
      have := Nat.mul_le_mul_left w (show j + 1 ≤ n by omega); rw [Nat.mul_add] at this; omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, off_add _ (by omega)]; omega
  · have := h j hj b hb
    unfold inArr at this
    have : w * j ≤ w * n := Nat.mul_le_mul_left w (by omega)
    omega

/-- A store of `w` bytes at element `K` leaves a byte outside that element alone. -/
theorem store_miss {w K : Nat} {B x : Word} (m : Mem) (v : Nat) (hw0 : 0 < w) (hK : w * (K + 1) ≤ 2 ^ 64)
    (h : (x - B).toNat < w * K ∨ w * (K + 1) ≤ (x - B).toNat) :
    writeLE m (B + BitVec.ofNat 64 (w * K)) v w x = m x := by
  apply writeLE_other
  have e : x - (B + BitVec.ofNat 64 (w * K)) = (x - B) - BitVec.ofNat 64 (w * K) := by
    rw [BitVec.sub_sub]
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hd := (x - B).isLt
  rw [Nat.mul_add] at hK h
  have hw : w * K % 2 ^ 64 = w * K := Nat.mod_eq_of_lt (by omega)
  rw [hw]
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have : 2 ^ 64 - w * K + (x - B).toNat = (x - B).toNat - w * K + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- The element a store wrote, read back. -/
theorem store_hit (m : Mem) (a : Word) (v : Nat) {w : Nat} (hw : w ≤ 8) :
    readLE (writeLE m a v w) a w = v % 256 ^ w := by
  have := readLE_writeLE_in m a v (k := 0) (n := w) (by omega) hw
  simpa using this

/-! ## Inputs at a cut -/

/-- A term over the entry state that a cut keeps: no variable of `vs` (the cut's), no memory but
    the entry's, no segment-start register. -/
def cutFixed (vs : List Nat) : Tm → Bool
  | .var i => decide (i ∉ vs)
  | .hv .. => false
  | .lit _ | .blit _ => true
  | .mvar j => j == 0
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => cutFixed vs a && cutFixed vs b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => cutFixed vs a
  | .uf _ a b c | .ite a b c | .st _ a b c => cutFixed vs a && cutFixed vs b && cutFixed vs c

theorem cutFixed_eval {ρ ρ' : Env} {vs : List Nat} (hw : ∀ i, i ∉ vs → ρ'.w i = ρ.w i)
    (hm : ρ'.m 0 = ρ.m 0) (hu : ρ'.u = ρ.u) : ∀ t, cutFixed vs t = true → t.eval ρ' = t.eval ρ := by
  intro t
  induction t with
  | var i => intro h; simp only [cutFixed, decide_eq_true_eq] at h; simp [Tm.eval, hw i h]
  | hv => intro h; simp [cutFixed] at h
  | mvar j => intro h; simp only [cutFixed, beq_iff_eq] at h; subst h; simp [Tm.eval, hm]
  | uf k a b c iha ihb ihc =>
    intro h; simp only [cutFixed, Bool.and_eq_true] at h
    simp only [Tm.eval, iha h.1.1, ihb h.1.2, ihc h.2, hu]
  | _ => intro h; simp_all [cutFixed, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

/-- The inputs' ranges hold at a cut that keeps their terms. -/
theorem rangesOk_cut {ρ ρ' : Env} {dbl : Bool} {rng : List (Tm × Range)} {vs : List Nat}
    (hw : ∀ i, i ∉ vs → ρ'.w i = ρ.w i) (hm : ρ'.m 0 = ρ.m 0) (hu : ρ'.u = ρ.u)
    (hf : ∀ p ∈ rng, cutFixed vs p.1 = true) (h : RangesOk ρ dbl rng) : RangesOk ρ' dbl rng := by
  intro p hp
  have e : p.1.W ρ' = p.1.W ρ := by
    show (p.1.eval ρ').W = (p.1.eval ρ).W; rw [cutFixed_eval hw hm hu p.1 (hf p hp)]
  rw [e]; exact h p hp

/-! ## Floats in memory -/

/-- A finite float of magnitude at most `X` at address `x`. -/
def finAt (dbl : Bool) (w : Nat) (M : Mem) (x : Word) (X : Range) : Prop :=
  ∃ v, valW dbl (BitVec.ofNat 64 (readLE M x w)) = some v ∧ X.Mem v

/-- An output element: finite on both sides and within `ε`. -/
def ElemOk (dbl : Bool) (w : Nat) (eps : Rat) (mL mR : Mem) (x : Word) : Prop :=
  ∃ a b, valW dbl (BitVec.ofNat 64 (readLE mL x w)) = some a ∧
    valW dbl (BitVec.ofNat 64 (readLE mR x w)) = some b ∧ (a - b).abs ≤ eps

theorem valW_low {w w' : Word} (h : ∀ b, b < 32 → w.getLsbD b = w'.getLsbD b) :
    valW false w = valW false w' := by
  unfold valW
  have e : view false w = view false w' := by
    show w.truncate 32 = w'.truncate 32
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
    simp [hb, h b hb]
  rw [e]

/-- A store at element `K` read back in the precision's layout. -/
theorem valW_store {dbl : Bool} {w : Nat} (hw : (w = 8 ∧ dbl = true) ∨ (w = 4 ∧ dbl = false))
    (v : Word) : valW dbl (BitVec.ofNat 64 (v.toNat % 256 ^ w)) = valW dbl v := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · congr 1
    apply BitVec.eq_of_toNat_eq
    have := v.isLt
    simp only [BitVec.toNat_ofNat]
    rw [show (256 : Nat) ^ 8 = 2 ^ 64 from rfl, Nat.mod_mod, Nat.mod_eq_of_lt this]
  · apply valW_low
    intro b hb
    rw [show (256 : Nat) ^ 4 = 2 ^ 32 from rfl, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow,
      BitVec.testBit_toNat]
    simp [hb, show b < 64 by omega]

/-- An array element past the one a store wrote keeps its bytes. -/
theorem finAt_store {dbl : Bool} {w K j n : Nat} {A B : Word} {m : Mem} {v : Nat} {X : Range}
    (hw0 : 0 < w) (hn : w * n ≤ 2 ^ 64) (hj : j < n) (hKj : K + 1 ≤ j) (hd : disjOk w n B A)
    (h : finAt dbl w m (A + BitVec.ofNat 64 (w * j)) X) :
    finAt dbl w (writeLE m (B + BitVec.ofNat 64 (w * K)) v w) (A + BitVec.ofNat 64 (w * j)) X := by
  obtain ⟨x, hx, hb⟩ := h
  have h1 := Nat.mul_le_mul_left w hKj
  have h2 := Nat.mul_le_mul_left w (Nat.le_of_lt hj)
  have e : readLE (writeLE m (B + BitVec.ofNat 64 (w * K)) v w) (A + BitVec.ofNat 64 (w * j)) w =
      readLE m (A + BitVec.ofNat 64 (w * j)) w :=
    NoCompiler.Machine.readLE_congr fun i hi => store_miss m v hw0 (by omega)
      (Or.inr (by have := disj_off hd hj hi hn; omega))
  exact ⟨x, by rw [e]; exact hx, hb⟩

/-- The output elements after one more store on each side. -/
theorem prefix_store {dbl : Bool} {w K : Nat} {eps : Rat} {B : Word} {mL mR : Mem} {vL vR : Word}
    (hw : (w = 8 ∧ dbl = true) ∨ (w = 4 ∧ dbl = false)) (hK : w * (K + 1) ≤ 2 ^ 64)
    (heq : ∀ x, ¬ inArr w K B x → mL x = mR x)
    (hpre : ∀ i, i < K → ElemOk dbl w eps mL mR (B + BitVec.ofNat 64 (w * i)))
    (hv : ∃ a b, valW dbl vL = some a ∧ valW dbl vR = some b ∧ (a - b).abs ≤ eps) :
    (∀ x, ¬ inArr w (K + 1) B x → writeLE mL (B + BitVec.ofNat 64 (w * K)) vL.toNat w x =
        writeLE mR (B + BitVec.ofNat 64 (w * K)) vR.toNat w x) ∧
      ∀ i, i < K + 1 → ElemOk dbl w eps (writeLE mL (B + BitVec.ofNat 64 (w * K)) vL.toNat w)
        (writeLE mR (B + BitVec.ofNat 64 (w * K)) vR.toNat w) (B + BitVec.ofNat 64 (w * i)) := by
  have hw0 : 0 < w := by rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hw8 : w ≤ 8 := by rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hKK := Nat.mul_le_mul_left w (Nat.le_add_right K 1)
  refine ⟨fun x hx => ?_, fun i hi => ?_⟩
  · unfold inArr at hx
    rw [store_miss mL _ hw0 hK (Or.inr (by omega)), store_miss mR _ hw0 hK (Or.inr (by omega))]
    exact heq x (by unfold inArr; omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hb : ∀ (m : Mem) (v : Nat) b, b < w →
          writeLE m (B + BitVec.ofNat 64 (w * K)) v w (B + BitVec.ofNat 64 (w * i) + BitVec.ofNat 64 b) =
            m (B + BitVec.ofNat 64 (w * i) + BitVec.ofNat 64 b) := by
        intro m v b hb
        apply store_miss m v hw0 hK (Or.inl ?_)
        have h1 : w * i + b < w * K := by
          have := Nat.mul_le_mul_left w (show i + 1 ≤ K by omega); rw [Nat.mul_add] at this; omega
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, off_add _ (by omega)]; exact h1
      obtain ⟨a, b, ha, hb', hab⟩ := hpre i hi
      refine ⟨a, b, ?_, ?_, hab⟩
      · rw [NoCompiler.Machine.readLE_congr fun j hj => hb mL _ j hj]; exact ha
      · rw [NoCompiler.Machine.readLE_congr fun j hj => hb mR _ j hj]; exact hb'
    · obtain ⟨a, b, ha, hb, hab⟩ := hv
      refine ⟨a, b, ?_, ?_, hab⟩
      · rw [store_hit _ _ _ hw8, valW_store hw]; exact ha
      · rw [store_hit _ _ _ hw8, valW_store hw]; exact hb


/-! ## Several elements stored per iteration -/

/-- Elements `K, K + 1, …` of `w` bytes from `B` written with `vs`, in order. -/
def writeN (m : Mem) (B : Word) (w K : Nat) : List Word → Mem
  | [] => m
  | v :: vs => writeN (writeLE m (B + BitVec.ofNat 64 (w * K)) v.toNat w) B w (K + 1) vs

theorem writeN_snoc (m : Mem) (B : Word) (w : Nat) :
    ∀ (vs : List Word) (K : Nat) (v : Word), writeN m B w K (vs ++ [v]) =
      writeLE (writeN m B w K vs) (B + BitVec.ofNat 64 (w * (K + vs.length))) v.toNat w
  | [], K, v => by simp [writeN]
  | x :: vs, K, v => by
    simp only [List.cons_append, writeN, List.length_cons]
    rw [writeN_snoc _ B w vs (K + 1) v, show K + 1 + vs.length = K + (vs.length + 1) by omega]

/-- A byte at or past element `K + len` of the output, or of an array disjoint from it, is
    untouched by `writeN`. -/
theorem writeN_miss {w n : Nat} {B : Word} (hw0 : 0 < w) (hn : w * n ≤ 2 ^ 64) :
    ∀ (vs : List Word) (m : Mem) (K : Nat) (x : Word), K + vs.length ≤ n →
      w * (K + vs.length) ≤ (x - B).toNat → writeN m B w K vs x = m x
  | [], m, K, x, _, _ => rfl
  | v :: vs, m, K, x, hK, h => by
    simp only [List.length_cons] at hK h
    simp only [writeN]
    have e : K + 1 + vs.length = K + (vs.length + 1) := by omega
    rw [writeN_miss hw0 hn vs _ (K + 1) x (by omega) (by rw [e]; exact h)]
    have h1 : w * (K + 1) ≤ w * (K + (vs.length + 1)) := Nat.mul_le_mul_left w (by omega)
    apply store_miss m v.toNat hw0 (Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left w hK) hn))
    exact Or.inr (Nat.le_trans h1 h)

/-- A read of an array's element `j ≥ K + len` (the output array, or one disjoint from it)
    through `writeN`. -/
theorem readN {w n j : Nat} {A B : Word} (hw0 : 0 < w) (hn : w * n ≤ 2 ^ 64) (hj : j < n)
    (hd : disjOk w n B A) (vs : List Word) (m : Mem) (K : Nat) (hKj : K + vs.length ≤ j) :
    readLE (writeN m B w K vs) (A + BitVec.ofNat 64 (w * j)) w =
      readLE m (A + BitVec.ofNat 64 (w * j)) w :=
  NoCompiler.Machine.readLE_congr fun b hb => writeN_miss hw0 hn vs m K _ (by omega)
    (by have := disj_off hd hj hb hn; have := Nat.mul_le_mul_left w hKj; omega)

/-- The output elements after `len` more stores on each side (`ps`: the pairs stored). -/
theorem prefix_storeN {dbl : Bool} {w : Nat} {eps : Rat} {B : Word}
    (hw : (w = 8 ∧ dbl = true) ∨ (w = 4 ∧ dbl = false)) :
    ∀ (ps : List (Word × Word)),
      (∀ p ∈ ps, ∃ a b, valW dbl p.1 = some a ∧ valW dbl p.2 = some b ∧ (a - b).abs ≤ eps) →
      ∀ {K : Nat} {mL mR : Mem}, w * (K + ps.length) ≤ 2 ^ 64 →
      (∀ x, ¬ inArr w K B x → mL x = mR x) →
      (∀ i, i < K → ElemOk dbl w eps mL mR (B + BitVec.ofNat 64 (w * i))) →
      (∀ x, ¬ inArr w (K + ps.length) B x →
          writeN mL B w K (ps.map (·.1)) x = writeN mR B w K (ps.map (·.2)) x) ∧
        ∀ i, i < K + ps.length →
          ElemOk dbl w eps (writeN mL B w K (ps.map (·.1))) (writeN mR B w K (ps.map (·.2)))
            (B + BitVec.ofNat 64 (w * i))
  | [], _, K, mL, mR, _, heq, hpre => ⟨heq, hpre⟩
  | p :: ps, hv, K, mL, mR, hK, heq, hpre => by
    simp only [List.length_cons] at hK ⊢
    obtain ⟨h1, h2⟩ := prefix_store hw (K := K) (B := B) (mL := mL) (mR := mR)
      (Nat.le_trans (Nat.mul_le_mul_left w (by omega)) hK) heq hpre (hv p (by simp))
    have := prefix_storeN hw ps (fun q hq => hv q (by simp [hq])) (K := K + 1)
      (by rw [show K + 1 + ps.length = K + (ps.length + 1) by omega]; exact hK) h1 h2
    simp only [List.map_cons, writeN]
    rw [show K + (ps.length + 1) = K + 1 + ps.length by omega]
    exact this

end NoCompiler.Rel.Approx
