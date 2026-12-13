import NoCompiler.Rel.Symbolic.Arithmetic.NormSound

/-!
# Reading one memory as another (map loops, `Approx.lean`)

At a map loop's cut each side has its own memory (they differ in the output elements written so
far). An iteration reads input elements, which lie outside those, so the right side's loads may
be read from the left memory: `swapM a b t` is `t` with memory `a` replaced by `b`, and when
every use of memory `a` in `t` is a load that `good` accepts (`ldsOnly`), and the two memories
agree on what those loads read, `t` has the same value (`swapM_eq`).
-/
namespace NoCompiler.ISA.AArch64.Rel.Approx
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

end NoCompiler.ISA.AArch64.Rel.Approx
