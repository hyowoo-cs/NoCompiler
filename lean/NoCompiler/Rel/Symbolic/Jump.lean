import NoCompiler.Rel.Symbolic.DecSound

/-!
# Indirect jumps split by value

A jump through a table (`br xN` after `ldrb` from a table of offsets) has a target term built from
a table read. The load resolver (`tableLd`, Rel/Certificate.lean) turns a read of a table the path
knows into a conditional over the index, `ite (i == 0) v₀ (ite (i == 1) v₁ ...)`, so the target is a
term whose only unknowns are comparisons `u == k` of one term `u` with constants.

`jumpCases` splits such a target into one case per constant `k` (`u` replaced by `k`) and one case
where `u` is none of them (every comparison replaced by `false`), each normalised to a literal
target. Exactly one condition holds in any valuation, and its target is the term's value
(`jumpCases_sound`), so the cases cover the jump (`Res.cases`).
-/
namespace NoCompiler.Rel

/-- Replace every occurrence of `u` by `v`. -/
def replaceTm (u v : Tm) (t : Tm) : Tm :=
  if t = u then v else
  match t with
  | .rop op a b => .rop op (replaceTm u v a) (replaceTm u v b)
  | .rwop op a b => .rwop op (replaceTm u v a) (replaceTm u v b)
  | .uop op a => .uop op (replaceTm u v a)
  | .sh op a n => .sh op (replaceTm u v a) n
  | .shw op a n => .shw op (replaceTm u v a) n
  | .ld op m a => .ld op (replaceTm u v m) (replaceTm u v a)
  | .b2w c => .b2w (replaceTm u v c)
  | .br op a b => .br op (replaceTm u v a) (replaceTm u v b)
  | .bnot c => .bnot (replaceTm u v c)
  | .ite c a b => .ite (replaceTm u v c) (replaceTm u v a) (replaceTm u v b)
  | .st w m a x => .st w (replaceTm u v m) (replaceTm u v a) (replaceTm u v x)
  | .uf f a b c => .uf f (replaceTm u v a) (replaceTm u v b) (replaceTm u v c)
  | t => t

theorem replaceTm_eval (ρ : Env) {u v : Tm} (h : u.eval ρ = v.eval ρ) :
    ∀ t, (replaceTm u v t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | var | hv | lit | blit | mvar =>
    unfold replaceTm; split
    · next e => rw [e]; exact h.symm
    · rfl
  | ite c a b ihc iha ihb =>
    unfold replaceTm; split
    · next e => rw [e]; exact h.symm
    · simp only [Tm.eval, ihc, iha, ihb]
  | _ =>
    unfold replaceTm; split
    · next e => rw [e]; exact h.symm
    · simp_all [Tm.eval]

/-- The comparisons `a == k` with a constant `k` in `t`, either order. -/
def eqLits : Tm → List (Tm × Word)
  -- the normal form of `a == k`: `a + c == 0`, `k = -c`
  | .br .beq (.rop .add a (.lit c)) (.lit 0) => (a, 0 - c) :: eqLits a
  | .br .beq a (.lit k) => (a, k) :: eqLits a
  | .br .beq (.lit k) a => (a, k) :: eqLits a
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => eqLits a ++ eqLits b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => eqLits a
  | .st _ m a x | .ite m a x | .uf _ m a x => eqLits m ++ eqLits a ++ eqLits x
  | _ => []

/-- Every comparison of `u` with a constant in `ks` replaced by `false`. -/
def dropEqs (u : Tm) (ks : List Word) (t : Tm) : Tm :=
  ks.foldl (fun t k => replaceTm (.br .beq (.rop .add u (.lit (0 - k))) (.lit 0)) (.blit false)
    (replaceTm (.br .beq (.lit k) u) (.blit false)
      (replaceTm (.br .beq u (.lit k)) (.blit false) t))) t

/-- `u` is none of `ks`. -/
def noneOf (u : Tm) : List Word → Tm
  | [] => .blit true
  | k :: ks => .ite (.br .beq u (.lit k)) (.blit false) (noneOf u ks)

/-- Every option is `some`: their values. -/
def optAll {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: xs => (optAll xs).map (a :: ·)

theorem optAll_mem {α : Type} : ∀ {xs : List (Option α)} {ys : List α}, optAll xs = some ys →
    ∀ x ∈ xs, ∃ y ∈ ys, x = some y
  | [], _, _, _, hx => by cases hx
  | none :: _, _, h, _, _ => by cases h
  | some a :: xs, ys, h, x, hx => by
    simp only [optAll] at h
    cases hr : optAll xs with
    | none => rw [hr] at h; cases h
    | some zs =>
      rw [hr] at h; cases h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨a, List.mem_cons_self .., rfl⟩
      · obtain ⟨y, hy, e⟩ := optAll_mem hr x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

/-- A case of a split jump: the condition and `σ` at the target, if the target normalises to a
    literal. -/
def jumpLeaf (σ : Side) (c e : Tm) : Option (Tm × Side) :=
  match norm e with
  | .lit w => some (norm c, { σ with pc := some w })
  | _ => none

theorem jumpLeaf_eq (ρ : Env) {σ : Side} {c e : Tm} {r : Tm × Side} (h : jumpLeaf σ c e = some r) :
    r = (norm c, { σ with pc := some (e.W ρ) }) := by
  unfold jumpLeaf at h
  split at h
  · rename_i w hw
    cases h
    have := norm_W ρ e
    rw [hw] at this
    rw [← this]; rfl
  · cases h

/-- A target split by value: one case per constant `u` is compared with, and the rest; `none`
    unless every case's target normalises to a literal. -/
def jumpCases (t : Tm) (σ : Side) : Option (List (Tm × Side)) :=
  match t with
  | .lit w => some [(.blit true, { σ with pc := some w })]
  | t =>
    match eqLits t with
    | [] => none
    | (u, _) :: _ =>
      if u.isW then
        let ks := (((eqLits t).filter (·.1 == u)).map (·.2)).eraseDups
        optAll ((ks.map fun k => jumpLeaf σ (.br .beq u (.lit k)) (replaceTm u (.lit k) t)) ++
          [jumpLeaf σ (noneOf u ks) (dropEqs u ks t)])
      else none

theorem B_eqLit (ρ : Env) (u : Tm) (k : Word) : (Tm.br .beq u (.lit k)).B ρ = (u.W ρ == k) := rfl
theorem B_blit (ρ : Env) (b : Bool) : (Tm.blit b).B ρ = b := rfl
theorem B_ite (ρ : Env) (c a b : Tm) : (Tm.ite c a b).B ρ = if c.B ρ then a.B ρ else b.B ρ := by
  show (if (Tm.eval ρ c).B then Tm.eval ρ a else Tm.eval ρ b).B = _
  change (if c.B ρ then Tm.eval ρ a else Tm.eval ρ b).B = _
  split <;> rfl

theorem noneOf_B (ρ : Env) (u : Tm) (ks : List Word) :
    (noneOf u ks).B ρ = true ↔ ∀ k ∈ ks, u.W ρ ≠ k := by
  induction ks with
  | nil => simp [noneOf]
  | cons k ks ih =>
    simp only [noneOf, B_ite, B_eqLit, B_blit]
    by_cases h : u.W ρ = k
    · simp [h]
    · simp [h, ih]

theorem eval_eqLit_false (ρ : Env) {u : Tm} {k : Word} (h : u.W ρ ≠ k) :
    (Tm.br .beq u (.lit k)).eval ρ = (Tm.blit false).eval ρ := by
  show V.b ((Tm.eval ρ u).W == k) = V.b false
  rw [show (Tm.eval ρ u).W = u.W ρ from rfl, beq_false_of_ne h]

theorem eval_eqLit_false' (ρ : Env) {u : Tm} {k : Word} (h : u.W ρ ≠ k) :
    (Tm.br .beq (.lit k) u).eval ρ = (Tm.blit false).eval ρ := by
  show V.b (k == (Tm.eval ρ u).W) = V.b false
  rw [show (Tm.eval ρ u).W = u.W ρ from rfl, beq_false_of_ne (Ne.symm h)]

theorem eval_eqLit_false_add (ρ : Env) {u : Tm} {k : Word} (h : u.W ρ ≠ k) :
    (Tm.br .beq (.rop .add u (.lit (0 - k))) (.lit 0)).eval ρ = (Tm.blit false).eval ρ := by
  have hne : (Tm.rop .add u (.lit (0 - k))).W ρ ≠ 0 := by
    intro e
    have e' : u.W ρ + (0 - k) = 0 := e
    exact h (by bv_omega)
  show V.b ((Tm.eval ρ (.rop .add u (.lit (0 - k)))).W == (0 : Word)) = V.b false
  rw [show (Tm.eval ρ (.rop .add u (.lit (0 - k)))).W = (Tm.rop .add u (.lit (0 - k))).W ρ from rfl,
    beq_false_of_ne hne]

theorem dropEqs_eval (ρ : Env) {u : Tm} {ks : List Word} (h : ∀ k ∈ ks, u.W ρ ≠ k) (t : Tm) :
    (dropEqs u ks t).eval ρ = t.eval ρ := by
  unfold dropEqs
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons]
    rw [ih (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))]
    have hk := h k (List.mem_cons_self ..)
    rw [replaceTm_eval ρ (eval_eqLit_false_add ρ hk), replaceTm_eval ρ (eval_eqLit_false' ρ hk),
      replaceTm_eval ρ (eval_eqLit_false ρ hk)]

/-- **The cases cover the jump.** Some case's condition holds, and its side is `σ` at the
    target's value. -/
theorem jumpCases_sound (ρ : Env) {t : Tm} {σ : Side} {bs : List (Tm × Side)}
    (h : jumpCases t σ = some bs) :
    ∃ b ∈ bs, b.1.B ρ = true ∧ b.2 = { σ with pc := some (t.W ρ) } := by
  unfold jumpCases at h
  split at h
  · cases h; exact ⟨_, List.mem_singleton_self _, rfl, rfl⟩
  · split at h
    · cases h
    · rename_i u _ _ _
      split at h
      case isFalse => cases h
      rename_i hu
      have hmem := optAll_mem h
      have huW := Tm.eval_of_isW hu ρ
      by_cases hk : ∃ k ∈ (((eqLits t).filter (·.1 == u)).map (·.2)).eraseDups, u.W ρ = k
      · obtain ⟨k, hkm, hke⟩ := hk
        obtain ⟨r, hrin, hr⟩ := hmem _ (List.mem_append_left _ (List.mem_map_of_mem hkm))
        refine ⟨r, hrin, ?_⟩
        have hr' := jumpLeaf_eq ρ hr
        subst hr'
        refine ⟨by rw [norm_B, B_eqLit, hke]; exact beq_self_eq_true k, ?_⟩
        show { σ with pc := some ((replaceTm u (.lit k) t).W ρ) } = _
        rw [Tm.W, replaceTm_eval ρ (by rw [huW, hke]; rfl)]; rfl
      · have hk' : ∀ k ∈ (((eqLits t).filter (·.1 == u)).map (·.2)).eraseDups, u.W ρ ≠ k :=
          fun k hm e => hk ⟨k, hm, e⟩
        obtain ⟨r, hrin, hr⟩ := hmem _ (List.mem_append_right _ (List.mem_singleton_self _))
        refine ⟨r, hrin, ?_⟩
        have hr' := jumpLeaf_eq ρ hr
        subst hr'
        refine ⟨by rw [norm_B]; exact (noneOf_B ρ u _).mpr hk', ?_⟩
        show { σ with pc := some ((dropEqs u _ t).W ρ) } = _
        rw [Tm.W, dropEqs_eval ρ hk']; rfl

/-! ## Reads of a table the path knows

A certificate's precondition can give the bytes of a table (`ld op m (lit x) == lit v`, one fact
per entry; from the file's read-only data). `tableLd` turns a read `ld op m a` into the conditional
over those entries, `ite (a == x₀) v₀ (… (ite (a == xₙ₋₂) vₙ₋₂ vₙ₋₁))`, when the path shows that `a`
is one of the entries' addresses (`dec` refutes `noneOf a xs`, as after the bound check before a
jump through a table). `tableLd_eval`: under the path its value is the read's. -/

/-- A fact `ld op m (lit x) == lit v` (either order) as `(x, v)`. -/
def factOf (op : LdOp) (m : Tm) : Tm × Bool → Option (Word × Word)
  | (.br .beq (.ld op' m' (.lit x)) (.lit v), true) => if op' = op ∧ m' = m then some (x, v) else none
  | (.br .beq (.lit v) (.ld op' m' (.lit x)), true) => if op' = op ∧ m' = m then some (x, v) else none
  -- the normal form of `ld == v`: `ld + c == 0`, `c = -v`
  | (.br .beq (.rop .add (.ld op' m' (.lit x)) (.lit c)) (.lit 0), true) =>
    if op' = op ∧ m' = m then some (x, 0 - c) else none
  | _ => none

/-- The path's facts `ld op m (lit x) == lit v` (either order) as `(x, v)`. -/
def tableFacts (P : Path) (op : LdOp) (m : Tm) : List (Word × Word) := P.filterMap (factOf op m)

theorem factOf_sound {ρ : Env} {op : LdOp} {m : Tm} {q : Tm × Bool} {xv : Word × Word}
    (h : factOf op m q = some xv) (hb : q.1.B ρ = q.2) : loadVal op (m.M ρ) xv.1 = xv.2 := by
  unfold factOf at h
  split at h
  next op' m' x v =>
    split at h
    next hc =>
      obtain ⟨h1, h2⟩ := hc
      cases h
      have e : (loadVal op' (Tm.M ρ m') x == v) = true := hb
      rw [h1, h2] at e
      exact beq_iff_eq.mp e
    next => cases h
  next v op' m' x =>
    split at h
    next hc =>
      obtain ⟨h1, h2⟩ := hc
      cases h
      have e : (v == loadVal op' (Tm.M ρ m') x) = true := hb
      rw [h1, h2] at e
      exact (beq_iff_eq.mp e).symm
    next => cases h
  next op' m' x c =>
    split at h
    next hc =>
      obtain ⟨h1, h2⟩ := hc
      cases h
      have e : (loadVal op' (Tm.M ρ m') x + c == 0) = true := hb
      rw [h1, h2] at e
      have e' := beq_iff_eq.mp e
      show loadVal op (Tm.M ρ m) x = 0 - c
      rw [← e', BitVec.add_sub_cancel]
    next => cases h
  next => cases h

theorem tableFacts_sound {ρ : Env} {P : Path} (hP : P.Holds ρ) {op : LdOp} {m : Tm} :
    ∀ xv ∈ tableFacts P op m, loadVal op (m.M ρ) xv.1 = xv.2 := by
  intro xv hxv
  obtain ⟨q, hq, hx⟩ := List.mem_filterMap.mp hxv
  exact factOf_sound hx (hP q hq)

/-- `ite (a == x₀) v₀ (… vₙ₋₁)`: the last entry without a test. -/
def tableIte (a : Tm) : List (Word × Word) → Tm
  | [] => .lit 0
  | (x, v) :: e => if e.isEmpty then .lit v else .ite (.br .beq a (.lit x)) (.lit v) (tableIte a e)

/-- A read of a table the path gives, when the path shows the address is one of its entries. -/
def tableLd (dec : Path → Tm → Option Bool) (P : Path) (op : LdOp) (m a : Tm) : Option Tm :=
  let e := tableFacts P op m
  if e.isEmpty then none
  else if dec P (norm (noneOf a (e.map (·.1)))) == some false then some (tableIte a e) else none

theorem tableIte_W (ρ : Env) (a : Tm) (f : Word → Word) :
    ∀ e : List (Word × Word), (∀ xv ∈ e, f xv.1 = xv.2) → (∃ xv ∈ e, a.W ρ = xv.1) →
      (tableIte a e).W ρ = f (a.W ρ)
  | [], _, ⟨_, h, _⟩ => absurd h (List.not_mem_nil)
  | (x, v) :: e, hf, ⟨xv, hm, ha⟩ => by
    unfold tableIte
    by_cases he : e.isEmpty
    · simp only [he, ↓reduceIte]
      have : e = [] := List.isEmpty_iff.mp he
      subst this
      rcases List.mem_singleton.mp hm with rfl
      rw [ha, hf _ (List.mem_singleton_self _)]; rfl
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      show (if (Tm.eval ρ (.br .beq a (.lit x))).B then Tm.eval ρ (.lit v) else Tm.eval ρ (tableIte a e)).W = _
      by_cases hx : a.W ρ = x
      · have hc : (Tm.eval ρ (.br .beq a (.lit x))).B = true := beq_iff_eq.mpr hx
        simp only [hc, ↓reduceIte]; rw [hx, hf _ (List.mem_cons_self ..)]; rfl
      · have hc : (Tm.eval ρ (.br .beq a (.lit x))).B = false := beq_false_of_ne hx
        rw [hc]
        refine tableIte_W ρ a f e (fun xv h => hf xv (List.mem_cons_of_mem _ h)) ?_
        rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd ha hx
        · exact ⟨xv, hm, ha⟩

theorem tableIte_eval (ρ : Env) (a : Tm) :
    ∀ e : List (Word × Word), (tableIte a e).eval ρ = .w ((tableIte a e).W ρ)
  | [] => rfl
  | (x, v) :: e => by
    unfold tableIte
    split
    · rfl
    · show (if (Tm.eval ρ (.br .beq a (.lit x))).B then Tm.eval ρ (.lit v) else Tm.eval ρ (tableIte a e)) =
        V.w (V.W (if (Tm.eval ρ (.br .beq a (.lit x))).B then Tm.eval ρ (.lit v) else Tm.eval ρ (tableIte a e)))
      split
      · rfl
      · rw [tableIte_eval ρ a e]; rfl

/-- **A table read is the read.** -/
theorem tableLd_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) {op : LdOp} {m a t : Tm} (h : tableLd dec P op m a = some t) :
    t.eval ρ = (Tm.ld op m a).eval ρ := by
  unfold tableLd at h
  simp only at h
  split at h
  · cases h
  split at h
  case isFalse => cases h
  rename_i hd
  cases h
  have hn := hdec ρ P _ false (beq_iff_eq.mp hd) hP
  rw [norm_B] at hn
  have hin : ∃ xv ∈ tableFacts P op m, a.W ρ = xv.1 := by
    refine Classical.byContradiction fun hc => ?_
    have : (noneOf a ((tableFacts P op m).map (·.1))).B ρ = true :=
      (noneOf_B ρ a _).mpr (fun k hk e => hc (by
        obtain ⟨xv, hm, rfl⟩ := List.mem_map.mp hk
        exact ⟨xv, hm, e⟩))
    rw [hn] at this; cases this
  have hw := tableIte_W ρ a (loadVal op (m.M ρ)) _ (tableFacts_sound hP) hin
  rw [tableIte_eval, hw]; rfl

end NoCompiler.Rel
