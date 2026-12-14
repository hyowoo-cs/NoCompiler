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

/-- The smallest of `x :: xs`. -/
def minW (x : Word) (xs : List Word) : Word :=
  xs.foldl (fun m y => if y.toNat < m.toNat then y else m) x

/-- The entries are `b + i·w` for every `i < n` (`b` the smallest, `n` the count, `w` a power of two
    up to 8): a table `covers` can bound. -/
def full (w : Nat) : List Word → Bool
  | [] => false
  | x :: rest =>
    (w == 1 || w == 2 || w == 4 || w == 8) && decide (((x :: rest).length - 1) * w < 2 ^ 64) &&
      (List.range (x :: rest).length).all
        (fun i => (x :: rest).contains (minW x rest + BitVec.ofNat 64 (i * w)))

/-- The condition of a split jump's last case, `u` none of `ks`: for a `full` range of
    constants the one comparison `u - b > n - 1`; for one with step `w` (2, 4 or 8) that or
    `u - b` not a multiple of `w`; else one disequality per constant (`noneOf`). -/
def restOf (u : Tm) (ks : List Word) : Tm :=
  match ks with
  | x :: r =>
    let d : Tm := .rop .sub u (.lit (minW x r))
    if full 1 (x :: r) then .br .bltu (.lit (BitVec.ofNat 64 ((x :: r).length - 1))) d
    else match [2, 4, 8].find? (fun w => full w (x :: r)) with
      | some w => .ite (.br .bltu (.lit (BitVec.ofNat 64 (((x :: r).length - 1) * w))) d) (.blit true)
          (.bnot (.br .beq (.rop .and d (.lit (BitVec.ofNat 64 (w - 1)))) (.lit 0)))
      | none => noneOf u (x :: r)
  | [] => noneOf u []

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
          [jumpLeaf σ (restOf u ks) (dropEqs u ks t)])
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

theorem mod_of_and {D : Word} {k : Nat} (hk : k ≤ 3)
    (h : D &&& BitVec.ofNat 64 (2 ^ k - 1) = 0) : D.toNat % 2 ^ k = 0 := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hk
    omega), Nat.and_two_pow_sub_one_eq_mod] at h2
  simpa using h2

/-- In a `full` table with step `w`, an offset from the smallest entry within the range and a
    multiple of `w` gives an entry. -/
theorem full_mem {w : Nat} {x : Word} {r : List Word} (hf : full w (x :: r) = true) {D : Word}
    (hle : D.toNat ≤ ((x :: r).length - 1) * w) (hmod : D.toNat % w = 0) :
    minW x r + D ∈ x :: r := by
  unfold full at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, List.contains_iff_mem] at hf
  obtain ⟨⟨hw, _⟩, hall⟩ := hf
  have hwpos : 0 < w := by rcases hw with ((h1 | h1) | h1) | h1 <;> omega
  have hpos : 0 < (x :: r).length := by simp
  have hi : D.toNat / w < (x :: r).length := by
    have := Nat.div_le_div_right (c := w) hle
    rw [Nat.mul_div_cancel _ hwpos] at this
    omega
  have hm := hall _ hi
  have heq : BitVec.ofNat 64 (D.toNat / w * w) = D := by
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  rwa [heq] at hm

theorem full_bound {w : Nat} {xs : List Word} (hf : full w xs = true) : (xs.length - 1) * w < 2 ^ 64 := by
  match xs, hf with
  | x :: r, hf =>
    unfold full at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    exact hf.1.2

theorem full_pow {w : Nat} {xs : List Word} (hf : full w xs = true) :
    w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by
  match xs, hf with
  | x :: r, hf =>
    unfold full at hf
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
    omega

theorem restOf_B (ρ : Env) {u : Tm} {ks : List Word} (h : ∀ k ∈ ks, u.W ρ ≠ k) :
    (restOf u ks).B ρ = true := by
  unfold restOf
  split
  · rename_i x r
    simp only
    -- `u` in the range (`¬ (n-1)·w < u - b`) and a multiple of `w` would make it an entry
    have key : ∀ w, full w (x :: r) = true → (u.W ρ - minW x r).toNat ≤ ((x :: r).length - 1) * w →
        (u.W ρ - minW x r).toNat % w = 0 → False := fun w hf hle hmod => by
      have hm := full_mem hf hle hmod
      rw [BitVec.add_comm, BitVec.sub_add_cancel] at hm
      exact h _ hm rfl
    have hult : ∀ w, full w (x :: r) = true →
        ¬ (BitVec.ofNat 64 (((x :: r).length - 1) * w)).ult (u.W ρ - minW x r) = true →
        (u.W ρ - minW x r).toNat ≤ ((x :: r).length - 1) * w := fun w hf hc => by
      rw [Bool.not_eq_true, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (full_bound hf)] at hc
      omega
    split
    · rename_i hf
      show evalBr .bltu (BitVec.ofNat 64 ((x :: r).length - 1)) (u.W ρ - minW x r) = true
      simp only [evalBr]
      refine Classical.byContradiction fun hc => ?_
      have := hult 1 hf (by rw [Nat.mul_one]; exact hc)
      exact key 1 hf this (Nat.mod_one _)
    · split
      · rename_i w hw
        have hf : full w (x :: r) = true := by simpa using List.find?_some hw
        rw [B_ite]
        split
        · rfl
        · rename_i hc
          show (!evalBr .beq ((u.W ρ - minW x r) &&& BitVec.ofNat 64 (w - 1)) 0) = true
          simp only [evalBr, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
          intro hz
          have hle := hult w hf (by simpa [Tm.B, Tm.eval, evalBr, evalR] using hc)
          rcases full_pow hf with h1 | h1 | h1 | h1 <;> subst h1
          · exact key 1 hf hle (Nat.mod_one _)
          · exact key 2 hf hle (mod_of_and (k := 1) (by decide) hz)
          · exact key 4 hf hle (mod_of_and (k := 2) (by decide) hz)
          · exact key 8 hf hle (mod_of_and (k := 3) (by decide) hz)
      · exact (noneOf_B ρ u _).mpr h
  · exact (noneOf_B ρ u _).mpr h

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
        refine ⟨by rw [norm_B]; exact restOf_B ρ hk', ?_⟩
        show { σ with pc := some ((dropEqs u _ t).W ρ) } = _
        rw [Tm.W, dropEqs_eval ρ hk']; rfl

/-! ## Reads of a table the path knows

A certificate's precondition can give the bytes of a table (`ld op m (lit x) == lit v`, one fact
per entry; from the file's read-only data). `tableLd` turns a read `ld op m a` into the conditional
over those entries, `ite (a == x₀) v₀ (… (ite (a == xₙ₋₁) vₙ₋₁ 0))`, when the path shows that `a`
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

/-- `ite (a == x₀) v₀ (… (ite (a == xₙ₋₁) vₙ₋₁ 0))`: every entry tested (a jump through it splits
    into one case per entry, and the case of none is refuted with the bound check), the default
    unused (`tableLd` builds it only when the address is one of the entries). -/
def tableIte (a : Tm) : List (Word × Word) → Tm
  | [] => .lit 0
  | (x, v) :: e => .ite (.br .beq a (.lit x)) (.lit v) (tableIte a e)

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
    show (if (Tm.eval ρ (.br .beq a (.lit x))).B then Tm.eval ρ (.lit v) else Tm.eval ρ (tableIte a e)) =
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

/-- `a` is one of `xs`, shown with two simple queries instead of one disequality per entry
    (`noneOf`): the path bounds `a - b` by `(n - 1)·w` (`b` the smallest entry, `n` the count) and
    makes it a multiple of `w` (a power of two up to 8), and `xs` holds every `b + i·w`, `i < n`. -/
def covers (dec : Path → Tm → Option Bool) (P : Path) (a : Tm) (w : Nat) : List Word → Bool
  | [] => false
  | x :: rest =>
    let xs := x :: rest
    let b := minW x rest
    let n := xs.length
    let d : Tm := .rop .sub a (.lit b)
    (w == 1 || w == 2 || w == 4 || w == 8) && decide ((n - 1) * w < 2 ^ 64) &&
      (List.range n).all (fun i => xs.contains (b + BitVec.ofNat 64 (i * w))) &&
      dec P (norm (.br .bltu (.lit (BitVec.ofNat 64 ((n - 1) * w))) d)) == some false &&
      (w == 1 || dec P (norm (.br .beq (.rop .and d (.lit (BitVec.ofNat 64 (w - 1)))) (.lit 0)))
        == some true)

theorem covers_mem {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) {a : Tm} {w : Nat} {xs : List Word} (h : covers dec P a w xs = true) :
    a.W ρ ∈ xs := by
  match xs, h with
  | x :: rest, h =>
  unfold covers at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hw, hn⟩, hall⟩, hb⟩, hal⟩ := h
  have hb' := hdec ρ P _ false hb hP
  rw [norm_B] at hb'
  generalize hn' : (x :: rest).length = n at hn hall hb'
  generalize hbase : minW x rest = b at hall hb' hal
  have hle : (a.W ρ - b).toNat ≤ (n - 1) * w := by
    have : ¬ (BitVec.ofNat 64 ((n - 1) * w)).ult (a.W ρ - b) := by
      simpa [Tm.B, Tm.eval, evalBr, evalR] using hb'
    rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
    simpa using this
  have hmod : (a.W ρ - b).toNat % w = 0 := by
    rcases hal with h1 | hal
    · subst h1; exact Nat.mod_one _
    · have ha' := hdec ρ P _ true hal hP
      rw [norm_B] at ha'
      have hz : (a.W ρ - b) &&& BitVec.ofNat 64 (w - 1) = 0 := by
        simpa [Tm.B, Tm.eval, evalBr, evalR] using ha'
      rcases hw with ((h1 | h1) | h1) | h1 <;> subst h1
      · exact Nat.mod_one _
      · exact mod_of_and (k := 1) (by decide) hz
      · exact mod_of_and (k := 2) (by decide) hz
      · exact mod_of_and (k := 3) (by decide) hz
  have hwpos : 0 < w := by rcases hw with ((h1 | h1) | h1) | h1 <;> omega
  have hn0 : 0 < n := by rw [← hn']; simp
  have hi : (a.W ρ - b).toNat / w < n := by
    have := Nat.div_le_div_right (c := w) hle
    rw [Nat.mul_div_cancel _ hwpos] at this
    omega
  have hmem := hall _ hi
  have heq : BitVec.ofNat 64 ((a.W ρ - b).toNat / w * w) = a.W ρ - b := by
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  rw [heq, BitVec.add_comm b, BitVec.sub_add_cancel] at hmem
  exact hmem

/-- `tableLd` with the table's facts `Fs` apart from the path `P` the bound is decided under (the
    facts need not burden the decider's other queries). The address is one of the table's entries:
    for a `full` table by `covers` alone (two simple queries; a load elsewhere, as an object's
    field, fails them at once), else by `noneOf` (one disequality per entry). -/
def tableLdF (dec : Path → Tm → Option Bool) (P Fs : Path) (op : LdOp) (m a : Tm) : Option Tm :=
  let e := tableFacts Fs op m
  if e.isEmpty then none
  else if (full op.width (e.map (·.1)) && covers dec P a op.width (e.map (·.1))) ||
      (!full op.width (e.map (·.1)) && dec P (norm (noneOf a (e.map (·.1)))) == some false) then
    some (tableIte a e) else none

theorem tableLdF_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P Fs : Path} {ρ : Env}
    (hP : P.Holds ρ) (hF : Fs.Holds ρ) {op : LdOp} {m a t : Tm} (h : tableLdF dec P Fs op m a = some t) :
    t.eval ρ = (Tm.ld op m a).eval ρ := by
  unfold tableLdF at h
  simp only at h
  split at h
  · cases h
  split at h
  case isFalse => cases h
  rename_i hd
  cases h
  have hin : ∃ xv ∈ tableFacts Fs op m, a.W ρ = xv.1 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hd
    rcases hd with ⟨_, hc⟩ | ⟨_, hd⟩
    · obtain ⟨xv, hm, he⟩ := List.mem_map.mp (covers_mem hdec hP hc)
      exact ⟨xv, hm, he.symm⟩
    have hn := hdec ρ P _ false (beq_iff_eq.mp hd) hP
    rw [norm_B] at hn
    refine Classical.byContradiction fun hc => ?_
    have : (noneOf a ((tableFacts Fs op m).map (·.1))).B ρ = true :=
      (noneOf_B ρ a _).mpr (fun k hk e => hc (by
        obtain ⟨xv, hm, rfl⟩ := List.mem_map.mp hk
        exact ⟨xv, hm, e⟩))
    rw [hn] at this; cases this
  have hw := tableIte_W ρ a (loadVal op (m.M ρ)) _ (tableFacts_sound hF) hin
  rw [tableIte_eval, hw]; rfl

end NoCompiler.Rel
