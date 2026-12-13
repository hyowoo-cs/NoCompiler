import NoCompiler.Rel.Symbolic.Exec

/-! The soundness conditions on a path decision and on the load simplifier, over the symbolic
terms alone (no machine): what a decision procedure (`DecSound`) and a load simplifier
(`LdSound`) must satisfy, and the base decision `Path.lookup`. -/
namespace NoCompiler.Rel

/-- The conditions of a path hold. -/
def Path.Holds (ρ : Env) (P : Path) : Prop := ∀ q ∈ P, q.1.B ρ = q.2

/-- A decision procedure for conditions under a path is sound. -/
def DecSound (dec : Path → Tm → Option Bool) : Prop :=
  ∀ ρ P c b, dec P c = some b → P.Holds ρ → c.B ρ = b

theorem litOf_B (ρ : Env) : ∀ c : Tm, c.B ρ = ((litOf c).1.B ρ == (litOf c).2)
  | .bnot c => by
    simp only [litOf, show (Tm.bnot c).B ρ = !(c.B ρ) from rfl]; rw [litOf_B ρ c]
    cases (litOf c).1.B ρ <;> cases (litOf c).2 <;> rfl
  | .var _ | .hv .. | .lit _ | .rop .. | .rwop .. | .uop .. | .sh .. | .shw .. | .ld .. | .b2w _
  | .blit _ | .br .. | .mvar _ | .st .. | .ite .. | .uf .. => by simp [litOf]

theorem lookup_sound : DecSound Path.lookup := by
  intro ρ P c b h hP
  unfold Path.lookup at h
  split at h
  · cases h; rfl
  · simp only at h
    split at h
    · rename_i q hq; cases h
      have hm := List.mem_of_find?_eq_some hq
      have he := List.find?_some hq
      simp only [beq_iff_eq] at he
      rw [litOf_B, ← he, hP q hm]
    · cases h

/-- The load simplifier keeps a load's value under the path. -/
def LdSound (f : Path → LdOp → Tm → Tm → Tm) : Prop :=
  ∀ ρ P op m a, P.Holds ρ → (f P op m a).eval ρ = (Tm.ld op m a).eval ρ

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

end NoCompiler.Rel
