import NoCompiler.Rel.Checker.Gen.Sound

/-!
# A private stack frame (`frame F`)

An assumption about the runs, stated in their steps (`Mach.framed`): an instruction that writes
memory through a base register other than the stack pointer writes bytes `[a, a + w)` that do not
meet `[sp, sp + F)`, sp as the instruction finds it, and neither range wraps. Once a prologue has
lowered sp by `F`, `[sp, sp + F)` is the function's own frame, where it saved the return address
and the callee-saved registers. The calling convention gives it (no pointer the caller passes
points into a frame the call has just made); the checker cannot see it.

Each instruction set says which instructions those are and where they write (`FrameSpec`). Its
symbolic step, `Isa.framed`, then adds the fact to the path (as the certificate's `sep` states
one), so a reload from the frame can pass the stores through the arguments' pointers.
`Sym.framed`: the framed step is sound for the framed machine.
-/
namespace NoCompiler.Rel.Gen

/-- `[a, a + w)` and `[b, b + l)` neither wrap nor overlap (the certificate's `sep`). -/
def Disj (a : Word) (w : Nat) (b : Word) (l : Nat) : Prop :=
  a ≤ a + BitVec.ofNat 64 w ∧ b ≤ b + BitVec.ofNat 64 l ∧
    (a + BitVec.ofNat 64 w ≤ b ∨ b + BitVec.ofNat 64 l ≤ a)

/-- `a ≤ b` unsigned, as a condition (the certificate's `<=u`). -/
def uleT (a b : Tm) : Tm := .bnot (.br .bltu b a)

/-- `Disj` as a condition (the certificate's `sep`). -/
def disjT (a : Tm) (w : Nat) (b : Tm) (l : Nat) : Tm :=
  let aw := Tm.rop .add a (.lit (BitVec.ofNat 64 w))
  let bl := Tm.rop .add b (.lit (BitVec.ofNat 64 l))
  .ite (uleT a aw) (.ite (uleT b bl) (.ite (uleT aw b) (.blit true) (uleT bl a)) (.blit false))
    (.blit false)

theorem uleT_B (ρ : Env) (a b : Tm) : (uleT a b).B ρ = true ↔ a.W ρ ≤ b.W ρ := by
  simp only [uleT, Tm.B, Tm.eval, V.B_b, Tm.eval_W, evalBr, BitVec.ult, Bool.not_eq_true',
    BitVec.le_def]
  by_cases h : (Tm.W ρ b).toNat < (Tm.W ρ a).toNat <;> simp [h] <;> omega

theorem B_ite (ρ : Env) (c x y : Tm) : (Tm.ite c x y).B ρ = if c.B ρ then x.B ρ else y.B ρ := by
  simp only [Tm.B, Tm.eval]
  split <;> simp_all

theorem disjT_B (ρ : Env) (a : Tm) (w : Nat) (b : Tm) (l : Nat) :
    (disjT a w b l).B ρ = true ↔ Disj (a.W ρ) w (b.W ρ) l := by
  have h1 := uleT_B ρ a (Tm.rop .add a (.lit (BitVec.ofNat 64 w)))
  have h2 := uleT_B ρ b (Tm.rop .add b (.lit (BitVec.ofNat 64 l)))
  have h3 := uleT_B ρ (Tm.rop .add a (.lit (BitVec.ofNat 64 w))) b
  have h4 := uleT_B ρ (Tm.rop .add b (.lit (BitVec.ofNat 64 l))) a
  simp only [Tm.W_rop, Tm.W_lit, evalR] at h1 h2 h3 h4
  have hb : ∀ x : Bool, (Tm.blit x).B ρ = x := fun _ => rfl
  simp only [disjT, B_ite, hb, Disj]
  cases e1 : (uleT a (Tm.rop .add a (.lit (BitVec.ofNat 64 w)))).B ρ <;>
    cases e2 : (uleT b (Tm.rop .add b (.lit (BitVec.ofNat 64 l)))).B ρ <;>
    cases e3 : (uleT (Tm.rop .add a (.lit (BitVec.ofNat 64 w))) b).B ρ <;>
    cases e4 : (uleT (Tm.rop .add b (.lit (BitVec.ofNat 64 l))) a).B ρ <;>
    simp_all

/-- A condition joined to every case of a step's result. -/
def addFact (c : Tm) : Res → Res
  | .next σ => .cases [(c, σ)]
  | .fork d t f => .cases [(.ite c d (.blit false), t), (.ite c (.bnot d) (.blit false), f)]
  | .cases bs => .cases (bs.map fun b => (.ite c b.1 (.blit false), b.2))
  | r => r

section
variable {Img DomT : Type}

/-- Where an instruction set's steps write through a base register other than sp. -/
structure FrameSpec (M : Mach Img DomT) (I : Isa Img DomT) where
  /-- The bytes the step from `s` writes through a base register other than sp (`none`: it
      writes no memory that way). -/
  wr : Img → M.S → Option (Word × Nat)
  /-- The same at `p` on a symbolic state: the address as a term. -/
  wrT : Img → Word → Side → Option (Tm × Nat)
  wrT_sound : ∀ (c : Img) (p : Word) (σ : Side) (s : M.S) (ρ : Env) (a : Tm) (w : Nat),
    wrT c p σ = some (a, w) → Rep M I.ra ρ σ s → σ.pc = some p → wr c s = some (a.W ρ, w)

/-- The machine whose steps keep the frame: a write through a base other than sp misses
    `[sp, sp + F)`. -/
def Mach.framed (M : Mach Img DomT) (sp : Nat) (wr : Img → M.S → Option (Word × Nat)) (F : Nat) :
    Mach Img DomT :=
  { M with step := fun c s s' => M.step c s s' ∧ ∀ a w, wr c s = some (a, w) → Disj a w (M.reg s sp) F }

/-- The symbolic step with the frame's fact at those writes. -/
def Isa.framed (I : Isa Img DomT) (wrT : Img → Word → Side → Option (Tm × Nat)) (F : Nat) :
    Isa Img DomT :=
  { I with sym := fun c ld p σ =>
      match wrT c p σ with
      | some (a, w) => addFact (disjT a w (get σ I.sp) F) (I.sym c ld p σ)
      | none => I.sym c ld p σ }

theorem covers_addFact {M : Mach Img DomT} {ra : Nat} {ρ : Env} {s' : M.S} {c : Tm} {r : Res}
    (hc : c.B ρ = true) (h : Covers M ra ρ s' r) : Covers M ra ρ s' (addFact c r) := by
  cases r with
  | next σ => exact ⟨(c, σ), List.mem_singleton_self _, hc, h⟩
  | fork d t f =>
    rcases h with ⟨hd, ht⟩ | ⟨hd, hf⟩
    · exact ⟨_, List.mem_cons_self .., by rw [B_ite, hc, hd]; rfl, ht⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        by rw [B_ite, hc]; show (!(d.B ρ)) = true; rw [hd]; rfl, hf⟩
  | dead => exact h
  | stuck => exact h
  | cases bs =>
    obtain ⟨b, hb, hbc, hr⟩ := h
    exact ⟨_, List.mem_map_of_mem hb, by rw [B_ite, hc, hbc]; rfl, hr⟩

/-- **The framed step is sound for the framed machine.** -/
theorem Sym.framed {M : Mach Img DomT} {I : Isa Img DomT} (hI : Sym M I) (S : FrameSpec M I) (F : Nat) :
    Sym (M.framed I.sp S.wr F) (I.framed S.wrT F) where
  ra_lt := hI.ra_lt
  sp_lt := hI.sp_lt
  inDom_iff := hI.inDom_iff
  cutOk_sound := hI.cutOk_sound
  sound := by
    intro c ld ρ σ s s' p hld hr hp hret hu hstep
    have hcov := hI.sound c ld ρ σ s s' p hld hr hp hret hu hstep.1
    show Covers M I.ra ρ s' (match S.wrT c p σ with
      | some (a, w) => addFact (disjT a w (get σ I.sp) F) (I.sym c ld p σ)
      | none => I.sym c ld p σ)
    cases hw : S.wrT c p σ with
    | none => exact hcov
    | some aw =>
      obtain ⟨a, w⟩ := aw
      apply covers_addFact _ hcov
      have hd := hstep.2 _ _ (S.wrT_sound c p σ s ρ a w hw hr hp)
      rw [disjT_B, Rep.get hr hI.sp_lt]
      exact hd
  calls_ok := hI.calls_ok
  xget_sound := hI.xget_sound
  atCut_sound := hI.atCut_sound

end

end NoCompiler.Rel.Gen
