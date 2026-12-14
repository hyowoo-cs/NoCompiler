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

/-! ### Loads within the step's own access

The fact holds for the step's access as the step begins, so a load the step itself makes inside
`[a, a + w)` may skip the stores the memory term has at a constant distance into the frame (an
argument pointer's load past the spill stores): `ldFrame` hands the instruction set's step a load
simplifier that drops them first (`dropFrame`). -/

/-- A store `[b, b + sw)` lies in `[s, s + F)`, at a constant distance from `s`. -/
def inFrameT (s : Tm) (F : Nat) (b : Tm) (sw : Nat) : Bool :=
  match ((lin b).sub (lin s)).const? with
  | some k => decide (k.toNat + sw ≤ F)
  | none => false

/-- The memory term without its stores into the frame `[s, s + F)`. -/
def dropFrame (s : Tm) (F : Nat) : Tm → Tm
  | .st w m b v => if inFrameT s F b w then dropFrame s F m else .st w (dropFrame s F m) b v
  | m => m

/-- The shape of a resolved table read (`tableIte`). -/
def isTabIte : Tm → Bool
  | .ite (.br .beq _ (.lit _)) (.lit _) _ => true
  | _ => false

/-- The load simplifier for a step whose access is `[a, a + w)`: a load inside it reads the
    memory without the frame's stores. -/
def ldFrame (ld : LdOp → Tm → Tm → Tm) (s a : Tm) (w F : Nat) : LdOp → Tm → Tm → Tm :=
  fun op m x =>
    match ((lin x).sub (lin a)).const? with
    | some j =>
      if j.toNat + op.width ≤ w ∧ w < 2 ^ 64 ∧ F < 2 ^ 64 then
        -- a table read the path gives on the memory as it is (read-only facts) stays
        let r := ld op m x
        if isTabIte r then r else ld op (dropFrame s F m) x
      else ld op m x
    | none => ld op m x

theorem writeLE_congr_at {m m' : Mem} {x : Word} (h : m x = m' x) :
    ∀ (a : Word) (v n : Nat), Machine.writeLE m a v n x = Machine.writeLE m' a v n x
  | _, _, 0 => h
  | a, v, n + 1 => by
    simp only [Machine.writeLE]
    split
    · rfl
    · exact writeLE_congr_at h _ _ n

theorem lin_dist {ρ : Env} {x y : Tm} {k : Word} (h : ((lin x).sub (lin y)).const? = some k) :
    x.W ρ = y.W ρ + k := by
  have := LinW.const?_eval (ρ := ρ) h
  rw [LinW.eval_sub, lin_eval, lin_eval] at this
  rw [← this]; bv_omega

/-- A byte outside every store into the frame reads the same without them. -/
theorem dropFrame_byte (ρ : Env) (s : Tm) (F : Nat) (X : Word)
    (hX : ∀ (k : Word) (sw : Nat), k.toNat + sw ≤ F → sw ≤ (X - (s.W ρ + k)).toNat) :
    ∀ m : Tm, m.M ρ X = (dropFrame s F m).M ρ X
  | .st w m b v => by
    have ih := dropFrame_byte ρ s F X hX m
    unfold dropFrame
    split
    · rename_i hin
      unfold inFrameT at hin
      split at hin
      · rename_i k hk
        have hb := lin_dist (ρ := ρ) hk
        rw [Tm.M_st, Machine.writeLE_other _ _ _ _ _ (by rw [hb]; exact hX k w (by simpa using hin))]
        exact ih
      · cases hin
    · rw [Tm.M_st, Tm.M_st]
      exact writeLE_congr_at ih _ _ _
  | .var _ | .hv .. | .lit _ | .rop .. | .rwop .. | .uop .. | .sh .. | .shw .. | .ld ..
  | .b2w _ | .blit _ | .br .. | .bnot _ | .mvar _ | .ite .. | .uf .. => by
    unfold dropFrame; rfl

/-- The frame's fact places a byte of the access outside every store into the frame. -/
theorem frame_out (A S J k : Word) (wa F sw i n : Nat) (hd : Disj A wa S F) (hwa : wa < 2 ^ 64)
    (hF : F < 2 ^ 64) (hj : J.toNat + n ≤ wa) (hi : i < n) (hk : k.toNat + sw ≤ F) :
    sw ≤ (A + J + BitVec.ofNat 64 i - (S + k)).toNat := by
  obtain ⟨h1, h2, h3⟩ := hd
  simp only [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 h3
  have hwa' : wa % 2 ^ 64 = wa := Nat.mod_eq_of_lt hwa
  have hF' : F % 2 ^ 64 = F := Nat.mod_eq_of_lt hF
  rw [hwa'] at h1 h3
  rw [hF'] at h2 h3
  have hA := A.isLt; have hS := S.isLt; have hJ := J.isLt; have hK := k.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases h3 with h3 | h3 <;> omega

theorem ldFrame_ok {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {s a : Tm} {w F : Nat}
    (hld : ∀ op m x, (ld op m x).eval ρ = (Tm.ld op m x).eval ρ) (hd : Disj (a.W ρ) w (s.W ρ) F) :
    ∀ op m x, (ldFrame ld s a w F op m x).eval ρ = (Tm.ld op m x).eval ρ := by
  intro op m x
  unfold ldFrame
  split
  · rename_i j hj
    split
    · rename_i hc
      obtain ⟨hjw, hw, hF⟩ := hc
      simp only
      split
      · exact hld op m x
      rw [hld]
      have hx := lin_dist (ρ := ρ) hj
      simp only [Tm.eval, Tm.eval_M, Tm.eval_W]
      congr 1; apply loadVal_congr
      apply Machine.readLE_congr
      intro i hi
      exact (dropFrame_byte ρ s F _ (fun k sw hk => by
        rw [hx]; exact frame_out _ _ _ _ _ _ _ _ _ hd hw hF hjw hi hk) m).symm
    · exact hld op m x
  · exact hld op m x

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
def Isa.framed (I : Isa Img DomT) (wrT : Img → Word → Side → Option (Tm × Nat)) (F : Nat)
    (fact : Img → Word → Bool := fun _ _ => true) : Isa Img DomT :=
  { I with sym := fun c ld p σ =>
      match wrT c p σ with
      | some (a, w) =>
        -- the access's disjointness as a path fact only where `fact` asks for it (a store, which
        -- later reads of the frame are resolved past); a load needs it only for its own read
        if fact c p then
          addFact (disjT a w (get σ I.sp) F) (I.sym c (ldFrame ld (get σ I.sp) a w F) p σ)
        else I.sym c (ldFrame ld (get σ I.sp) a w F) p σ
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
theorem Sym.framed {M : Mach Img DomT} {I : Isa Img DomT} (hI : Sym M I) (S : FrameSpec M I) (F : Nat)
    (fact : Img → Word → Bool := fun _ _ => true) :
    Sym (M.framed I.sp S.wr F) (I.framed S.wrT F fact) where
  ra_lt := hI.ra_lt
  sp_lt := hI.sp_lt
  inDom_iff := hI.inDom_iff
  cutOk_sound := hI.cutOk_sound
  sound := by
    intro c ld ρ σ s s' p hld hr hp hret hu hstep
    show Covers M I.ra ρ s' (match S.wrT c p σ with
      | some (a, w) =>
        if fact c p then
          addFact (disjT a w (get σ I.sp) F) (I.sym c (ldFrame ld (get σ I.sp) a w F) p σ)
        else I.sym c (ldFrame ld (get σ I.sp) a w F) p σ
      | none => I.sym c ld p σ)
    cases hw : S.wrT c p σ with
    | none => exact hI.sound c ld ρ σ s s' p hld hr hp hret hu hstep.1
    | some aw =>
      obtain ⟨a, w⟩ := aw
      have hd := hstep.2 _ _ (S.wrT_sound c p σ s ρ a w hw hr hp)
      have hsp : (get σ I.sp).W ρ = M.reg s I.sp := Rep.get hr hI.sp_lt
      rw [← hsp] at hd
      simp only
      split
      case isFalse => exact hI.sound c _ ρ σ s s' p (ldFrame_ok hld hd) hr hp hret hu hstep.1
      apply covers_addFact _
        (hI.sound c _ ρ σ s s' p (ldFrame_ok hld hd) hr hp hret hu hstep.1)
      rw [disjT_B]
      exact hd
  calls_ok := hI.calls_ok
  xget_sound := hI.xget_sound
  atCut_sound := hI.atCut_sound
  memFacts_sound := hI.memFacts_sound

end

end NoCompiler.Rel.Gen
