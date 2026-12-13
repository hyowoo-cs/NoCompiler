import NoCompiler.ISA.AArch64.Rel.Spec
import NoCompiler.ISA.AArch64.Lowering.Flow

/-!
# Out-of-place replacement: the right side over two ranges (entry jump + placed code)

A candidate that does not fit the original's slot is placed elsewhere (unused text, a new
segment) at `T`; the slot's first word becomes the jump `b T`. The function a caller enters at
the original entry `e` is then the code of two images, both in memory: `cJ` (the jump, one word at
`e`) and `cR` (the placed code), run inside the domain `(e, 4) :: DR`. `PlacedEquiv` is
`PartialEquiv` with that right side: a step is an instruction of either image (`Step2`), both
sides entered in the same state at `e`.

`placedEquiv_of_jump`: the relational checker's theorem for the placed code entered at `T`
(`PartialEquiv cL DL e cR DR T`) and a decidable check of the jump (`jumpOk`: `cJ` is one `b` from
`e` to `T`, `e` is in `DL`, outside `DR`, and no word of `cR` covers `[e, e + 4)`) give
`PlacedEquiv`. A right run that came back to `e` would end the placed code's run at `e`, inside
`DL`, where the left run cannot end: the observation (same pc, both running) excludes it.
-/
namespace NoCompiler.ISA.AArch64.Rel

open NoCompiler

/-- A step of the right side of an out-of-place replacement: an instruction of the jump's image
    or of the placed code's image. -/
def Step2 (cJ cR : Code) (P : Perm) (s t : Arm64.State) : Prop :=
  NoCompiler.ISA.AArch64.Step cJ P s t ∨ NoCompiler.ISA.AArch64.Step cR P s t

/-- Partial equivalence of the function at `e` in `cL` and the out-of-place replacement entered at
    the same `e`: the jump `cJ` there, the placed code `cR` in `DR`. -/
def PlacedEquiv (cL : Code) (DL : Dom) (e : Word) (cJ cR : Code) (DR : Dom)
    (pre : Arm64.State → Prop) (o : Obs) : Prop :=
  Core.PartialEquiv (NoCompiler.ISA.AArch64.Step cL Perm.top) (NoCompiler.ISA.AArch64.InD DL)
    (Step2 cJ cR Perm.top) (NoCompiler.ISA.AArch64.InD ((e, 4) :: DR))
    (fun s => s) (fun s => s) (fun s => s.pc = e ∧ RelEntry DL ((e, 4) :: DR) s ∧ pre s) o.Eq

/-- The jump `b` from `e` to `T` is `cJ`'s only word; `e` is the left entry (in `DL`), outside
    `DR`, and `cR` has no instruction at `e`, `e + 1`, `e + 2`, `e + 3`. -/
def jumpOk (cJ cR : Code) (DL DR : Dom) (e T : Word) : Bool :=
  cJ.base == e && cJ.words.size == 1 &&
    (match instrAt cJ e with
     | some (.b off) => e + off == T
     | _ => false) &&
    (extAt cJ e).isNone && decide (DL.mem e) && !decide (DR.mem e) &&
    (List.range 4).all fun k => (cR.fetch (e + BitVec.ofNat 64 k)).isNone

private theorem fetch_single {c : Code} {pc : Word} {w : BitVec 32} (hs : c.words.size = 1)
    (h : c.fetch pc = some w) : pc = c.base := by
  unfold Code.fetch at h
  dsimp only at h
  split at h
  · rename_i hal
    have hlt : (pc - c.base).toNat / 4 < c.words.size := by
      refine Classical.byContradiction fun hn => ?_
      rw [Array.getElem?_eq_none (by omega)] at h; cases h
    have h0 : (pc - c.base).toNat = 0 := by omega
    have : pc - c.base = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
    bv_omega
  · cases h

private theorem no_step {c : Code} {P : Perm} {s t : Arm64.State} (h : c.fetch s.pc = none) :
    ¬ NoCompiler.ISA.AArch64.Step c P s t := by
  intro st
  cases st with
  | exec _ hi _ _ => simp [instrAt, h] at hi
  | ext _ hi _ _ => simp [extAt, h] at hi
  | svc _ hi _ _ => simp [instrAt, h] at hi

private theorem fetch_of_instr {c : Code} {pc : Word} {i : Arm64.Instr} (h : instrAt c pc = some i) :
    ∃ w, c.fetch pc = some w := by
  unfold instrAt at h
  cases hf : c.fetch pc with
  | none => simp [hf] at h
  | some w => exact ⟨w, rfl⟩

private theorem fetch_of_ext {c : Code} {pc : Word} {i : NoCompiler.ISA.AArch64.Ext.Instr}
    (h : extAt c pc = some i) : ∃ w, c.fetch pc = some w := by
  unfold extAt at h
  cases hf : c.fetch pc with
  | none => simp [hf] at h
  | some w => exact ⟨w, rfl⟩

/-- Only `pc = cJ.base` has an instruction of a one-word image. -/
private theorem no_stepJ {cJ : Code} {P : Perm} {s t : Arm64.State} (hs : cJ.words.size = 1)
    (hpc : s.pc ≠ cJ.base) : ¬ NoCompiler.ISA.AArch64.Step cJ P s t := by
  apply no_step
  cases hf : cJ.fetch s.pc with
  | none => rfl
  | some w => exact absurd (fetch_single hs hf) hpc

private theorem mem_cons {e x : Word} {D : Dom} :
    Machine.Dom.mem ((e, 4) :: D) x ↔ (x - e).toNat < 4 ∨ D.mem x := by
  simp [Machine.Dom.mem]

private theorem jumpOk_parts {cJ cR : Code} {DL DR : Dom} {e T : Word}
    (ok : jumpOk cJ cR DL DR e T = true) :
    cJ.base = e ∧ cJ.words.size = 1 ∧ (∃ off, instrAt cJ e = some (.b off) ∧ e + off = T) ∧
      extAt cJ e = none ∧ DL.mem e ∧ ¬ DR.mem e ∧
      ∀ k, k < 4 → cR.fetch (e + BitVec.ofNat 64 k) = none := by
  unfold jumpOk at ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, Option.isNone_iff_eq_none, List.all_eq_true, List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨⟨hb, hs⟩, hj⟩, hx⟩, hl⟩, hr⟩, hk⟩ := ok
  refine ⟨hb, hs, ?_, hx, hl, hr, hk⟩
  cases hi : instrAt cJ e with
  | none => simp [hi] at hj
  | some i =>
    cases i with
    | b off => exact ⟨off, rfl, by simpa [hi] using hj⟩
    | _ => simp [hi] at hj

/-- The jump's step: from `e`, running, the only step goes to `s.setPC T`. -/
private theorem jump_step {cJ cR : Code} {DL DR : Dom} {e T : Word} {s t : Arm64.State}
    (ok : jumpOk cJ cR DL DR e T = true) (hpc : s.pc = e) (hs : s.status = .Running)
    (st : Step2 cJ cR Perm.top s t) : t = s.setPC T := by
  obtain ⟨_, _, ⟨off, hi, hT⟩, hx, _, _, hk⟩ := jumpOk_parts ok
  rcases st with st | st
  · cases st with
    | exec _ hi' _ _ =>
      rw [hpc, hi] at hi'
      cases hi'
      have hf : NoCompiler.ISA.AArch64.Lowering.checkFlow (.b off) s.pc T = true := by
        rw [NoCompiler.ISA.AArch64.Lowering.checkFlow_b, hpc, hT]; exact beq_self_eq_true _
      exact (NoCompiler.ISA.AArch64.Lowering.checkFlow_sound hs Perm.top hf).2
    | ext _ hi' _ _ => rw [hpc, hx] at hi'; cases hi'
    | svc _ hi' _ _ => rw [hpc, hi] at hi'; cases hi'
  · exact absurd st (no_step (by simpa [hpc] using hk 0 (by decide)))

/-- A run of the two images inside `(e, 4) :: DR` is a run of the placed code inside `DR`, or
    one that reached `e` (running) first. -/
private theorem run_split {cJ cR : Code} {DL DR : Dom} {e T : Word}
    (ok : jumpOk cJ cR DL DR e T = true) {a b : Arm64.State}
    (run : Core.Run (Step2 cJ cR Perm.top) (NoCompiler.ISA.AArch64.InD ((e, 4) :: DR)) a b) :
    Run cR DR a b ∨ ∃ x, Run cR DR a x ∧ x.pc = e ∧ x.status = .Running := by
  obtain ⟨hb, hs, _, _, _, hr, hk⟩ := jumpOk_parts ok
  induction run with
  | done h =>
    refine .inl (.done fun hin => h ⟨mem_cons.mpr (.inr hin.1), hin.2⟩)
  | @step u v _ hin st _ ih =>
    by_cases hu : NoCompiler.ISA.AArch64.InD DR u
    · have hne : u.pc ≠ cJ.base := fun h => hr (hb ▸ h ▸ hu.1)
      have stR : NoCompiler.ISA.AArch64.Step cR Perm.top u v := by
        rcases st with st | st
        · exact absurd st (no_stepJ hs hne)
        · exact st
      rcases ih with r | ⟨x, r, hx⟩
      · exact .inl (.step hu stR r)
      · exact .inr ⟨x, .step hu stR r, hx⟩
    · have hdr : ¬ DR.mem u.pc := fun h => hu ⟨h, hin.2⟩
      have hlt : (u.pc - e).toNat < 4 := by
        rcases mem_cons.mp hin.1 with h | h
        · exact h
        · exact absurd h hdr
      by_cases he : u.pc = e
      · exact .inr ⟨u, .done hu, he, hin.2⟩
      · exfalso
        have hpc : u.pc = e + BitVec.ofNat 64 (u.pc - e).toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
        rcases st with st | st
        · exact no_stepJ hs (hb ▸ he) st
        · exact no_step (by rw [hpc]; exact hk _ hlt) st

private theorem run_end {c : Code} {D : Dom} {a b : Arm64.State} (run : Run c D a b) :
    ¬ NoCompiler.ISA.AArch64.InD D b := by
  induction run with
  | done h => exact h
  | step _ _ _ ih => exact ih

/-- **Out-of-place replacement, function level**: the checked equivalence of the placed code at
    `T` and the checked jump `e → T` give the equivalence of the function entered at `e`. -/
theorem placedEquiv_of_jump {cL cJ cR : Code} {DL DR : Dom} {e T : Word}
    {pre : Arm64.State → Prop} {o : Obs}
    (h : PartialEquiv cL DL e cR DR T pre o) (ok : jumpOk cJ cR DL DR e T = true) :
    PlacedEquiv cL DL e cJ cR DR pre o := by
  obtain ⟨_, _, _, _, hl, _, _⟩ := jumpOk_parts ok
  intro s sL sR ⟨hpc, hent, hpre⟩ runL runR
  have hent' : RelEntry DL DR s :=
    ⟨hent.live, hent.retL, fun h => hent.retR (mem_cons.mpr (.inr h)), hent.retAligned⟩
  have hin : NoCompiler.ISA.AArch64.InD ((e, 4) :: DR) s :=
    ⟨mem_cons.mpr (.inl (by rw [hpc]; simp)), hent.live⟩
  cases runR with
  | done h => exact absurd hin h
  | step _ st rest =>
    have h1 := jump_step ok hpc hent.live st
    subst h1
    rcases run_split ok rest with r | ⟨x, r, hx, hxs⟩
    · exact h s sL sR ⟨hpc, hent', hpre⟩ runL r
    · exfalso
      have ⟨hp, hst, _⟩ := h s sL x ⟨hpc, hent', hpre⟩ runL r
      exact run_end runL ⟨by rw [hp, hx]; exact hl, by rw [hst, hxs]⟩

end NoCompiler.ISA.AArch64.Rel
