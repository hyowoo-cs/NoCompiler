import NoCompiler.ISA.AArch64.Rel.ExactVec

/-! Termination evidence for straight-line functions. The path checker remains
responsible for equivalence. Each decoded step also has to preserve FPSR and LR. -/
namespace NoCompiler.ISA.AArch64.Rel.ExactVec

def Leaf (c : Code) (D : Dom) (pc : Word) : Prop :=
  ∀ s : Arm64.State, s.pc = pc → s.status = .Running → ¬ D.mem (reg s Reg.x30) →
    ∃ t, Core.Run (Step c Perm.top) (InD D) s t ∧ t.fpsr = s.fpsr ∧
      t.pc = reg s Reg.x30 ∧ t.status = .Running ∧
      ∀ u, Core.Run (Step c Perm.top) (InD D) s u → u = t

private theorem advance {c : Code} {D : Dom} {s : Arm64.State} {i : Arm64.Instr}
    (inside : D.mem s.pc) (live : s.status = .Running)
    (atPc : instrAt c s.pc = some i) (noExt : extAt c s.pc = none)
    (pureStep : i ≠ .system false 0#16) (ok : InstrOk Perm.top i s)
    (running : (exec i s).status = .Running) :
    ∀ u, Core.Run (Step c Perm.top) (InD D) s u ↔
      Core.Run (Step c Perm.top) (InD D) (exec i s) u := by
  intro u
  constructor
  · intro run
    cases run with
    | done h => exact False.elim (h ⟨inside, live⟩)
    | step _ h tail =>
      cases h with
      | exec _ h _ _ =>
        rw [atPc] at h
        cases h
        exact tail
      | ext _ h _ _ => simp [noExt] at h
      | svc _ h _ _ => simp [atPc, pureStep] at h
  · exact Core.Run.step ⟨inside, live⟩ (.exec live atPc ok running)

def instruction (c : Code) (pc : Word) := (instrAt c pc).getD .nop

theorem next {c : Code} {D : Dom} {pc : Word}
    (inside : D.mem pc)
    (fetch : instrAt c pc = some (instruction c pc))
    (noExt : extAt c pc = none)
    (pureStep : instruction c pc ≠ .system false 0#16)
    (effect : ∀ s : Arm64.State, let a := { s with pc, status := .Running }
      let b := exec (instruction c pc) a
      InstrOk Perm.top (instruction c pc) a ∧ b.status = .Running ∧
      b.pc = pc + 4 ∧ b.fpsr = a.fpsr ∧ reg b Reg.x30 = reg a Reg.x30)
    (tail : Leaf c D (pc + 4)) : Leaf c D pc := by
  intro s hp hs hr
  have e : ({s with pc, status := .Running} : Arm64.State) = s := by rw [← hp, ← hs]
  have h := effect s
  dsimp only at h
  rw [e] at h
  obtain ⟨ok, running, fall, fpsr, lr⟩ := h
  have step := advance (D := D) (c := c) (s := s) (hp ▸ inside) hs
    (by rw [hp]; exact fetch) (by rw [hp]; exact noExt) pureStep ok running
  obtain ⟨t, run, fp, addr, status, uniq⟩ := tail _ fall running (lr ▸ hr)
  exact ⟨t, (step t).mpr run, fp.trans fpsr, addr.trans lr, status, fun u ru => uniq u ((step u).mp ru)⟩

theorem ret {c : Code} {D : Dom} {pc : Word} (inside : D.mem pc)
    (fetch : instrAt c pc = some (.ret .lr)) (noExt : extAt c pc = none) :
    Leaf c D pc := by
  intro s hp hs hr
  subst pc
  have step := advance (D := D) inside hs fetch noExt (by intro h; cases h)
    (by exact True.intro) hs
  have outside : ¬ InD D (exec (.ret .lr) s) := fun h => hr h.1
  refine ⟨_, (step _).mpr (.done outside), rfl, rfl, hs, ?_⟩
  intro u hu
  cases (step u).mp hu with
  | done => rfl
  | step h _ _ => exact False.elim (outside h)

/-- Both functions return for all admissible entries. For each finished left
run a right run exists with the fixed observations and the same FPSR. -/
def FixedRefinement (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) : Prop :=
  Leaf cL DL eL ∧ Leaf cR DR eR ∧
  ∀ s t : Arm64.State, s.pc = eL → RelEntry DL DR s →
    Core.Run (Step cL Perm.top) (InD DL) s t →
    ∃ u, Core.Run (Step cR Perm.top) (InD DR) (s.setPC eR) u ∧
      ObsEq fixedObs allHalves s t u ∧ t.fpsr = u.fpsr

theorem refineFixed {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    (checked : FixedEquivalence cL DL eL cR DR eR)
    (left : Leaf cL DL eL) (right : Leaf cR DR eR) : FixedRefinement cL DL eL cR DR eR := by
  refine ⟨left, right, ?_⟩
  intro s t pc entry run
  obtain ⟨_, _, fl, _, _, unique⟩ := left s pc entry.live entry.retL
  obtain ⟨u, ru, fr, _⟩ := right (s.setPC eR) rfl entry.live entry.retR
  refine ⟨u, ru, checked s t u ⟨pc, entry⟩ run ru, ?_⟩
  rw [unique t run, fl, fr]
  rfl

end NoCompiler.ISA.AArch64.Rel.ExactVec
