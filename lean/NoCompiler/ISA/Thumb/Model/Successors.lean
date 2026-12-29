import NoCompiler.ISA.Thumb.Lowering.LoadBlock

/-! Static successors for instructions with a statically determined control flow.
Indirect jumps and returns need an additional proof about the operand. -/
namespace NoCompiler.ISA.Thumb

def Instr.direct (i : Instr) (pc : Addr32) : Option (List Addr32) :=
  let next := pc + BitVec.ofNat 32 i.width
  match i with
  | .b off _ | .bl off => some [pc + 4#32 + BitVec.ofInt 32 off]
  | .bCond _ off _ => some [next, pc + 4#32 + BitVec.ofInt 32 off]
  | .cbz _ _ off => some [next, pc + 4#32 + BitVec.ofNat 32 off]
  | _ => if i.isBranch then none else some [next]

private theorem advance_pc (s : State) : s.advanceIT.pc = s.pc := by
  unfold State.advanceIT; split <;> rfl

private theorem no_target (s : State) (a : Addr32) {rl : BitVec 16}
    (h : rl.getLsbD 15 = false) :
    (loadRegs s s.mem a (regListIndices rl)).2 = none := by
  have hp := Lowering.loadRegs_target_iff s s.mem a (regListIndices rl)
  rw [Lowering.regListIndices_pc, h] at hp
  cases he : (loadRegs s s.mem a (regListIndices rl)).2 <;> simp_all

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem exec_direct {prof : Profile} {i : Instr} {s t : State} {xs : List Addr32}
    (hd : i.direct s.pc = some xs)
    (hit : i.isBranch = true → s.inITBlock = false)
    (he : exec prof i s = some t) : t.pc ∈ xs := by
  cases hf : prof.allowsFeature i.feature
  · simp [exec, hf] at he
  cases hil : itIllegal i s
  case true => simp [exec, hf, hil] at he
  unfold exec at he
  cases skip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV)
  case true =>
    simp only [hf, hil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, skip] at he
    have hn : i.isBranch = false := by
      cases hb : i.isBranch
      · rfl
      · simp [hit hb] at skip
    have fall : i.direct s.pc = some [s.pc + BitVec.ofNat 32 i.width] := by
      cases i <;> simp only [Instr.direct, hn, Bool.false_eq_true, ↓reduceIte] <;>
        simp [Instr.isBranch] at hn
    rw [fall] at hd
    cases hd; cases he
    simp [advance_pc, State.setPc]
  cases hg : spWriteGuard i s
  · simp [hf, hil, hg, skip] at he
  simp only [hf, hil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, skip, hg] at he
  cases i with
  | pop rl width =>
    simp [Instr.direct, Instr.isBranch] at hd
    obtain ⟨h,rfl⟩ := hd
    dsimp only at he
    rw [no_target s _ h] at he
    dsimp only at he
    repeat' (split at he)
    all_goals cases he <;> simp [advance_pc, State.setPc]
  | ldm rn rl wb width =>
    simp [Instr.direct, Instr.isBranch] at hd
    obtain ⟨h,rfl⟩ := hd
    dsimp only at he
    rw [no_target s _ h] at he
    dsimp only at he
    repeat' (split at he)
    all_goals cases he <;> simp [advance_pc, State.setPc]
  | _ =>
    simp [Instr.direct, Instr.isBranch] at hd
    all_goals
      try obtain ⟨hne,hd⟩ := hd
      try subst xs
      try dsimp only at he
      repeat' (split at he)
      all_goals
        try first | contradiction | cases he <;> simp [advance_pc, State.setPc]
      all_goals
        rename_i hn
        simp_all only [beq_iff_eq, Reg4.pc, Fin.ext_iff]

theorem Step.direct {prof : Profile} {c : Code} {P : Perm32} {s t : State}
    {i : Instr} {xs : List Addr32} (step : Step prof c P s t)
    (hi : c.instr s.pc = some i) (hd : i.direct s.pc = some xs)
    (hit : i.isBranch = true → s.inITBlock = false) : t.pc ∈ xs := by
  cases step with
  | exec _ h _ he =>
    cases Option.some.inj (h.symm.trans hi)
    exact exec_direct hd hit he

end NoCompiler.ISA.Thumb
