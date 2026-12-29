import NoCompiler.Rel.Checker.Gen.Invariant
import NoCompiler.ISA.Thumb.Rel.Main

namespace Tests.Rel.MOpPreservedState

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Symbolic.MicroOp

private def running (s : NoCompiler.ISA.Thumb.State) : Prop := s.halted = false

private theorem unchangedAtPc (s : NoCompiler.ISA.Thumb.State) (pc : Word) :
    running ((NoCompiler.ISA.Thumb.Rel.mach .base).setPc s pc) ↔ running s := Iff.rfl

private theorem runningSymbolic :
    Sym (withInvariant (NoCompiler.ISA.Thumb.Rel.mach .base) running unchangedAtPc) (NoCompiler.ISA.Thumb.Rel.isa .base) := by
  have hs := NoCompiler.ISA.Thumb.Rel.sym_sound .base
  apply sym_withInvariant hs unchangedAtPc
  intro code ld ρ σ s t pc hld hrep hpc hret huf hstep hrepresented _
  have h := hs.sound code ld ρ σ s t pc hld hrep hpc hret huf hstep
  cases hres : (NoCompiler.ISA.Thumb.Rel.isa .base).sym code ld pc σ with
  | next q =>
    simp only [hres, Covers] at h
    exact h.2.1
  | fork cond left right =>
    simp only [hres, Covers] at h
    exact h.elim (fun hp => hp.2.2.1) (fun hp => hp.2.2.1)
  | dead => simp [hres, represented] at hrepresented
  | stuck => simp [hres, represented] at hrepresented
  | cases bs =>
    rw [hres] at h
    obtain ⟨_, _, _, hrb⟩ := h
    exact hrb.2.1

#print axioms NoCompiler.Rel.Gen.sym_withInvariant
#print axioms NoCompiler.Rel.Gen.finalWithInvariant
#print axioms runningSymbolic

end Tests.Rel.MOpPreservedState
