import NoCompiler.ISA.Thumb.Typed.Sem

/-!
# What a typed ARMv7E-M (Thumb-2) function guarantees: public names

The names of `ISA.RV64.Typed` (`NoCompiler/ISA/RV64/Typed/Guarantees.lean`) on ARMv7E-M under
an architectural profile `prof`. The total and partial meanings are the ones with the memory
frame (`NoCompiler.ISA.Thumb.Typed.MeetsF`, `NoCompiler.ISA.Thumb.Typed.MeetsFP`), what the checker proves. Entry assumptions:
`NoCompiler.ISA.Thumb.Entry`, the precondition, the code not writable (`Protected`). `Terminates` includes
memory safety (steps are permission-checked).
-/
namespace NoCompiler.ISA.Thumb.Typed

variable (prof : NoCompiler.ISA.Thumb.Profile) (c : NoCompiler.ISA.Thumb.Code) (D : NoCompiler.ISA.Thumb.Dom32)
  (entry : NoCompiler.ISA.Thumb.Addr32) (T : NoCompiler.ISA.Thumb.Typed.TokEnv32) (σ : NoCompiler.Typed.Sig)

/-- ⟦σ⟧, total, with the memory frame (`NoCompiler.ISA.Thumb.Typed.MeetsF`). -/
abbrev MeetsTotal : Prop := NoCompiler.ISA.Thumb.Typed.MeetsF prof c D entry T σ

/-- ⟦σ⟧ with the frame, without termination (`NoCompiler.ISA.Thumb.Typed.MeetsFP`). -/
abbrev MeetsPartial : Prop := NoCompiler.ISA.Thumb.Typed.MeetsFP prof c D entry T σ

/-- Every prefix of every run from a valid entry is safe under the signature's permission. -/
def MemorySafe : Prop :=
  ∀ a s, NoCompiler.ISA.Thumb.Entry D entry s → (NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).pre a s →
    NoCompiler.ISA.Thumb.Protected c ((NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).perm a s) →
    NoCompiler.ISA.Thumb.ExecP prof c ((NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).perm a s) D (fun _ => True) s

/-- Every run from a valid entry leaves the function, by safe steps. -/
def Terminates : Prop :=
  ∀ a s, NoCompiler.ISA.Thumb.Entry D entry s → (NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).pre a s →
    NoCompiler.ISA.Thumb.Protected c ((NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).perm a s) →
    NoCompiler.ISA.Thumb.Exec prof c ((NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).perm a s) D (fun _ => True) s

/-- Wherever a run stops, memory the permission does not make writable is unchanged. -/
def FramePreserved : Prop :=
  ∀ a s, NoCompiler.ISA.Thumb.Entry D entry s → (NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).pre a s →
    NoCompiler.ISA.Thumb.Protected c ((NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).perm a s) →
    NoCompiler.ISA.Thumb.ExecP prof c ((NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).perm a s) D
      (fun s' => NoCompiler.ISA.Thumb.Frame ((NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).perm a s) s.mem s'.mem) s

variable {prof c D entry T σ}

namespace MeetsPartial

theorem postcondition (h : MeetsPartial prof c D entry T σ) :
    ∀ a s, NoCompiler.ISA.Thumb.Entry D entry s → (NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).pre a s →
      NoCompiler.ISA.Thumb.Protected c ((NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).perm a s) →
      NoCompiler.ISA.Thumb.ExecP prof c ((NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).perm a s) D
        ((NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).Done a s) s :=
  fun a s he hp hc n => Core.ReachP.mono (fun _ hq => ⟨hq.1, hq.2.1⟩) (h a s he hp hc n)

theorem memorySafe (h : MeetsPartial prof c D entry T σ) : MemorySafe prof c D entry T σ :=
  fun a s he hp hc n => Core.ReachP.mono (fun _ hq => ⟨hq.1, trivial⟩) (h a s he hp hc n)

theorem framePreserved (h : MeetsPartial prof c D entry T σ) :
    FramePreserved prof c D entry T σ :=
  fun a s he hp hc n => Core.ReachP.mono (fun _ hq => ⟨hq.1, hq.2.2⟩) (h a s he hp hc n)

end MeetsPartial

namespace MeetsTotal

theorem toPartial (h : MeetsTotal prof c D entry T σ) : MeetsPartial prof c D entry T σ :=
  NoCompiler.ISA.Thumb.Typed.MeetsF.partial h

/-- The total meaning without the frame (`NoCompiler.ISA.Thumb.Typed.Meets`). -/
theorem meets (h : MeetsTotal prof c D entry T σ) : NoCompiler.ISA.Thumb.Typed.Meets prof c D entry T σ :=
  NoCompiler.ISA.Thumb.Typed.MeetsF.meets h

theorem postcondition (h : MeetsTotal prof c D entry T σ) :
    ∀ a s, NoCompiler.ISA.Thumb.Entry D entry s → (NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).pre a s →
      NoCompiler.ISA.Thumb.Protected c ((NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).perm a s) →
      NoCompiler.ISA.Thumb.Exec prof c ((NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).perm a s) D
        ((NoCompiler.ISA.Thumb.Typed.Sig32.spec σ T).Done a s) s :=
  meets h

theorem terminates (h : MeetsTotal prof c D entry T σ) : Terminates prof c D entry T σ :=
  fun a s he hp hc => Core.Exec.mono (fun _ _ => trivial) (h a s he hp hc)

theorem memorySafe (h : MeetsTotal prof c D entry T σ) : MemorySafe prof c D entry T σ :=
  MeetsPartial.memorySafe (toPartial h)

theorem framePreserved (h : MeetsTotal prof c D entry T σ) :
    FramePreserved prof c D entry T σ :=
  MeetsPartial.framePreserved (toPartial h)

end MeetsTotal

end NoCompiler.ISA.Thumb.Typed
