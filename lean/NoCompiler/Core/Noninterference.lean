import NoCompiler.Core.Reach

namespace NoCompiler.Core

variable {S : Type}

/-- Both executions reach their first exit without getting stuck, and every
pair of terminal states agrees on the observations selected by the caller.
This does not by itself specify an exit address or a value to erase to. -/
def Noninterference (step : S → S → Prop) (inside : S → Prop)
    (related agree : S → S → Prop) : Prop :=
  ∀ s t, related s t →
    Exec step inside (fun u => Exec step inside (agree u) t) s

theorem Noninterference.of_post {step : S → S → Prop} {inside entry : S → Prop}
    {post related agree : S → S → Prop}
    (run : ∀ s, entry s → Exec step inside (post s) s)
    (valid : ∀ s t, related s t → entry s ∧ entry t)
    (obs : ∀ s t u v, related s t → post s u → post t v → agree u v) :
    Noninterference step inside related agree := by
  intro s t h
  obtain ⟨hs, ht⟩ := valid s t h
  exact Exec.mono (fun u hu =>
    Exec.mono (fun v hv => obs s t u v h hu hv) (run t ht)) (run s hs)

end NoCompiler.Core
