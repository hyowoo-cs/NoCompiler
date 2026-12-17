import NoCompiler.Core.Equiv

namespace NoCompiler.Core

variable {σ : Type}

/-- Directional matching at one admissible input. -/
def RefinesAt (left right : σ → Prop) (obs : σ → σ → Prop) : Prop :=
  ∀ l, left l → ∃ r, right r ∧ obs l r

def Refines (left right : σ → σ → Prop) (pre : σ → Prop)
    (obs : σ → σ → σ → Prop) : Prop :=
  ∀ s, pre s → RefinesAt (left s) (right s) (obs s)

theorem refine_of_progress {left right : σ → σ → Prop} {pre : σ → Prop}
    {obs : σ → σ → σ → Prop}
    (partialEq : ∀ s l r, pre s → left s l → right s r → obs s l r)
    (progress : ∀ s, pre s → ∃ r, right s r) :
    Refines left right pre obs := by
  intro s hs l hl
  obtain ⟨r, hr⟩ := progress s hs
  exact ⟨r, hr, partialEq s l r hs hl hr⟩

end NoCompiler.Core
