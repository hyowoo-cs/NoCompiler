import NoCompiler.Core.Refine

namespace NoCompiler.Core.Run
variable {S : Type} {step edge : S → S → Prop} {whole part : S → Prop}
    {s t : S}

/-- Compress each instruction and its selected subrun into one edge.
The subdomain can depend on both sides of the instruction (e.g. BLX).
An empty subdomain gives an ordinary single step. The invariant is
needed only at edge boundaries. The final state is unchanged. -/
theorem blocks {I : S → Prop} {domain : S → Prop}
    (body : S → S → S → Prop)
    (sub : ∀ a b x, body a b x → whole x)
    (boundary : ∀ a, I a → (domain a ↔ whole a))
    (advance : ∀ a b m, I a → whole a → step a b → Run step (body a b) b m →
      Run step whole m t → edge a m ∧ I m)
    (run : Run step whole s t) (init : I s) : Run edge domain s t ∧ I t := by
  obtain ⟨n,steps⟩ := run.toN
  clear run
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases steps with
    | done out => exact ⟨.done (fun h => out ((boundary _ init).mp h)),init⟩
    | @step j a b z inside first tail =>
      obtain ⟨m,k,part,rest,le,_⟩ := tail.split (sub s b)
      obtain ⟨e,im⟩ := advance _ _ _ init inside first part (ofN rest)
      obtain ⟨next,last⟩ := ih k (Nat.lt_succ_of_le le) im rest
      exact ⟨.step ((boundary _ init).mpr inside) e next,last⟩

/-- Extract a call and its callee from one run without assuming the
return address, number of instructions or which exit was taken. -/
theorem call (run : Run step whole s t) (atCall : whole s)
    (sub : ∀ x, part x → whole x) :
    ∃ u v, step s u ∧ Run step part u v ∧ Run step whole v t := by
  cases run with
  | done out => contradiction
  | step _ first tail =>
    obtain ⟨v,callee,rest⟩ := tail.splitAtExit sub
    exact ⟨_,v,first,callee,rest⟩

theorem uncons (run : Run step whole s t) (inside : whole s) :
    ∃ u, step s u ∧ Run step whole u t := by
  cases run with
  | done out => contradiction
  | step _ first tail => exact ⟨_,first,tail⟩

theorem stop_eq (run : Run step whole s t) (outside : ¬ whole s) : t = s := by
  cases run with
  | done => rfl
  | step => contradiction

end NoCompiler.Core.Run
