import NoCompiler.Core.Equiv

namespace NoCompiler.Core

/-- Consume a strict prefix of a counted run. The prefix and the counted
    run may use different domain predicates over the same step relation. -/
def ReplayPrefixOn {σ : Type} (step : σ → σ → Prop) (inside prefixInside : σ → Prop)
    (s : σ) (Post : σ → Prop) : Prop :=
  ∀ {n f}, Run.N step inside n s f →
    ∃ u m, Post u ∧ Steps step prefixInside s u ∧ m < n ∧ Run.N step inside m u f

/-- A summary may stop immediately, including on an early exit. -/
def ReplaySummaryOn {σ : Type} (step : σ → σ → Prop) (inside prefixInside : σ → Prop)
    (s : σ) (Post : σ → Prop) : Prop :=
  ∀ {n f}, Run.N step inside n s f →
    ∃ u m, Post u ∧ Steps step prefixInside s u ∧ m ≤ n ∧ Run.N step inside m u f

/-- Compose strict prefixes around a summary over a single concrete counted
    run. The frame is a relation on the summary's concrete endpoints. -/
theorem replay_summary_replay_on {σ : Type} {step : σ → σ → Prop}
    {inside prefixInside : σ → Prop} {s : σ}
    {Cut PrefixExit Post : σ → Prop} {Resume Frame Early : σ → σ → Prop}
    (prefixPlan : ReplayPrefixOn step inside prefixInside s (fun t => Cut t ∨ PrefixExit t))
    (summary : ∀ t, Cut t → ReplaySummaryOn step inside prefixInside t
      (fun u => (Resume t u ∧ Frame t u) ∨ Early t u))
    (suffix : ∀ t u, Cut t → Resume t u → Frame t u →
      ReplayPrefixOn step inside prefixInside u Post)
    (alternate : ∀ t, PrefixExit t → Post t)
    (early : ∀ t u, Cut t → Early t u → Post u) :
    ReplayPrefixOn step inside prefixInside s Post := by
  intro n sf run
  obtain ⟨t, k, ht, first, progress, rest⟩ := prefixPlan run
  rcases ht with cut | stopped
  · obtain ⟨u, m, hu, mid, le, rest'⟩ := summary t cut rest
    rcases hu with ⟨resume, frame⟩ | stopped
    · obtain ⟨v, l, hv, last, lt, tail⟩ := suffix t u cut resume frame rest'
      exact ⟨v, l, hv, first.trans (mid.trans last), by omega, tail⟩
    · exact ⟨u, m, early t u cut stopped, first.trans mid, by omega, rest'⟩
  · exact ⟨t, k, alternate t stopped, first, progress, rest⟩

/-- A checked summary must cover the actual run's next step. It may
    stop immediately, for example at an early exit. -/
theorem Reach.consumeRun {σ : Type} {step : σ → σ → Prop} {inside Q : σ → Prop}
    {s : σ} (summary : Reach step inside Q s) :
    ∀ {n f}, Run.N step inside n s f →
      ∃ t m, Q t ∧ Steps step inside s t ∧ m ≤ n ∧ Run.N step inside m t f := by
  induction summary with
  | done post =>
    intro n f run
    exact ⟨_, n, post, .refl _, Nat.le_refl _, run⟩
  | step inside _ _ ih =>
    intro n f run
    cases run with
    | done stop => exact (stop inside).elim
    | step _ next rest =>
      obtain ⟨t, m, post, took, count, tail⟩ := ih _ next rest
      exact ⟨t, m, post, .step inside next took, by omega, tail⟩

end NoCompiler.Core
