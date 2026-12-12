import Tests.Rel.Summary.SumRule
import NoCompiler.ISA.RV64.Rel.LoweredU

/-! # A sum summary checked and applied without the reorder rule

Evidence that `Rel/Summary` stands alone: this module's import closure contains no `Rel.Reorder`
module. `SumRule.f_ok` checks the summary `SF` of the byte-sum loop `f`; here `sum_sound` applies it
on RV64's lowered machine (any table `u` of the uninterpreted functions): from a head visit with
counter `k < N`, every finished run passes the exit with the accumulator folded over the remaining
iterations. -/
namespace Tests.Rel.SumApply
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Tests.Rel.SumRule

example (u : Nat → Word → Word → Word → Word) (w0 : Nat → Word) (ρb : Env)
    (hbu : ρb.u = (NoCompiler.ISA.RV64.Rel.Lowered.machU u).uf) (hbw : ∀ i, i < 32 → ρb.w i = w0 i) :=
  sum_sound (S := SF) (NoCompiler.ISA.RV64.Rel.Lowered.symU u) decArith_sound f_ok w0 ρb hbu hbw

end Tests.Rel.SumApply
