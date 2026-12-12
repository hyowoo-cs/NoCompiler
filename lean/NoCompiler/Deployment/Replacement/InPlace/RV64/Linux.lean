import NoCompiler.ISA.RV64.Rel.Replacement.Untyped
import NoCompiler.Deployment.Replacement.InPlace.Basic
open NoCompiler.Deployment.ELF NoCompiler.Deployment.Replacement.InPlace
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
In-place whole-program replacement from the Linux handoff (RV64, docs/specification/replacement.md,
"Untyped shared code"): two ELF files equal outside the replaced code bytes `[lo, hi)`
(`Elf.sameOutside`), started by coupled handoffs with the same auxiliary vector
(`NoCompiler.Deployment.Replacement.InPlace.Linux.coupled_inplace`), start in states equal but for memory in `[lo, hi)`. That is the zone
`Z` of `wholeRefineZM`: from the left process's initial state the original runs, from the right
process's initial state the candidate, and every run of the original is matched by the
candidate's, the results equal but for memory in `[lo, hi)`.
-/
namespace NoCompiler.Deployment.Replacement.InPlace.RV64.Linux
open NoCompiler.Deployment.Replacement.InPlace.RV64.Linux
open NoCompiler.Rel
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.ISA.RV64.Rel.Replacement.Untyped
open NoCompiler.ISA.RV64.Rel.Replacement.Congr NoCompiler.Deployment

/-- The replaced code bytes `[lo, hi)` as a memory zone. -/
def codeZone (lo hi : Nat) (x : Word) : Prop := inRegion lo hi x.toNat = true

/-- Coupled in-place handoffs start in states equal but for memory in `[lo, hi)`. -/
theorem agz_inplace {elfL elfR : Elf} {inL inR : NoCompiler.Deployment.Linux.RV64.Input} {chL chR : NoCompiler.Deployment.Linux.RV64.Choice}
    {lo hi : Nat} (h : NoCompiler.Deployment.Linux.RV64.Coupled inL inR chL chR) (same : elfL.sameOutside elfR lo hi = true)
    (aux : chL.auxiliary = chR.auxiliary) :
    AgZ (codeZone lo hi) (NoCompiler.Deployment.Linux.RV64.initial elfL inL chL) (NoCompiler.Deployment.Linux.RV64.initial elfR inR chR) := by
  obtain ⟨hr, hpc, hm⟩ := NoCompiler.Deployment.Replacement.InPlace.Linux.coupled_inplace h same aux
  refine ⟨fun q _ => ?_, fun _ _ => rfl, fun x hx => hm x ?_, hpc, ?_⟩
  · cases q with
    | none => rfl
    | some q => simp only [NoCompiler.ISA.RV64.Lowering.view, Option.elim, NoCompiler.ISA.RV64.State.reg, hr]
  · simpa [codeZone] using hx
  · show ((NoCompiler.Deployment.Linux.RV64.initial elfL inL chL).regs 0, [], none) =
      ((NoCompiler.Deployment.Linux.RV64.initial elfR inR chR).regs 0, [], none)
    rw [hr]

section
variable {C : CtxCertU} {cL cR : Code} {rs : List (ISA.RV64.Typed.Fn × ISA.RV64.Typed.Fn × Cert)}
  {sh add : List ISA.RV64.Typed.Fn} {M : Code → State → State → Prop} {e0 : Word}

/-- **In-place whole-program replacement from the Linux handoff**: two files equal outside
    `[lo, hi)`, coupled handoffs with the same auxiliary vector, the Bool checks of untyped
    shared code and regions, and the hypotheses about the original's run from the left process's
    initial state `sL` (H-total, H-entry, H-jt, H-miss, H-fp, H-sys, H-dyn): every run of the
    original from `sL` is matched by the candidate's from the right process's initial state
    `sR`, the results equal but for memory in `[lo, hi)`. -/
theorem refine_inplace (hM : Mach M) (hok : ctxOkU C cL cR = true)
    (hm : mainOkU C cL cR rs sh add e0 = true) (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    (hent : ∀ q, C.entry q = true → (∃ x ∈ rs, x.1.entry = q) ∨ q ∈ C.dyns)
    (hdet : Core.Det (M cR) (inDom C.domR)) (T : Typed.TokEnv)
    {elfL elfR : Elf} {inL inR : NoCompiler.Deployment.Linux.RV64.Input} {chL chR : NoCompiler.Deployment.Linux.RV64.Choice} {lo hi : Nat}
    (h : NoCompiler.Deployment.Linux.RV64.Coupled inL inR chL chR) (same : elfL.sameOutside elfR lo hi = true)
    (aux : chL.auxiliary = chR.auxiliary) (he0 : elfL.entry = e0)
    (htot : Core.Exec (M cL) (inDom C.domL) (fun _ => True) (NoCompiler.Deployment.Linux.RV64.initial elfL inL chL))
    (hentry : EntryHyp M C cL rs T (NoCompiler.Deployment.Linux.RV64.initial elfL inL chL))
    (hjt : JtHyp M C cL (NoCompiler.Deployment.Linux.RV64.initial elfL inL chL))
    (hmiss : MissHyp M C cL (codeZone lo hi) (NoCompiler.Deployment.Linux.RV64.initial elfL inL chL))
    (hfp : FpHyp M C cL rs T (codeZone lo hi) (NoCompiler.Deployment.Linux.RV64.initial elfL inL chL))
    (hsys : SysHyp M C cL cR (codeZone lo hi) (NoCompiler.Deployment.Linux.RV64.initial elfL inL chL))
    (hdyn : DynHyp M C cL (NoCompiler.Deployment.Linux.RV64.initial elfL inL chL)) :
    Core.TotalRefine (M cL) (M cR) (inDom C.domL) (inDom C.domR)
      (InvZ C (codeZone lo hi) (ReachedK M C cL (NoCompiler.Deployment.Linux.RV64.initial elfL inL chL)))
      (NoCompiler.Deployment.Linux.RV64.initial elfL inL chL) (NoCompiler.Deployment.Linux.RV64.initial elfR inR chR) :=
  wholeRefineZM hM hok hm ht hent hdet T he0 (agz_inplace h same aux) htot hentry hjt hmiss hfp
    hsys hdyn

end

end NoCompiler.Deployment.Replacement.InPlace.RV64.Linux
