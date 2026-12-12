import NoCompiler.Deployment.Analysis.Liveness.RV64.DeadEntry
import NoCompiler.Deployment.Analysis.Liveness.RV64.DeadStack
open NoCompiler.Deployment.Replacement.InPlace.RV64
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# Dead registers with any region match

`simVSE`/`refineVSE` (`Mixed/DeadEntry.lean`) get the region's step from a region equivalence of
two codes in place (`RegionEqV`, the two images binding them, the candidate's words scanned). An
out-of-place or hot-patch candidate (the region a slot and a placement, the candidate's run going
through the original's own body on a fallback) has its region's step from other facts.
`RegionMatchV` is that step: from a reached entry of the region, the states agreeing as the dead
map allows there, every run of the original inside the region is matched by a run of the
candidate, the ends agreeing on the observed registers `V`. `simVSM`/`refineVSM` are
`simVSE`/`refineVSE` with it; the rest (CFI, H-miss, the dead map's steps outside the region,
H-exit, H-sys) is the same. `RegionMatchW` and `simWM`/`refineWM` do the same for `simW`/`refineW`
(`Mixed/DeadStack.lean`): a region leaving the bytes below its entry `sp` different, dead after
it.
-/

namespace NoCompiler.Deployment.Analysis.Liveness.RV64

open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.ISA.RV64.Mixed (Image Width Operation decodeFetched)
open NoCompiler.ISA.RV64.Lowering.Mixed (isa)
open NoCompiler.Rel.Replacement.Safe (FaultFreeS TermS exec_iff_safe_term)
open NoCompiler.ISA.RV64.Rel.Replacement.Context (SysEnv stepOf regionDL regionDR outsAll)
open NoCompiler.ISA.RV64.Rel.Replacement.Congr (AgZ)

/-! ## Nested runs: the facts from a reached state inside a run domain

A region's run (in its run domain `Dr`) from a reached state `lk` is itself a process: the
states it reaches from `lk` inside `Dr` are reached from `s0` inside `P` (`Dr ⊆ P`). Every fact
about the original's reached states, stated for `(P, s0)`, holds for `(Dr, lk)`. So the regions a
run domain contains are handled by `simMW` over `(Dr, lk)` (`nested_match`): a hot patch's
fallback runs the original's body, its calls into another replaced region included. -/

section
variable {E : SysEnv} {imgL imgR : Image} {P Dr : Dom} {s0 lk : NoCompiler.ISA.RV64.Mixed.State}

theorem reached_sub (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    {u : NoCompiler.ISA.RV64.Mixed.State} (h : ReachedM E imgL Dr lk u) : ReachedM E imgL P s0 u :=
  hk.trans (steps_mono (fun _ hu => ⟨hsub _ hu.1, hu.2⟩) h)

theorem inP_sub (hsub : ∀ pc, Dr.mem pc → P.mem pc) {u : NoCompiler.ISA.RV64.Mixed.State} (h : inP Dr u) :
    inP P u := ⟨hsub _ h.1, h.2⟩

theorem cfiHyp_sub {D : Dom} {e : Word} (hk : ReachedM E imgL P s0 lk)
    (hsub : ∀ pc, Dr.mem pc → P.mem pc) (h : CfiHyp E imgL P s0 D e) (h0 : AtEntry D e lk) :
    CfiHyp E imgL Dr lk D e :=
  ⟨h0, fun l l' r hl hD st => h.2 l l' (reached_sub hk hsub r) (inP_sub hsub hl) hD st⟩

theorem entryHypE_sub {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    {Z : Word → Prop} (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    (h : EntryHypE E imgL P s0 D e Pr Z) : EntryHypE E imgL Dr lk D e Pr Z :=
  fun l r hl hpc => h l (reached_sub hk hsub r) (inP_sub hsub hl) hpc

theorem missHypM_sub {D : Dom} {Z : Word → Prop} (hk : ReachedM E imgL P s0 lk)
    (hsub : ∀ pc, Dr.mem pc → P.mem pc) (h : MissHypM E imgL P s0 D Z) :
    MissHypM E imgL Dr lk D Z :=
  fun l r hl hD => h l (reached_sub hk hsub r) (inP_sub hsub hl) hD

theorem exitHyp_sub {D : Dom} {K : DeadMap} {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool}
    (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    (h : ExitHyp E imgL P s0 D K V) : ExitHyp E imgL Dr lk D K V :=
  fun u l' r hu hD st hl' hD' => h u l' (reached_sub hk hsub r) hu hD st hl' hD'

theorem deadWStepHyp_sub {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    (h : DeadWStepHyp E imgL P s0 Z K S) : DeadWStepHyp E imgL Dr lk Z K S :=
  fun l t l' r hl hm hs ag st => h l t l' (reached_sub hk hsub r) (inP_sub hsub hl) hm hs ag st

theorem sysHypW_sub {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    (h : SysHypW E imgL imgR P s0 Z K S) : SysHypW E imgL imgR Dr lk Z K S :=
  fun l r l' rr hl hs ag st => h l r l' (reached_sub hk hsub rr) (inP_sub hsub hl) hs ag st

theorem deadWStepHypO_sub {D : Dom} {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    (h : DeadWStepHypO E imgL P s0 D Z K S) : DeadWStepHypO E imgL Dr lk D Z K S :=
  fun l t l' r hl hn hm hs ag st =>
    h l t l' (reached_sub hk hsub r) (inP_sub hsub hl) hn hm hs ag st

theorem sysHypWO_sub {D : Dom} {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    (h : SysHypWO E imgL imgR P s0 D Z K S) : SysHypWO E imgL imgR Dr lk D Z K S :=
  fun l r l' rr hl hn hs ag st => h l r l' (reached_sub hk hsub rr) (inP_sub hsub hl) hn hs ag st

end

end NoCompiler.Deployment.Analysis.Liveness.RV64
