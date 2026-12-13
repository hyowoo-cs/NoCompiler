import NoCompiler.ISA.AArch64.Rel.Main
import NoCompiler.ISA.AArch64.Rel.Hand
import NoCompiler.Rel.Symbolic.Bytes
import NoCompiler.Rel.Checker.Gen.ReorderBlock

/-!
# The AArch64 relational checker with reorder blocks

`checkB`: `check` (`Main.lean`) where some cuts start a reorder block (`Reorder.checkWithB`).
`checkB_sound`: an accepted certificate with blocks whose links hold proves
`NoCompiler.ISA.AArch64.Rel.PartialEquiv`, as `check_sound`. The decision adds `decBytes`
(conditions over at most two loaded bytes by enumeration: the per-cell comparison of vector
lanes). `checkBH`: the same where the conditions in
`hs : HandRefs` (proved in Lean, e.g. by `bv_decide`: `HandOk hs`) are also refuted, as `checkH`
(`Hand.lean`): the per-cell comparison of vector code needs byte identities the arithmetic search
does not decide.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.ISA.AArch64.Typed
open NoCompiler.Rel Arm64

def checkB (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert)
    (blocks : List NoCompiler.Rel.Reorder.Block) : Bool :=
  NoCompiler.Rel.Reorder.checkWithB isa (decBytes (decArithWith (refutesT X.table X.search))) preservedRegs
    cL DL eL cR DR eR X blocks

theorem checkB_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    {blocks : List NoCompiler.Rel.Reorder.Block}
    (h : checkB cL DL eL cR DR eR X blocks = true) (hlk : ∀ B ∈ blocks, B.R.LinksOk isa) :
    PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpre⟩ hrL hrR
  apply final_eq
  have e : mach.reg s isa.ra = reg s NoCompiler.ISA.AArch64.Reg.x30 :=
    regN_reg s NoCompiler.ISA.AArch64.Reg.x30
  exact NoCompiler.Rel.Reorder.checkWithB_sound (M := mach) sym_sound
    (decBytes_sound (decArithWith_sound (refutesT_sound X.table X.search))) h hlk s sL sR hpc hent.live
    (e ▸ hent.retL) (e ▸ hent.retR) (e ▸ hent.retAligned) hpre hrL hrR trivial trivial

/-- Without links (the usual case): `LinksOk` holds trivially. -/
theorem checkB_sound_nolinks {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    {blocks : List NoCompiler.Rel.Reorder.Block}
    (h : checkB cL DL eL cR DR eR X blocks = true) (hl : blocks.all (·.R.links.isEmpty) = true) :
    PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X) :=
  checkB_sound h fun B hB =>
    NoCompiler.Rel.Reorder.ReorderCert.linksOk_nil (List.isEmpty_iff.1 (List.all_eq_true.1 hl B hB))

def checkBH (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert)
    (blocks : List NoCompiler.Rel.Reorder.Block) (hs : HandRefs) : Bool :=
  NoCompiler.Rel.Reorder.checkWithB isa (decBytes (decH hs (refutesT X.table X.search))) preservedRegs
    cL DL eL cR DR eR X blocks

theorem checkBH_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    {blocks : List NoCompiler.Rel.Reorder.Block} {hs : HandRefs}
    (h : checkBH cL DL eL cR DR eR X blocks hs = true) (hh : HandOk hs)
    (hl : blocks.all (·.R.links.isEmpty) = true) :
    PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpre⟩ hrL hrR
  apply final_eq
  have e : mach.reg s isa.ra = reg s NoCompiler.ISA.AArch64.Reg.x30 :=
    regN_reg s NoCompiler.ISA.AArch64.Reg.x30
  exact NoCompiler.Rel.Reorder.checkWithB_sound (M := mach) sym_sound
    (decBytes_sound (decH_sound hh (refutesT_sound X.table X.search))) h
    (fun B hB => NoCompiler.Rel.Reorder.ReorderCert.linksOk_nil
      (List.isEmpty_iff.1 (List.all_eq_true.1 hl B hB)))
    s sL sR hpc hent.live (e ▸ hent.retL) (e ▸ hent.retR) (e ▸ hent.retAligned) hpre hrL hrR
    trivial trivial

end NoCompiler.ISA.AArch64.Rel
