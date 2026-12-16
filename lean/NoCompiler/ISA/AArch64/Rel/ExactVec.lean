import NoCompiler.ISA.AArch64.Rel.Hand

/-! Exact vector observations of the shared AArch64 path checker. -/
namespace NoCompiler.ISA.AArch64.Rel.ExactVec

open NoCompiler.Rel NoCompiler.Rel.Gen Arm64

/-- Compare selected 64-bit halves as raw bits, including NaN payloads and signed zero. -/
def ObsEq (obs : Rel.Obs) (halves : List (Nat × Nat)) (s l r : Arm64.State) : Prop :=
  obs.Eq s l r ∧ ∀ q ∈ halves, laneN (vreg l q.1) 64 q.2 = laneN (vreg r q.1) 64 q.2

def allHalves : List (Nat × Nat) :=
  (List.range 32).flatMap fun r => [(r, 0), (r, 1)]

def PartialEquiv (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (halves : List (Nat × Nat)) : Prop :=
  Core.PartialEquiv (NoCompiler.ISA.AArch64.Step cL Perm.top) (NoCompiler.ISA.AArch64.InD DL)
    (NoCompiler.ISA.AArch64.Step cR Perm.top) (NoCompiler.ISA.AArch64.InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ Rel.Pre X s)
    (ObsEq (obsOf X) halves)

def checks (dec : Path → Tm → Option Bool) (X : Cert)
    (halves : List (Nat × Nat)) : SegmentChecks where
  final := fun l r path =>
    (defaultChecks isa dec preservedRegs X).final l r path &&
      halves.all fun (j, i) =>
        decide (j < 32 ∧ i < 2) && eqUnder dec 4 path (rdL l j 64 i) (rdL r j 64 i)

def checkWith (dec : Path → Tm → Option Bool)
    (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (halves : List (Nat × Nat)) : Bool :=
  X.entryMemR == 0 && X.entryZone == 0 &&
    checkWithChecks isa (decLem X.lemmas dec) (checks (decLem X.lemmas dec) X halves)
      (fun _ _ path => path) cL DL cR DR X (entrySide eL) (X.rightEntry eR)

theorem checkWith_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    {X : Cert} {halves : List (Nat × Nat)}
    (checked : checkWith dec cL DL eL cR DR eR X halves = true) :
    PartialEquiv cL DL eL cR DR eR X halves := by
  intro s l r ⟨hpc, entry, hpre⟩ runL runR
  simp only [checkWith, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨hmem, _⟩, hcheck⟩ := checked
  have hdec' := decLem_sound (ls := X.lemmas) hdec
  have ctx : Gen.Ctx (M := mach) isa (entryEnv (M := mach) s) s DL DR X.entryMemR
      (mach.mem (mach.setPc s eR)) :=
    ⟨entry.retL, entry.retR, entry.retAligned,
      fun i hi => by simp [entryEnv, Gen.regN, hi], rfl, fun h => absurd hmem h⟩
  have left := entrySide_rep (M := mach) isa.ra s eL hpc entry.live trivial
  have right : Gen.Rep mach isa.ra (entryEnv (M := mach) s) (X.rightEntry eR) (mach.setPc s eR) := by
    have eqEnv : entryEnv (M := mach) (mach.setPc s eR) = entryEnv (M := mach) s := by
      have : Gen.regN (M := mach) (mach.setPc s eR) = Gen.regN (M := mach) s := by
        funext r
        rfl
      rfl
    have hr := entrySide_rep (M := mach) isa.ra (mach.setPc s eR) eR
      (mach.setPc_pc s eR trivial) ((mach.setPc_live s eR).2 entry.live) trivial
    rw [eqEnv] at hr
    simpa [Cert.rightEntry, entrySide, hmem] using hr
  apply checkWith_sound_with (M := mach) (Inv := fun _ => True)
    (Observation := ObsEq (obsOf X) halves s) sym_sound hdec' hcheck
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    ctx left right rfl rfl (factsPath_holds hpre) trivial _ runL runR
  intro env a b path u v _ hp hfinal hctx ha hb hpc _
  simp only [checks, defaultChecks, Bool.and_eq_true] at hfinal
  obtain ⟨⟨hcut, hregs, hmemory⟩, hv⟩ := hfinal
  have hf := final_obs sym_sound hdec' hp hcut hregs hmemory hctx ha hb hpc
  obtain ⟨hPc, hlive, hrive, hregs, hmemory, hx⟩ := hf
  refine ⟨final_eq ⟨hPc, hlive, hrive, hregs, fun x h => hmemory x h rfl, hx⟩, ?_⟩
  intro q hq
  have h := List.all_eq_true.mp hv q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hj, hi⟩, heq⟩ := h
  have e := eqUnder_sound hdec' 4 path _ _ heq hp
  rw [rdL_W ha.2.2.2.2.2 hj (by decide) hi, rdL_W hb.2.2.2.2.2 hj (by decide) hi] at e
  exact e

def check (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (halves : List (Nat × Nat)) : Bool :=
  checkWith (decArithWith (refutesT X.table X.search)) cL DL eL cR DR eR X halves

theorem check_sound {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    {X : Cert} {halves : List (Nat × Nat)}
    (h : check cL DL eL cR DR eR X halves = true) :
    PartialEquiv cL DL eL cR DR eR X halves :=
  checkWith_sound (decArithWith_sound (refutesT_sound X.table X.search)) h

/-- The fixed slice contract compares every GPR, both halves of every SIMD register,
    and every byte of memory. Certificates supply cut invariants for this contract. -/
def fixedObs : Rel.Obs := ⟨List.finRange 32, 0⟩

def FixedEquivalence (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) : Prop :=
  Core.PartialEquiv (NoCompiler.ISA.AArch64.Step cL Perm.top) (NoCompiler.ISA.AArch64.InD DL)
    (NoCompiler.ISA.AArch64.Step cR Perm.top) (NoCompiler.ISA.AArch64.InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s)
    (ObsEq fixedObs allHalves)

def checkFixedWith (dec : Path → Tm → Option Bool)
    (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  X.pre.isEmpty && X.zone == 0 && decide (X.outs = fixedObs.outs) &&
    checkWith dec cL DL eL cR DR eR X allHalves

theorem checkFixedWith_sound {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    {X : Cert} (checked : checkFixedWith dec cL DL eL cR DR eR X = true) :
    FixedEquivalence cL DL eL cR DR eR := by
  simp only [checkFixedWith, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨hp, hz⟩, ho⟩, hc⟩ := checked
  intro s l r ⟨hpc, he⟩ hl hr
  have pre : Rel.Pre X s := by simp [Rel.Pre, Gen.Pre, hp]
  have obs : obsOf X = fixedObs := by
    cases X
    simp_all [obsOf, fixedObs]
  exact obs ▸ checkWith_sound sound hc s l r ⟨hpc, he, pre⟩ hl hr

def checkFixed (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) : Bool :=
  checkFixedWith (decArithWith (refutesT X.table X.search)) cL DL eL cR DR eR X

theorem checkFixed_sound {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    {X : Cert} (h : checkFixed cL DL eL cR DR eR X = true) :
    FixedEquivalence cL DL eL cR DR eR :=
  checkFixedWith_sound (decArithWith_sound (refutesT_sound X.table X.search)) h

def checkFixedH (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (hand : HandRefs) : Bool :=
  checkFixedWith (decH hand (refutesT X.table X.search)) cL DL eL cR DR eR X

theorem checkFixedH_sound {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom} {eR : Word}
    {X : Cert} {hand : HandRefs} (h : checkFixedH cL DL eL cR DR eR X hand = true)
    (hHand : HandOk hand) : FixedEquivalence cL DL eL cR DR eR :=
  checkFixedWith_sound (decH_sound hHand (refutesT_sound X.table X.search)) h

end NoCompiler.ISA.AArch64.Rel.ExactVec
