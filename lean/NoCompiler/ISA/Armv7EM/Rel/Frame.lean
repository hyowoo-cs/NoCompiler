import NoCompiler.ISA.Armv7EM.Rel.Hand
import NoCompiler.Rel.Checker.Gen.Frame

/-!
# ARMv7E-M with a private stack frame (`frame F` in a certificate)

`PartialEquivF F`: partial equivalence over the runs whose stores (`str`/`strh`/`strb`, `strd`)
through a base register other than sp miss `[sp, sp + F)` (`StepF`), the addresses zero-extended
as the checker's terms are. After a prologue that lowers sp by `F` (`push {.., lr}`, `sub sp`)
that is the function's own frame (the saved return address, the callee-saved registers), and
AAPCS32 gives the assumption: no pointer a caller passes points into a frame the call has just
made. A store in an IT block is counted whether or not its condition holds.

`checkF F` / `checkVF F` / `checkVHF F`: the checkers with `Gen.Isa.framed`, the stores' facts on
the path (`Gen.Sym.framed`), with their soundness theorems. As AArch64's (`AArch64/Rel/Frame.lean`).
-/
namespace NoCompiler.ISA.Armv7EM.Rel
open NoCompiler.ISA.Armv7EM.Typed
open NoCompiler.Rel

private theorem pow32_lt_pow64F : (2 : Nat) ^ 32 < 2 ^ 64 := by decide

/-- The bytes the instruction at `s.pc` stores through a base other than sp. -/
def frameWr (c : Code) (s : State) : Option (Word × Nat) :=
  match c.instr s.pc with
  | some (.str mw _ rn mode _) =>
    if rn = NoCompiler.ISA.Armv7EM.Reg4.sp then none
    else some ((evalAddrMode s rn mode).1.zeroExtend 64, mw.bytes)
  | some (.strd _ _ rn mode) =>
    if rn = NoCompiler.ISA.Armv7EM.Reg4.sp then none
    else some ((evalDualMode s rn mode).1.zeroExtend 64, 8)
  | _ => none

/-- The same on a symbolic state at `p`, using the same low-word address as the store. -/
def frameWrT (c : Code) (p : Word) (σ : Side) : Option (Tm × Nat) :=
  match c.instr (p.truncate 32) with
  | some (.str mw _ rn mode _) =>
    if rn = NoCompiler.ISA.Armv7EM.Reg4.sp then none
    else some (zx32T (evalAddrModeT p σ rn mode).1, mw.bytes)
  | some (.strd _ _ rn mode) =>
    if rn = NoCompiler.ISA.Armv7EM.Reg4.sp then none
    else some (zx32T (evalDualModeT p σ rn mode).1, 8)
  | _ => none

def frameSpec (prof : Profile) : Gen.FrameSpec (mach prof) (isa prof) where
  wr := frameWr
  wrT := frameWrT
  wrT_sound := by
    intro c p σ s ρ a w h hr hp
    have hpc : s.pc = p.truncate 32 := Rep.pc32 (prof := prof) hr hp
    unfold frameWrT at h
    unfold frameWr
    rw [hpc]
    rcases hi : c.instr (p.truncate 32) with _ | i <;> rw [hi] at h
    · cases h
    · cases i <;> simp only at h ⊢ <;> try cases h
      case str mw rt rn mode width =>
        by_cases hb : rn = NoCompiler.ISA.Armv7EM.Reg4.sp
        · simp only [hb, ↓reduceIte] at h; cases h
        · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by rw [zx32T_W, (evalAddrModeT_ok hr hp rn mode).1, zx32_zeroExtend], rfl⟩
      case strd rt rt2 rn mode =>
        by_cases hb : rn = NoCompiler.ISA.Armv7EM.Reg4.sp
        · simp only [hb, ↓reduceIte] at h; cases h
        · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by rw [zx32T_W, (evalDualModeT_ok hr hp rn mode).1, zx32_zeroExtend], rfl⟩

/-- A step that keeps the frame: a store through a base other than sp misses `[sp, sp + F)`. -/
def StepF (prof : Profile) (F : Nat) (c : Code) (s s' : State) : Prop :=
  Step prof c NoCompiler.ISA.Armv7EM.Perm32.top s s' ∧
    ∀ a w, frameWr c s = some (a, w) →
      Gen.Disj a w ((s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).zeroExtend 64) F

/-- `PartialEquiv` over the runs that keep a frame of `F` bytes. -/
def PartialEquivF (prof : Profile) (F : Nat) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (pre : State → Prop) (o : Obs) : Prop :=
  Core.PartialEquiv (StepF prof F cL) (InD DL) (StepF prof F cR) (InD DR)
    (fun s => s) (fun s => s.setPc eR)
    (fun s => s.pc = eL ∧ RelEntry DL DR o.zone s ∧ pre s) o.Eq

theorem stepF_eq (prof : Profile) (F : Nat) (c : Code) :
    (Gen.Mach.framed (mach prof) (isa prof).sp frameWr F).step c = StepF prof F c := by
  funext s s'
  show (Step prof c NoCompiler.ISA.Armv7EM.Perm32.top s s' ∧
      ∀ a w, frameWr c s = some (a, w) → Gen.Disj a w (regN s 13) F) = _
  rw [regN_reg4 s NoCompiler.ISA.Armv7EM.Reg4.sp (by decide)]
  rfl

/-! ## Entry facts every ARMv7E-M entry has

Each core register is a zero-extended 32-bit word, and sp is at least the zone (`RelEntry`). With
them on the path the checker drops the 32-bit masks of the addresses (a frame slot `(sp − 20) & M`
is `sp − 20`), so the frame's fact can pass a reload over a store. `withEntry` adds them to the
entry facts and to every cut's (which the checker re-establishes); the theorems keep the
certificate's own `Pre`, the added facts being proved here. -/

/-- `r0..r14 ≤ 0xFFFFFFFF` and `zone ≤ sp`, as conditions on the entry variables. -/
def entryFacts (zone : Nat) : List Tm :=
  (List.range 15).map (fun r => Gen.uleT (.var r) (.lit 0xFFFFFFFF#64)) ++
    [Gen.uleT (.lit (BitVec.ofNat 64 zone)) (.var 13)]

/-- The certificate with `entryFacts` at its entry and at its cuts. -/
def withEntry (X : Cert) : Cert :=
  { X with pre := X.pre ++ entryFacts X.zone,
           cuts := X.cuts.map fun C => { C with facts := entryFacts X.zone ++ C.facts } }

theorem obsOf_withEntry (X : Cert) : obsOf (withEntry X) = obsOf X := rfl

theorem entryFacts_hold {prof : Profile} {s : State} {zone : Nat}
    (hsp : zone ≤ (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat) (hz : zone < 2 ^ 32) :
    ∀ f ∈ entryFacts zone, f.B (Gen.entryEnv (M := mach prof) s) = true := by
  intro f hf
  simp only [entryFacts, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hf
  rcases hf with ⟨r, hr, rfl⟩ | rfl
  · rw [Gen.uleT_B]
    show Gen.regN (M := mach prof) s r ≤ 0xFFFFFFFF#64
    simp only [Gen.regN, show r < 32 by omega, ↓reduceIte, mach, regN, hr, ↓reduceDIte]
    rw [BitVec.le_def]
    have := (s.regs ⟨r, by omega⟩).isLt
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans this pow32_lt_pow64F)]
    show _ ≤ 4294967295
    omega
  · rw [Gen.uleT_B]
    show BitVec.ofNat 64 zone ≤ Gen.regN (M := mach prof) s 13
    simp only [Gen.regN, show (13 : Nat) < 32 by omega, ↓reduceIte, mach]
    rw [regN_reg4 s NoCompiler.ISA.Armv7EM.Reg4.sp (by decide), BitVec.le_def]
    have := (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).isLt
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hz pow32_lt_pow64F),
      Nat.mod_eq_of_lt (Nat.lt_trans this pow32_lt_pow64F)]
    exact hsp

theorem pre_withEntry {prof : Profile} {X : Cert} {s : State}
    (hsp : X.zone ≤ (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat) (hz : X.zone < 2 ^ 32)
    (h : Pre prof X s) : Pre prof (withEntry X) s := by
  intro f hf
  simp only [withEntry, List.mem_append] at hf
  rcases hf with hf | hf
  · exact h f hf
  · exact entryFacts_hold hsp hz f hf

theorem checkWithF_sound {prof : Profile} {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {F : Nat} {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32} {X : Cert}
    (h : NoCompiler.Rel.Gen.checkWith ((isa prof).framed frameWrT F) dec keepRegs
      cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) X = true) :
    PartialEquivF prof F cL DL eL cR DR eR (Pre prof X) (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpre⟩ hrL hrR
  apply final_eq (prof := prof) hent.spNoWrap
  have hpc' : (mach prof).pc s = eL.zeroExtend 64 := congrArg (BitVec.zeroExtend 64) hpc
  have hretOk : (mach prof).retOk ((mach prof).reg s (isa prof).ra) := by
    dsimp only [mach, isa, retOk32]
    rw [regN_reg4 s NoCompiler.ISA.Armv7EM.Reg4.lr (by decide)]
    refine ⟨?_, ?_⟩
    · have hlt := (s.reg NoCompiler.ISA.Armv7EM.Reg4.lr).isLt
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans hlt pow32_lt_pow64F)]
      exact hent.lrNotExc
    · simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show (0 : Nat) < 64 by decide,
        decide_true, Bool.true_and, hent.lrThumb]
  have hretL : ¬ (mach prof).inDom DL ((mach prof).retPc ((mach prof).reg s (isa prof).ra)) := by
    intro ⟨_, hmem⟩
    dsimp only [mach, isa] at hmem
    rw [regN_reg4 s NoCompiler.ISA.Armv7EM.Reg4.lr (by decide), returnPc_eq] at hmem
    exact hent.retL hmem
  have hretR : ¬ (mach prof).inDom DR ((mach prof).retPc ((mach prof).reg s (isa prof).ra)) := by
    intro ⟨_, hmem⟩
    dsimp only [mach, isa] at hmem
    rw [regN_reg4 s NoCompiler.ISA.Armv7EM.Reg4.lr (by decide), returnPc_eq] at hmem
    exact hent.retR hmem
  have heR : (mach prof).pcValid (eR.zeroExtend 64) := by
    have := eR.isLt
    simp [mach, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans this pow32_lt_pow64F)]
    exact this
  let MF := Gen.Mach.framed (mach prof) (isa prof).sp frameWr F
  have hrL' : Core.Run (MF.step cL) (MF.inD DL) s sL := by
    rw [stepF_eq]
    rw [show MF.inD DL = (mach prof).inD DL from rfl, ← inD_eq_mach prof DL]; exact hrL
  have hrR' : Core.Run (MF.step cR) (MF.inD DR) (MF.setPc s (eR.zeroExtend 64)) sR := by
    have hset : MF.setPc s (eR.zeroExtend 64) = s.setPc eR := by simp [MF, Gen.Mach.framed, mach]
    rw [stepF_eq, hset]
    rw [show MF.inD DR = (mach prof).inD DR from rfl, ← inD_eq_mach prof DR]; exact hrR
  exact NoCompiler.Rel.Gen.checkWith_sound (M := MF)
    (Gen.Sym.framed (sym_sound prof) (frameSpec prof) F) hdec h s sL sR
    hpc' hent.live hretL hretR hretOk hpre hrL' hrR' hent.itClear heR

/-- `PartialEquivF` for the facts of `withEntry X` gives it for `X`'s own (the added facts hold
    at every entry). -/
theorem partialEquivF_of_withEntry {prof : Profile} {F : Nat} {cL cR : Code} {DL DR : Dom32}
    {eL eR : Addr32} {X : Cert} (hz : X.zone < 2 ^ 32)
    (h : PartialEquivF prof F cL DL eL cR DR eR (Pre prof (withEntry X)) (obsOf (withEntry X))) :
    PartialEquivF prof F cL DL eL cR DR eR (Pre prof X) (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpre⟩ hrL hrR
  exact h s sL sR ⟨hpc, hent, pre_withEntry hent.spNoWrap hz hpre⟩ hrL hrR

/-- `check` with the frame's facts at the stores through a base other than sp, on the
    certificate with the entry facts (`withEntry`). -/
def checkF (prof : Profile) (F : Nat) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X : Cert) : Bool :=
  decide (X.zone < 2 ^ 32) &&
    NoCompiler.Rel.Gen.checkWith ((isa prof).framed frameWrT F)
      (decArithWith (refutesT (withEntry X).table (withEntry X).search))
      keepRegs cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) (withEntry X)

theorem checkF_sound {prof : Profile} {F : Nat} {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32}
    {X : Cert} (h : checkF prof F cL DL eL cR DR eR X = true) :
    PartialEquivF prof F cL DL eL cR DR eR (Pre prof X) (obsOf X) := by
  simp only [checkF, Bool.and_eq_true, decide_eq_true_eq] at h
  exact partialEquivF_of_withEntry h.1
    (checkWithF_sound (decArithWith_sound (refutesT_sound _ _)) h.2)

/-- `checkV` (the table's refutations checked apart) with the frame's facts. -/
def checkVF (prof : Profile) (F : Nat) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X : Cert) : Bool :=
  decide (X.zone < 2 ^ 32) &&
    NoCompiler.Rel.Gen.checkWith ((isa prof).framed frameWrT F) (decArithWith (refutesV X.table))
      keepRegs cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) (withEntry X)

theorem checkVF_sound {prof : Profile} {F : Nat} {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32}
    {X : Cert} (h : checkVF prof F cL DL eL cR DR eR X = true) (ht : TableOk X.table) :
    PartialEquivF prof F cL DL eL cR DR eR (Pre prof X) (obsOf X) := by
  simp only [checkVF, Bool.and_eq_true, decide_eq_true_eq] at h
  exact partialEquivF_of_withEntry h.1 (checkWithF_sound (decArithWith_sound (refutesV_sound ht)) h.2)

/-- `checkVH` (goals proved by hand) with the frame's facts. -/
def checkVHF (prof : Profile) (F : Nat) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X : Cert) (hs : HandRefs) : Bool :=
  decide (X.zone < 2 ^ 32) &&
    NoCompiler.Rel.Gen.checkWith ((isa prof).framed frameWrT F) (decH hs (refutesV X.table))
      keepRegs cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) (withEntry X)

theorem checkVHF_sound {prof : Profile} {F : Nat} {cL cR : Code} {DL DR : Dom32}
    {eL eR : Addr32} {X : Cert} {hs : HandRefs} (h : checkVHF prof F cL DL eL cR DR eR X hs = true)
    (ht : TableOk X.table) (hh : HandOk hs) :
    PartialEquivF prof F cL DL eL cR DR eR (Pre prof X) (obsOf X) := by
  simp only [checkVHF, Bool.and_eq_true, decide_eq_true_eq] at h
  exact partialEquivF_of_withEntry h.1 (checkWithF_sound (decH_sound hh (refutesV_sound ht)) h.2)

/-- `checkF` with the goals proved by hand (native: the certificate's own refutations). -/
def checkHF (prof : Profile) (F : Nat) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X : Cert) (hs : HandRefs) : Bool :=
  decide (X.zone < 2 ^ 32) &&
    NoCompiler.Rel.Gen.checkWith ((isa prof).framed frameWrT F)
      (decH hs (refutesT (withEntry X).table (withEntry X).search))
      keepRegs cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) (withEntry X)

theorem checkHF_sound {prof : Profile} {F : Nat} {cL cR : Code} {DL DR : Dom32}
    {eL eR : Addr32} {X : Cert} {hs : HandRefs} (h : checkHF prof F cL DL eL cR DR eR X hs = true)
    (hh : HandOk hs) :
    PartialEquivF prof F cL DL eL cR DR eR (Pre prof X) (obsOf X) := by
  simp only [checkHF, Bool.and_eq_true, decide_eq_true_eq] at h
  exact partialEquivF_of_withEntry h.1
    (checkWithF_sound (decH_sound hh (refutesT_sound _ _)) h.2)


/-- A framed certificate has a side condition for each store through a
non-SP base. Check the decoded domain before erasing this condition. -/
def stackStoresOnly (c : Code) (entry : Addr32) (size : Nat) : Bool :=
  (List.range size).all fun n =>
    match c.instr (entry + BitVec.ofNat 32 n) with
    | some (.str _ _ rn _ _) | some (.strd _ _ rn _) => rn == NoCompiler.ISA.Armv7EM.Reg4.sp
    | _ => true

private theorem framedRun {prof : Profile} {F : Nat} {c : Code} {entry : Addr32}
    {size : Nat} {s t : State} (ok : stackStoresOnly c entry size = true)
    (run : Run prof c [(entry,size)] s t) :
    Core.Run (StepF prof F c) (InD [(entry,size)]) s t := by
  induction run with
  | done h => exact .done h
  | @step s u t active step _ ih =>
    refine .step active ⟨step, ?_⟩ ih
    intro a w written
    have bound : (s.pc - entry).toNat < size := by
      simpa [NoCompiler.Machine.Dom.mem, -BitVec.toNat_sub] using active.1
    unfold stackStoresOnly at ok
    have check := List.all_eq_true.mp ok _ (List.mem_range.mpr bound)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show entry + (s.pc - entry) = s.pc by bv_omega] at check
    unfold frameWr at written
    cases h : c.instr s.pc with
    | none => simp [h] at written
    | some i => cases i <;> simp [h] at check written <;> simp_all

theorem partial_of_stack_frame {prof : Profile} {F : Nat} {cL cR : Code}
    {eL eR : Addr32} {nL nR : Nat} {pre : State → Prop} {o : Obs}
    (framed : PartialEquivF prof F cL [(eL,nL)] eL cR [(eR,nR)] eR pre o)
    (l : stackStoresOnly cL eL nL = true) (r : stackStoresOnly cR eR nR = true) :
    PartialEquiv prof cL [(eL,nL)] eL cR [(eR,nR)] eR pre o :=
  fun s x y hp hl hr => framed s x y hp (framedRun l hl) (framedRun r hr)

end NoCompiler.ISA.Armv7EM.Rel
