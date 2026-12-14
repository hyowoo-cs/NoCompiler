import NoCompiler.ISA.AArch64.Rel.Hand
import NoCompiler.Rel.Checker.Gen.Frame

/-!
# AArch64 with a private stack frame (`frame F` in a certificate)

`PartialEquivF F`: partial equivalence over the runs whose loads and stores (`ldr`/`str`,
`ldp`/`stp`, general and SIMD) through a base register other than sp miss `[sp, sp + F)` (`StepF`). After a prologue that lowers
sp by `F` that is the function's own frame (the saved return address, the callee-saved
registers), and AAPCS64 gives the assumption: no pointer a caller passes points into a frame the
call has just made. Before the prologue and after the epilogue the same `F` bytes above sp are
the caller's, which the functions this is used for do not access through an argument.

`checkF F`: the checker with `Gen.Isa.framed`, the accesses' facts on the path
(`Gen.Sym.framed`); `checkF_sound`, `checkHF_sound` (with goals proved by hand).
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

/-- The base register of an addressing mode. -/
def addrBase : AddrMode → Arm64.Reg
  | .Offset b _ | .UnscaledOffset b _ | .PreIndex b _ | .PostIndex b _ | .RegOffset b _ _ _ => b

/-- A load's or store's addressing mode and the bytes it accesses from the effective address
(general and SIMD `ldr`/`str`, `ldp`/`stp`). -/
def frameSt : Arm64.Instr → Option (AddrMode × Nat)
  | .str sz _ addr => some (addr, sz.bytes)
  | .stp w _ _ addr => some (addr, 2 * (pairSz w false).bytes)
  | .ldr _ sz _ _ addr => some (addr, sz.bytes)
  | .ldp w signed _ _ addr => some (addr, 2 * (pairSz w signed).bytes)
  | .strSimd sz _ addr | .ldrSimd sz _ addr => some (addr, sz.bytes)
  | .stpSimd sz _ _ addr | .ldpSimd sz _ _ addr => some (addr, 2 * sz.bytes)
  | _ => none

/-- The bytes the instruction at `s.pc` loads or stores through a base other than sp. -/
def frameWr (c : Code) (s : Arm64.State) : Option (Word × Nat) :=
  match instrAt c s.pc with
  | some i =>
    match frameSt i with
    | some (addr, w) => if addrBase addr = .sp then none else some ((evalAddrMode s addr).1, w)
    | none => none
  | none => none

/-- The same on a symbolic state at `p`. -/
def frameWrT (c : Code) (p : Word) (σ : Side) : Option (Tm × Nat) :=
  match instrAt c p with
  | some i =>
    match frameSt i with
    | some (addr, w) => if addrBase addr = .sp then none else some ((addrT σ addr).1, w)
    | none => none
  | none => none

/-- The instruction at `p` stores (general or SIMD `str`, `stp`). -/
def frameStT (c : Code) (p : Word) : Bool :=
  match instrAt c p with
  | some (.str ..) | some (.stp ..) | some (.strSimd ..) | some (.stpSimd ..) => true
  | _ => false

def frameSpec : Gen.FrameSpec mach isa where
  wr := frameWr
  wrT := frameWrT
  st := frameStT
  wrT_sound := by
    intro c p σ s ρ a w h hr hp
    have hpc : s.pc = p := Rep.pcEq hr hp
    unfold frameWrT at h
    unfold frameWr
    rw [hpc]
    rcases hi : instrAt c p with _ | i <;> rw [hi] at h
    · cases h
    · simp only at h ⊢
      rcases hf : frameSt i with _ | ⟨addr, w'⟩ <;> rw [hf] at h
      · cases h
      · simp only at h ⊢
        by_cases hb : addrBase addr = .sp
        · simp only [hb, ↓reduceIte] at h; cases h
        · simp only [hb, ↓reduceIte] at h ⊢
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [(addrT_ok hr addr).1]

/-- A step that keeps the frame: a load or store through a base other than sp misses `[sp, sp + F)`. -/
def StepF (F : Nat) (c : Code) (s s' : Arm64.State) : Prop :=
  Step c Perm.top s s' ∧ ∀ a w, frameWr c s = some (a, w) → Gen.Disj a w s.sp F

/-- `PartialEquiv` over the runs that keep a frame of `F` bytes. -/
def PartialEquivF (F : Nat) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (pre : Arm64.State → Prop) (o : Obs) : Prop :=
  Core.PartialEquiv (StepF F cL) (InD DL) (StepF F cR) (InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ pre s) o.Eq

theorem stepF_eq (F : Nat) (c : Code) :
    (Gen.Mach.framed mach isa.sp frameWr F).step c = StepF F c := by
  funext s s'
  show (Step c Perm.top s s' ∧ ∀ a w, frameWr c s = some (a, w) → Gen.Disj a w (regN s 31) F) = _
  rw [regN_31 s]
  rfl

theorem checkWithF_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {F : Nat}
    {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : Gen.checkWith (isa.framed frameWrT F frameStT) dec preservedRegs cL DL eL cR DR eR X = true) :
    PartialEquivF F cL DL eL cR DR eR (Pre X) (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpre⟩ hrL hrR
  apply final_eq
  have e : mach.reg s isa.ra = reg s NoCompiler.ISA.AArch64.Reg.x30 :=
    regN_reg s NoCompiler.ISA.AArch64.Reg.x30
  rw [← stepF_eq] at hrL hrR
  exact Gen.checkWith_sound (M := Gen.Mach.framed mach isa.sp frameWr F)
    (Gen.Sym.framed sym_sound frameSpec F) hdec h s sL sR hpc hent.live
    (e ▸ hent.retL) (e ▸ hent.retR) (e ▸ hent.retAligned) hpre hrL hrR trivial trivial

def checkF (F : Nat) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) : Bool :=
  Gen.checkWith (isa.framed frameWrT F frameStT) (decArithWith (refutesT X.table X.search)) preservedRegs
    cL DL eL cR DR eR X

theorem checkF_sound {F : Nat} {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : checkF F cL DL eL cR DR eR X = true) :
    PartialEquivF F cL DL eL cR DR eR (Pre X) (obsOf X) :=
  checkWithF_sound (decArithWith_sound (refutesT_sound X.table X.search)) h

def checkHF (F : Nat) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (hs : HandRefs) : Bool :=
  Gen.checkWith (isa.framed frameWrT F frameStT) (decH hs (refutesT X.table X.search)) preservedRegs
    cL DL eL cR DR eR X

theorem checkHF_sound {F : Nat} {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    {hs : HandRefs} (h : checkHF F cL DL eL cR DR eR X hs = true) (hh : HandOk hs) :
    PartialEquivF F cL DL eL cR DR eR (Pre X) (obsOf X) :=
  checkWithF_sound (decH_sound hh (refutesT_sound X.table X.search)) h

end NoCompiler.ISA.AArch64.Rel
