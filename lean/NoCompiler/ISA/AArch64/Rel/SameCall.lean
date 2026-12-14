import NoCompiler.ISA.AArch64.Rel.Main
import NoCompiler.Rel.Checker.Gen.SameCall

/-!
# AArch64 functions that call the same unchanged callees

`checkC_sound`: a certificate accepted by `checkC` (the AArch64 checker with `Cert.same`,
Gen/SameCall.lean) proves `PartialEquivC X.same T` for **every** callee transformer `T` of the
class `CallT X.same X.frames`: the functions' runs where a call of a listed entry is one step `s ↦ T s`
(`StepC`). `CallT T`: the step returns to `x30`, running, and the registers other than `x30` and
the memory after it are a function of the registers other than `x30` and the memory before it
(the callee neither reads its return address nor the flags or vector registers as data). The
entries must lie in both domains (the checker checks it); the code images need no word there.

That the callee's real run, in the deployed file, is such a `T` (same bytes in both files, so
the same run, and no dependence on the return address: AAPCS64) is the deployment's hypothesis,
not shown here.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

/-- A callee's effect as one step (see the module doc). `frame`: a call of an entry of `es`
    returning to a named call site `(p, K)` of `fr` keeps the callee-saved registers
    (`preservedRegs`: x19–x29 and sp) and the caller's frame `[sp, sp + K)` (AAPCS64, and the
    callee writes nothing of the caller's frame: a hypothesis per call site). -/
structure CallT (es : List Word) (fr : List (Word × Nat)) (ab : List (Word × List Reg × List Reg))
    (T : Arm64.State → Arm64.State) : Prop where
  ret : ∀ s, (T s).pc = regN s 30 ∧ (T s).status = .Running
  /-- Two calls of the same entry that agree on the registers it reads (`Gen.abiIn`: sp and the
      certificate's `abi` registers, or all but x30) and on the memory agree after it on the
      registers it determines (`Gen.abiOut`) and on the memory. -/
  det : ∀ s s', s.pc ∈ es → s'.pc = s.pc →
    (∀ r, r < 32 → r ≠ 30 → NoCompiler.Rel.Gen.abiIn ab 31 s.pc r = true → regN s r = regN s' r) →
    NoCompiler.ISA.AArch64.mem s = NoCompiler.ISA.AArch64.mem s' →
    (∀ r, r < 32 → r ≠ 30 → NoCompiler.Rel.Gen.abiOut ab s.pc r = true →
      regN (T s) r = regN (T s') r) ∧
      NoCompiler.ISA.AArch64.mem (T s) = NoCompiler.ISA.AArch64.mem (T s')
  frame : ∀ s K, s.pc ∈ es → (regN s 30, K) ∈ fr →
    (∀ r ∈ preservedRegs, regN (T s) r.val = regN s r.val) ∧
      ∀ x : Word, (x - regN s 31).toNat < K →
        NoCompiler.ISA.AArch64.mem (T s) x = NoCompiler.ISA.AArch64.mem s x

/-- A step of a function whose calls of the entries `es` are the steps `T`. -/
def StepC (es : List Word) (T : Arm64.State → Arm64.State) (c : Code) (s t : Arm64.State) : Prop :=
  (s.pc ∉ es ∧ NoCompiler.ISA.AArch64.Step c Perm.top s t) ∨ (s.pc ∈ es ∧ t = T s)

/-- `PartialEquiv` for the functions with those calls. -/
def PartialEquivC (es : List Word) (T : Arm64.State → Arm64.State) (cL : Code) (DL : Dom)
    (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (pre : Arm64.State → Prop) (o : Obs) : Prop :=
  Core.PartialEquiv (StepC es T cL) (NoCompiler.ISA.AArch64.InD DL) (StepC es T cR)
    (NoCompiler.ISA.AArch64.InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ pre s) o.Eq

def machC (es : List Word) (T : Arm64.State → Arm64.State) : NoCompiler.Rel.Gen.Mach :=
  { mach with step := StepC es T }

/-- The symbolic step: none at a listed entry (the checker stops there). -/
def isaC (es : List Word) : NoCompiler.Rel.Gen.Isa :=
  { isa with sym := fun c ld pc σ => if es.contains pc then .stuck else sym c ld pc σ }

theorem sym_soundC (es : List Word) (T : Arm64.State → Arm64.State) :
    NoCompiler.Rel.Gen.Sym (machC es T) (isaC es) where
  ra_lt := sym_sound.ra_lt
  sp_lt := sym_sound.sp_lt
  xget_sound := sym_sound.xget_sound
  atCut_sound := sym_sound.atCut_sound
  inDom_iff := fun _ _ => decide_eq_true_iff
  cutOk_sound := fun _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
  calls_ok h := by simp [isaC, isa] at h
  sound := by
    intro c ld ρ σ s s' p hld hr hp hret hu step
    have hpc : s.pc = p := Rep.pcEq hr hp
    rcases step with ⟨hn, st⟩ | ⟨hin, _⟩
    · have hc : es.contains p = false := by
        rw [← hpc]; simpa using hn
      show NoCompiler.Rel.Gen.Covers mach 30 ρ s' (if es.contains p then .stuck else sym c ld p σ)
      rw [hc]
      exact sym_sound.sound c ld ρ σ s s' p hld hr hp hret hu st
    · have hc : es.contains p = true := by
        rw [← hpc]; simpa using hin
      show NoCompiler.Rel.Gen.Covers mach 30 ρ s' (if es.contains p then .stuck else sym c ld p σ)
      rw [hc]
      trivial

theorem sameCalls_of (es : List Word) (fr : List (Word × Nat)) {T : Arm64.State → Arm64.State}
    {ab : List (Word × List Reg × List Reg)}
    (hT : CallT es fr ab T) : NoCompiler.Rel.Gen.SameCalls (machC es T) 30 31 preservedRegs es fr ab where
  step := by
    intro c u w hu _ st
    rcases st with ⟨hn, _⟩ | ⟨_, rfl⟩
    · exact absurd hu hn
    · exact ⟨(hT.ret u).1, (hT.ret u).2, trivial⟩
  det := by
    intro c c' u u' w w' hu hpc st st' hr hm
    rcases st with ⟨hn, _⟩ | ⟨_, rfl⟩
    · exact absurd hu hn
    rcases st' with ⟨hn', _⟩ | ⟨_, rfl⟩
    · exact absurd (show u'.pc ∈ es from (show u'.pc = u.pc from hpc) ▸ hu) hn'
    exact hT.det u u' hu hpc hr hm
  frame := by
    intro c u w K hu _ st hK
    rcases st with ⟨hn, _⟩ | ⟨_, rfl⟩
    · exact absurd hu hn
    · exact hT.frame u K hu hK

/-- The AArch64 checker with same-callee calls (`Cert.same`). -/
def checkC (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  NoCompiler.Rel.Gen.checkWithC (isaC X.same) (decArithWith (refutesT X.table X.search))
    preservedRegs cL DL eL cR DR eR X

/-- **Soundness with same-callee calls**: for every callee transformer `T` of the class
    `CallT`, partial equivalence of the two functions whose calls of `X.same` are `T`. -/
theorem checkC_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : checkC cL DL eL cR DR eR X = true) {T : Arm64.State → Arm64.State}
    (hT : CallT X.same X.frames X.abi T) :
    PartialEquivC X.same T cL DL eL cR DR eR (Pre X) (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpre⟩ hrL hrR
  apply final_eq
  have e : mach.reg s 30 = reg s NoCompiler.ISA.AArch64.Reg.x30 :=
    regN_reg s NoCompiler.ISA.AArch64.Reg.x30
  exact NoCompiler.Rel.Gen.checkWithC_sound (M := machC X.same T) (sym_soundC X.same T)
    (decArithWith_sound (refutesT_sound X.table X.search)) h (sameCalls_of X.same X.frames hT) s sL sR hpc
    hent.live (e ▸ hent.retL) (e ▸ hent.retR) (e ▸ hent.retAligned) hpre hrL hrR trivial trivial

end NoCompiler.ISA.AArch64.Rel
