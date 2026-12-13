import NoCompiler.ISA.AArch64.Rel.ApproxInfer
import NoCompiler.ISA.AArch64.Rel.Main

/-!
# Error-bounded equivalence of AArch64 functions

`ApproxEquiv`: like `PartialEquiv` (Spec.lean), except that the declared floating-point outputs
(`ASpec.outs`: a float of `ASpec.dbl`'s precision stored at an address given over the entry
registers) need only be finite floats within `ASpec.eps` of each other, under a precondition on the
declared inputs (`ASpec.rng`: finite floats of bounded magnitude). Every other observation, memory
outside the outputs included, stays bit-exact.

`checkA`: the relational checker with an approximate return check (`approxFinal`): the outputs by
`approxOk` (ApproxInfer.lean), the rest of memory by `memEqX` (`memEq` that also lets a store
inside an output differ). `checkA_sound`: an accepted certificate proves `ApproxEquiv`.
At first: no cuts (straight-line or fully unrolled code), one entry memory.
-/
namespace NoCompiler.ISA.AArch64.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.FP Arm64
open NoCompiler.ISA.AArch64 (preservedRegs)
open NoCompiler.ISA.AArch64.Rel (mach isa Obs obsOf RelEntry sym_sound)

/-- What is approximate, and how much. -/
structure ASpec where
  dbl : Bool
  /-- Inputs: a term over the entry state (`var r`: register `r`, `var (vS j 0)`: the low lane
      of vector register `j`, loads from `mvar 0`) and a bound on its magnitude. -/
  rng : List (Tm × Rat)
  /-- Addresses of the outputs, over the entry registers. -/
  outs : List Tm
  eps : Rat

/-- An output's width in bytes. -/
def ASpec.w (S : ASpec) : Nat := if S.dbl then 8 else 4

/-- The input precondition, on the entry state. -/
def ASpec.Pre (S : ASpec) (s : Arm64.State) : Prop := RangesOk (entryEnv (M := mach) s) S.dbl S.rng

/-- The value an output holds in a final state. -/
def outVal (S : ASpec) (s0 s : Arm64.State) (A : Tm) : Option Rat :=
  valW S.dbl (BitVec.ofNat 64 (readLE (NoCompiler.ISA.AArch64.mem s) (A.W (entryEnv (M := mach) s0)) S.w))

/-- The observation: `Obs.Eq` with the memory comparison exempting the outputs, and the outputs
    finite and within `eps`. -/
def ObsEq (o : Obs) (S : ASpec) (s0 sL sR : Arm64.State) : Prop :=
  sL.pc = sR.pc ∧ sL.status = sR.status ∧
    (∀ r ∈ o.outs ++ preservedRegs, NoCompiler.ISA.AArch64.reg sL r = NoCompiler.ISA.AArch64.reg sR r) ∧
    (∀ x, ¬ (Spec.stackRegion s0 o.zone).mem x →
      (∀ A ∈ S.outs, S.w ≤ (x - A.W (entryEnv (M := mach) s0)).toNat) →
      NoCompiler.ISA.AArch64.mem sL x = NoCompiler.ISA.AArch64.mem sR x) ∧
    (∀ A ∈ S.outs, ∃ vL vR, outVal S s0 sL A = some vL ∧ outVal S s0 sR A = some vR ∧
      (vL - vR).abs ≤ S.eps)

def ApproxEquiv (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (pre : Arm64.State → Prop) (o : Obs) (S : ASpec) : Prop :=
  Core.PartialEquiv (NoCompiler.ISA.AArch64.Step cL Perm.top) (NoCompiler.ISA.AArch64.InD DL)
    (NoCompiler.ISA.AArch64.Step cR Perm.top) (NoCompiler.ISA.AArch64.InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ pre s ∧ S.Pre s)
    (ObsEq o S)

/-! ## The check -/

/-- Terms over the entry registers only. -/
def regOnly : Tm → Bool
  | .var i => decide (i < 32)
  | .lit _ => true
  | .rop _ a b | .rwop _ a b => regOnly a && regOnly b
  | .uop _ a | .sh _ a _ | .shw _ a _ => regOnly a
  | _ => false

theorem regOnly_W {ρ ρ' : Env} (h : ∀ i, i < 32 → ρ.w i = ρ'.w i) :
    ∀ t : Tm, regOnly t = true → t.W ρ = t.W ρ' := by
  intro t
  induction t with
  | var i => intro hr; simp only [regOnly, decide_eq_true_eq] at hr; exact h i hr
  | lit _ => intro _; rfl
  | rop op a b iha ihb =>
    intro hr; simp only [regOnly, Bool.and_eq_true] at hr
    show evalR op (a.W ρ) (b.W ρ) = evalR op (a.W ρ') (b.W ρ'); rw [iha hr.1, ihb hr.2]
  | rwop op a b iha ihb =>
    intro hr; simp only [regOnly, Bool.and_eq_true] at hr
    show evalRW op (a.W ρ) (b.W ρ) = evalRW op (a.W ρ') (b.W ρ'); rw [iha hr.1, ihb hr.2]
  | uop op a iha => intro hr; show evalU op (a.W ρ) = evalU op (a.W ρ'); rw [iha hr]
  | sh op a n iha => intro hr; show evalSh op (a.W ρ) n = evalSh op (a.W ρ') n; rw [iha hr]
  | shw op a n iha => intro hr; show evalShW op (a.W ρ) n = evalShW op (a.W ρ') n; rw [iha hr]
  | _ => intro hr; simp [regOnly] at hr

/-- The `w'` bytes at `b` lie inside the `w` bytes at `A`. -/
def inside (A : Tm) (w : Nat) (b : Tm) (w' : Nat) : Bool :=
  match ((lin b).sub (lin A)).const? with
  | some k => decide (k.toNat + w' ≤ w)
  | none => false

theorem inside_sound (ρ : Env) {A b : Tm} {w w' : Nat} (h : inside A w b w' = true) {x : Word}
    (hx : (x - b.W ρ).toNat < w') (hw : w ≤ 8) : (x - A.W ρ).toNat < w := by
  unfold inside at h
  split at h
  · rename_i k hk
    have hk' := LinW.const?_eval ρ hk
    simp only [LinW.eval_sub, lin_eval] at hk'
    simp only [decide_eq_true_eq] at h
    have eb : b.W ρ = A.W ρ + k := by rw [← hk']; bv_omega
    rw [eb] at hx
    have hkn : k.toNat < 2 ^ 64 := k.isLt
    bv_omega
  · cases h

/-- `memEq` (outside the zone) that also passes a store inside an output. -/
def memEqX (eq : Tm → Tm → Bool) (z : Nat) (S : ASpec) (ML MR : Tm) : Bool :=
  ML == MR ||
    (Rel.base ML == Rel.base MR &&
      (stores ML ++ stores MR).all fun p =>
        inZone isa z p.1 p.2 || S.outs.any (fun A => inside A S.w p.1 p.2) ||
          wordEq eq ML MR p.1 p.2 ||
          (List.range p.2).all fun i => eq (byteAt ML p.1 i) (byteAt MR p.1 i))

theorem memEqX_sound (ρ : Env) {eq : Tm → Tm → Bool} (heq : ∀ a b, eq a b = true → a.W ρ = b.W ρ)
    {z : Nat} {S : ASpec} {ML MR : Tm} (h : memEqX eq z S ML MR = true) (x : Word)
    (hz : ¬ (zoneRegion (ρ.w isa.sp) z).mem x) (ho : ∀ A ∈ S.outs, S.w ≤ (x - A.W ρ).toNat) :
    ML.M ρ x = MR.M ρ x := by
  unfold memEqX at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with e | ⟨hb, hall⟩
  · rw [e]
  · by_cases hin : ∃ p ∈ stores ML ++ stores MR, (x - p.1.W ρ).toNat < p.2
    · obtain ⟨p, hp, hlt⟩ := hin
      have := hall p hp
      simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at this
      rcases this with ((hzn | ⟨A, hA, hins⟩) | hw) | hbytes
      · exact absurd (inZone_sound isa ρ hzn hlt) hz
      · have hw8 : S.w ≤ 8 := by unfold ASpec.w; split <;> omega
        exact absurd (inside_sound ρ hins hlt hw8) (Nat.not_lt.2 (ho A hA))
      · have := wordEq_byte ρ heq hw _ hlt
        rwa [add_ofNat_sub] at this
      · have e := hbytes _ hlt
        have e2 := heq _ _ e
        rw [byteAt_W, byteAt_W, add_ofNat_sub] at e2
        exact eq_of_read8 e2
    · have hn : ∀ p ∈ stores ML ++ stores MR, p.2 ≤ (x - p.1.W ρ).toNat := fun p hp =>
        Nat.le_of_not_lt fun hl => hin ⟨p, hp, hl⟩
      rw [M_of_not_stores ρ x ML (fun p hp => hn p (List.mem_append_left _ hp)),
        M_of_not_stores ρ x MR (fun p hp => hn p (List.mem_append_right _ hp)), hb]

/-- The approximate return check. -/
def approxFinal (dec : Path → Tm → Option Bool) (X : Cert) (S : ASpec) : SegmentChecks where
  final := fun L R P =>
    isa.cutOk L R &&
      ((X.outs ++ preservedRegs).all (fun r => eqUnder dec 4 P (get L r) (get R r)) &&
        (memEqX (eqUnder dec 4 P) X.zone S L.mem R.mem &&
          S.outs.all fun A => approxOk S.rng S.dbl S.eps
            (low32 S.dbl (nf (.ld (ldOfWidth S.w) L.mem A)))
            (low32 S.dbl (nf (.ld (ldOfWidth S.w) R.mem A)))))

/-- The inputs in the checker's canonical form (the terms the symbolic states hold). -/
def ASpec.normed (S : ASpec) : ASpec := { S with rng := S.rng.map fun p => (norm p.1, p.2) }

theorem ASpec.normed_ok {ρ : Env} {S : ASpec} (h : RangesOk ρ S.dbl S.rng) : RangesOk ρ S.dbl S.normed.rng := by
  intro p hp
  simp only [ASpec.normed, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨v, hv, hb⟩ := h q hq
  exact ⟨v, by rw [norm_W]; exact hv, hb⟩

/-- The checker: straight-line segments (no cuts), one entry memory, outputs over the entry
    registers. -/
def checkWithA (dec : Path → Tm → Option Bool) (cL : Code) (DL : Dom) (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (X : Cert) (S : ASpec) : Bool :=
  X.cuts.isEmpty && X.entryMemR == 0 && S.outs.all regOnly &&
    checkWithChecks isa (decLem X.lemmas dec) (approxFinal (decLem X.lemmas dec) X S.normed) (fun _ _ p => p)
      cL DL cR DR X (entrySide eL) (X.rightEntry eR)

def checkA (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert)
    (S : ASpec) : Bool :=
  checkWithA (decArithWith (refutesT X.table X.search)) cL DL eL cR DR eR X S

def checkAV (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert)
    (S : ASpec) : Bool :=
  checkWithA (decArithWith (refutesV X.table)) cL DL eL cR DR eR X S

/-! ## Soundness -/

theorem ld_out_W (ρ : Env) (S : ASpec) (Mt A : Tm) :
    (nf (.ld (ldOfWidth S.w) Mt A)).W ρ = BitVec.ofNat 64 (readLE (Mt.M ρ) (A.W ρ) S.w) := by
  rw [nf_W]
  exact ld_width_W ρ Mt A (by unfold ASpec.w; split <;> rfl)

theorem checkWithA_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert} {S : ASpec}
    (h : checkWithA dec cL DL eL cR DR eR X S = true) :
    ApproxEquiv cL DL eL cR DR eR (Rel.Pre X) (obsOf X) S := by
  intro s sL sR ⟨hpc, hent, hpre, hrng⟩ hrL hrR
  unfold checkWithA at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hcuts, hmemR⟩, hreg⟩, hck⟩ := h
  have hdec' := decLem_sound (ls := X.lemmas) hdec
  have era : (entryEnv (M := mach) s).w isa.ra = mach.reg s isa.ra := by
    simp [entryEnv, Gen.regN, isa]
  have hctx : Gen.Ctx (M := mach) isa (entryEnv (M := mach) s) s DL DR X.entryMemR
      (mach.mem (mach.setPc s eR)) :=
    ⟨by rw [era]; exact hent.retL, by rw [era]; exact hent.retR, by rw [era]; exact hent.retAligned,
      fun i hi => by simp [entryEnv, Gen.regN, hi], rfl, fun h => absurd hmemR h⟩
  have hR : Gen.Rep mach isa.ra (entryEnv (M := mach) s) (X.rightEntry eR) (mach.setPc s eR) := by
    have e : entryEnv (M := mach) (mach.setPc s eR) = entryEnv (M := mach) s := by
      have : Gen.regN (M := mach) (mach.setPc s eR) = Gen.regN (M := mach) s := by
        funext r; rfl
      rfl
    have := entrySide_rep (M := mach) isa.ra (mach.setPc s eR) eR (mach.setPc_pc s eR trivial)
      ((mach.setPc_live s eR).2 hent.live) ((mach.setPc_xinit s eR).2 trivial)
    rw [e] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, mach.setPc_mem s eR, this.2.2.2.2.2⟩
  have hL := entrySide_rep (M := mach) isa.ra s eL hpc hent.live trivial
  exact checkWith_sound_with (M := mach) (Inv := fun env => env.u = fpU ∧ RangesOk env S.dbl S.normed.rng)
    (Observation := ObsEq (obsOf X) S s) sym_sound hdec' hck
    (fun _ _ _ _ _ h => h) (fun C _ _ _ _ _ _ _ hC => by rw [hcuts] at hC; cases hC)
    hctx hL hR rfl rfl (factsPath_holds hpre) ⟨rfl, ASpec.normed_ok hrng⟩
    (fun env a b path u v inv hpath checked ctx left right hpcab _ => by
      obtain ⟨hu, hr⟩ := inv
      simp only [approxFinal, Bool.and_eq_true, List.all_eq_true] at checked
      obtain ⟨_, hregs, hmem, hout⟩ := checked
      have eqs (x y : Tm) (h : eqUnder (decLem X.lemmas dec) 4 path x y = true) :=
        eqUnder_sound hdec' 4 path x y h hpath
      have hA : ∀ A ∈ S.outs, A.W env = A.W (entryEnv (M := mach) s) := fun A hA =>
        regOnly_W (fun i hi => by rw [ctx.regs i hi]; simp [entryEnv, Gen.regN, hi]) A (hreg A hA)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have a1 := left.1; have b1 := right.1; rw [hpcab] at a1
        change mach.pc u = mach.pc v
        revert a1 b1; cases b.pc <;> intro a1 b1 <;> simp only at a1 b1 <;> rw [a1, b1]
      · exact left.2.1.trans right.2.1.symm
      · intro r hr
        have e := eqs _ _ (hregs r hr)
        have := (left.get r.isLt).symm.trans (e.trans (right.get r.isLt))
        exact (NoCompiler.ISA.AArch64.Rel.regN_reg (u : Arm64.State) r).symm.trans
          (this.trans (NoCompiler.ISA.AArch64.Rel.regN_reg (v : Arm64.State) r))
      · intro x hx ho
        have m1 := left.2.2.2.2.1; have m2 := right.2.2.2.2.1
        change NoCompiler.ISA.AArch64.mem u = _ at m1
        change NoCompiler.ISA.AArch64.mem v = _ at m2
        rw [m1, m2]
        refine memEqX_sound env eqs hmem x ?_ (fun A hA' => by rw [hA A hA']; exact ho A hA')
        have e : env.w isa.sp = reg s Reg.sp := by
          rw [ctx.regs isa.sp (by decide)]; exact regN_reg s Reg.sp
        simp only [zoneRegion, Spec.stackRegion, e] at hx ⊢
        exact hx
      · intro A hA'
        obtain ⟨vL, vR, h1, h2, h3⟩ := approxOk_sound hr hu (hout A hA')
        change valW S.dbl ((low32 S.dbl _).W env) = _ at h1
        change valW S.dbl ((low32 S.dbl _).W env) = _ at h2
        rw [low32_val, ld_out_W, hA A hA'] at h1
        rw [low32_val, ld_out_W, hA A hA'] at h2
        have m1 := left.2.2.2.2.1
        have m2 := right.2.2.2.2.1
        change NoCompiler.ISA.AArch64.mem u = _ at m1
        change NoCompiler.ISA.AArch64.mem v = _ at m2
        refine ⟨vL, vR, ?_, ?_, h3⟩
        · unfold outVal; rw [m1]; exact h1
        · unfold outVal; rw [m2]; exact h2)
    hrL hrR

/-- **Soundness**: an accepted certificate proves error-bounded equivalence. -/
theorem checkA_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert} {S : ASpec}
    (h : checkA cL DL eL cR DR eR X S = true) : ApproxEquiv cL DL eL cR DR eR (Rel.Pre X) (obsOf X) S :=
  checkWithA_sound (decArithWith_sound (refutesT_sound X.table X.search)) h

theorem checkAV_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert} {S : ASpec}
    (h : checkAV cL DL eL cR DR eR X S = true) (ht : TableOk X.table) :
    ApproxEquiv cL DL eL cR DR eR (Rel.Pre X) (obsOf X) S :=
  checkWithA_sound (decArithWith_sound (refutesV_sound ht)) h

end NoCompiler.ISA.AArch64.Rel.Approx
