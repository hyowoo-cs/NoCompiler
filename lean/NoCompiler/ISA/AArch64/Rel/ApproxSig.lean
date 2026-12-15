import NoCompiler.ISA.AArch64.Rel.Approx
import NoCompiler.ISA.AArch64.Rel.SigPre

/-!
# Typed approximate equivalence

Two typed AArch64 functions (each meets its signature, the type checker's theorem) whose
error-bounded equivalence is proved (`ApproxEquiv`): from every state both signatures admit and in
which the floating-point inputs are in range (`ASpec.PreFP`), both runs finish, both meet their
signatures, and the observations agree up to the tolerances (`ObsEq`). The integer part of the
specification's precondition (the trip count's bound and multiple) is not assumed: the left
signature entails it (`intFacts`, `sigEntails`). Nothing of the type system changes; this file
only adds a theorem on top of `Meets` and `ApproxEquiv`.
-/

namespace NoCompiler.ISA.AArch64.Rel.Approx

open NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Approx NoCompiler.FP Arm64
open NoCompiler.ISA.AArch64.Typed
open NoCompiler.ISA.AArch64.Rel (mach Obs obsOf RelEntry sigPreOk2 sigEntails sigEntails_sound sigPre2_sound outsOk)

/-- The integer part of `ASpec.Pre` as entry facts: the trip count at most `N` and, when the
    multiple is a power of two `2^k > 1`, its low `k` bits zero. -/
def intFacts (S : ASpec) : List Tm :=
  match S.loop with
  | some L => [.bnot (.br .bltu (.lit (BitVec.ofNat 64 L.N)) L.n)] ++
      (if L.mul = 1 then [] else [.br .beq (.rop .and L.n (.lit (BitVec.ofNat 64 (L.mul - 1)))) (.lit 0)])
  | none => []

/-- The facts express the integer part: `N` a word, the multiple 1 or a power of two below `2^64`. -/
def intOk (S : ASpec) : Bool :=
  match S.loop with
  | some L => decide (L.N < 2 ^ 64) && (L.mul == 1 || (L.mul == 2 ^ L.mul.log2 && decide (L.mul.log2 < 64)))
  | none => true

/-- The rest of `ASpec.Pre`: the inputs' ranges, the arrays' elements finite and bounded, an output
    array the same as or disjoint from each array read. -/
def ASpec.PreFP (S : ASpec) (s : Arm64.State) : Prop :=
  RangesOk (NoCompiler.Rel.Gen.entryEnv (M := mach) s) S.dbl S.rng ∧
    (∀ L, S.loop = some L → ∀ q ∈ L.arrs, ∀ i, i < (L.n.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s)).toNat →
      finAt S.dbl S.w (mach.mem s) (q.1.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s) + BitVec.ofNat 64 (S.w * i)) q.2) ∧
    ∀ A L, S.aout = some A → S.loop = some L → ∀ q ∈ L.arrs,
      disjOk S.w (L.n.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s)).toNat (A.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s))
        (q.1.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s))

theorem and_low_mod (x : Word) (k : Nat) (hk : k < 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    omega)]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem pre_of_facts {S : ASpec} {s : Arm64.State} (hok : intOk S = true)
    (hf : ∀ f ∈ intFacts S, f.B (NoCompiler.Rel.Gen.entryEnv (M := mach) s) = true) (hp : S.PreFP s) : S.Pre s := by
  refine ⟨hp.1, ?_, hp.2.2⟩
  intro L hL
  simp only [intFacts, hL] at hf
  simp only [intOk, hL, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨hN, hm⟩ := hok
  have h1 := hf _ (List.mem_append_left _ (List.mem_singleton_self _))
  rw [ule_B] at h1
  refine ⟨?_, ?_, fun q hq i hi => hp.2.1 L hL q hq i hi⟩
  · rw [BitVec.le_def] at h1
    have e : (Tm.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s) (Tm.lit (BitVec.ofNat 64 L.N))).toNat = L.N := by
      show (BitVec.ofNat 64 L.N).toNat = L.N
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
    rw [e] at h1; exact h1
  · rcases hm with hm | ⟨hm, hk⟩
    · rw [hm]; exact Nat.mod_one _
    · by_cases h1m : L.mul = 1
      · rw [h1m]; exact Nat.mod_one _
      · have h2 := hf (.br .beq (.rop .and L.n (.lit (BitVec.ofNat 64 (L.mul - 1)))) (.lit 0)) (List.mem_append_right _ (by simp [h1m]))
        have h3 : (L.n.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s) &&& BitVec.ofNat 64 (L.mul - 1)) = 0#64 := by
          rw [B_eqLit, beq_iff_eq] at h2; exact h2
        rw [hm] at h3 ⊢
        have := and_low_mod (L.n.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s)) _ hk
        rw [h3] at this; simp at this; omega

/-- What a typed pair needs beyond the approximate check: the signatures entail the certificate's
    entry facts (`sigPreOk2`), the observation covers their outputs (`outsOk`), and the left
    signature entails the trip count's bound and multiple (`intFacts`). -/
def typedOk (σL σR : NoCompiler.Typed.Sig) (X : Cert) (S : ASpec) : Bool :=
  sigPreOk2 σL σR X.pre && outsOk σL σR X && intOk S && (intFacts S).all (sigEntails σL)

/-- **Typed approximate equivalence.** Both functions meet their signatures, the approximate
    checker's statement holds, the signatures entail the certificate's entry facts and the left one
    the trip count's bound and multiple. Then from every state both signatures admit with the
    floating-point inputs in range: both runs finish, both meet their signatures, and the
    observations agree up to the tolerances. -/
theorem approx_of_sig {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : NoCompiler.Typed.TokEnv}
    {σL σR : NoCompiler.Typed.Sig} {X : Cert} {S : ASpec}
    (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (ha : ApproxEquiv cL DL eL cR DR eR (NoCompiler.ISA.AArch64.Rel.Pre X) (obsOf X) S)
    (hty : typedOk σL σR X S = true)
    (s : Arm64.State) (a b : Logic.Val × NoCompiler.Typed.TokFp)
    (heL : Entry DL eL s) (hpL : (Sig.spec σL T).pre a s)
    (hmL : Mapped ((Sig.spec σL T).perm a s) s.mem)
    (heR : Entry DR eR (s.setPC eR)) (hpR : (Sig.spec σR T).pre b (s.setPC eR))
    (hmR : Mapped ((Sig.spec σR T).perm b (s.setPC eR)) (s.setPC eR).mem)
    (hkL : Protected cL ((Sig.spec σL T).perm a s))
    (hkR : Protected cR ((Sig.spec σR T).perm b (s.setPC eR))) (hfp : S.PreFP s) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPC eR) sR) ∧
    (∀ sL, Run cL DL s sL → (Sig.spec σL T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPC eR) sR → (Sig.spec σR T).Done b (s.setPC eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPC eR) sR → ObsEq (obsOf X) S.toF s sL sR) := by
  simp only [typedOk, Bool.and_eq_true] at hty
  obtain ⟨⟨⟨hpre, -⟩, hok⟩, hsig⟩ := hty
  have hS : S.Pre s := pre_of_facts hok
    (fun f hf => sigEntails_sound (List.all_eq_true.1 hsig f hf) hpL) hfp
  have xL := hL a s heL hpL hmL hkL
  have xR := hR b _ heR hpR hmR hkR
  have hent : RelEntry DL DR s :=
    ⟨heL.live, heL.ret, by simpa [NoCompiler.ISA.AArch64.reg, State.setPC] using heR.ret, heL.retAligned⟩
  exact Core.equiv_of_exec (stepL := NoCompiler.ISA.AArch64.Step cL Perm.top)
    (stepR := NoCompiler.ISA.AArch64.Step cR Perm.top)
    (stepL' := NoCompiler.ISA.AArch64.Step cL ((Sig.spec σL T).perm a s))
    (stepR' := NoCompiler.ISA.AArch64.Step cR ((Sig.spec σR T).perm b (s.setPC eR)))
    (inL := NoCompiler.ISA.AArch64.InD DL) (inR := NoCompiler.ISA.AArch64.InD DR)
    (pre := fun s => s.pc = eL ∧ RelEntry DL DR s ∧ NoCompiler.ISA.AArch64.Rel.Pre X s ∧ S.Pre s) (obs := ObsEq (obsOf X) S.toF)
    (enterL := fun s => s) (enterR := fun s => s.setPC eR)
    (QL := fun s s' => (Sig.spec σL T).Done a s s') (QR := fun s s' => (Sig.spec σR T).Done b (s.setPC eR) s')
    (fun _ _ h => step_top h) (fun _ _ _ h1 h2 => step_restrict h1 h2)
    (fun _ _ h => step_top h) (fun _ _ _ h1 h2 => step_restrict h1 h2)
    ha s xL xR ⟨heL.pc, hent, sigPre2_sound hpre hpL hpR, hS⟩

end NoCompiler.ISA.AArch64.Rel.Approx
