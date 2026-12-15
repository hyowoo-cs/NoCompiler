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

/-- Two ranges of `L` bytes from `a` and `b`, neither wrapping and apart: a byte of the second is
    not within `L` bytes past the first. -/
theorem disj_nat (A B : Word) (L w j bb : Nat) (hL : L < 2 ^ 64) (hA : A.toNat + L ≤ 2 ^ 64)
    (hB : B.toNat + L ≤ 2 ^ 64) (hs : A.toNat + L ≤ B.toNat ∨ B.toNat + L ≤ A.toNat)
    (hx : w * j + bb < L) :
    ¬ (B + BitVec.ofNat 64 (w * j) + BitVec.ofNat 64 bb - A).toNat < L := by
  have := A.isLt; have := B.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  have e1 : w * j % 2 ^ 64 = w * j := Nat.mod_eq_of_lt (by omega)
  have e2 : bb % 2 ^ 64 = bb := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2]
  have e3 : (B.toNat + w * j) % 2 ^ 64 = B.toNat + w * j := Nat.mod_eq_of_lt (by omega)
  rw [e3]
  have e4 : (B.toNat + w * j + bb) % 2 ^ 64 = B.toNat + w * j + bb := Nat.mod_eq_of_lt (by omega)
  rw [e4]
  omega

/-- The output array (`A`) and an array read (`B`), `n` elements of `w` bytes: the same, or
    apart without wrapping (`L = n · w`). -/
def disjT (w : Nat) (n A B : Tm) : Tm :=
  let L : Tm := .rop .mul n (.lit (BitVec.ofNat 64 w))
  let last := fun (X : Tm) => Tm.rop .add (.rop .add X L) (.lit (-1))
  orT (eqT B A) (orT (eqT L (.lit 0))
    (andT [.bnot (.br .bltu (last A) A), .bnot (.br .bltu (last B) B),
      orT (.br .bltu (last A) B) (.br .bltu (last B) A)]))

theorem mulW_toNat (x : Word) (w : Nat) (hw : w * x.toNat < 2 ^ 64) :
    (x * BitVec.ofNat 64 w).toNat = w * x.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rcases Nat.eq_zero_or_pos x.toNat with h0 | h0
  · rw [h0]; simp
  · have : w < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right w h0) hw
    rw [Nat.mod_eq_of_lt this, Nat.mul_comm, Nat.mod_eq_of_lt hw]

theorem lastW (X L : Word) (hL : 1 ≤ L.toNat) :
    (X + L + (-1 : Word)).toNat = (X.toNat + L.toNat - 1) % 2 ^ 64 := by
  have hm : (-1 : Word).toNat = 2 ^ 64 - 1 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_add, hm, Nat.mod_add_mod]
  have := X.isLt; have := L.isLt
  rw [show X.toNat + L.toNat + (2 ^ 64 - 1) = (X.toNat + L.toNat - 1) + 2 ^ 64 by omega,
    Nat.add_mod_right]

theorem nowrap_of {X L : Word} (hL : 1 ≤ L.toNat) (h : ¬ (X + L + (-1 : Word)) < X) :
    X.toNat + L.toNat ≤ 2 ^ 64 := by
  rw [BitVec.lt_def, lastW X L hL] at h
  have := X.isLt; have := L.isLt
  by_cases hc : X.toNat + L.toNat - 1 < 2 ^ 64
  · omega
  · rw [show X.toNat + L.toNat - 1 = (X.toNat + L.toNat - 1 - 2 ^ 64) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem before_of {X Y L : Word} (hL : 1 ≤ L.toNat) (hX : X.toNat + L.toNat ≤ 2 ^ 64)
    (h : (X + L + (-1 : Word)) < Y) : X.toNat + L.toNat ≤ Y.toNat := by
  rw [BitVec.lt_def, lastW X L hL, Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem lt_B (ρ : NoCompiler.Rel.Env) (a b : Tm) : (Tm.br .bltu a b).B ρ = true ↔ a.W ρ < b.W ρ := by
  simp only [Tm.B, Tm.eval, V.B_b, Tm.eval_W, evalBr, BitVec.ult, BitVec.lt_def]
  exact decide_eq_true_iff

theorem disjT_sound {ρ : NoCompiler.Rel.Env} {w : Nat} {n A B : Tm} (hw : w * (n.W ρ).toNat < 2 ^ 64)
    (h : (disjT w n A B).B ρ = true) : disjOk w (n.W ρ).toNat (A.W ρ) (B.W ρ) := by
  unfold disjT at h
  have hLW : (Tm.W ρ (.rop .mul n (.lit (BitVec.ofNat 64 w)))).toNat = w * (n.W ρ).toNat :=
    mulW_toNat (n.W ρ) w hw
  generalize hLt : Tm.W ρ (.rop .mul n (.lit (BitVec.ofNat 64 w))) = Lw at hLW
  simp only [orT_B, eqT_B, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h | h
  · exact Or.inl h
  · right
    intro j hj bb hb
    exfalso
    have h0 : Lw.toNat = 0 := by
      have : Tm.W ρ (.rop .mul n (.lit (BitVec.ofNat 64 w))) = 0#64 := h
      rw [hLt] at this; rw [this]; rfl
    rw [hLW] at h0
    rcases Nat.mul_eq_zero.1 h0 with h0 | h0 <;> omega
  · right
    intro j hj bb hb
    have hm := andT_B ρ _ h
    have f1 := hm _ (List.mem_cons_self ..)
    have f2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have f3 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hpos : 1 ≤ Lw.toNat := by
      rw [hLW]; exact Nat.mul_pos (by omega) (by omega)
    have hjb : w * j + bb < w * (n.W ρ).toNat := by
      have : w * (j + 1) ≤ w * (n.W ρ).toNat := Nat.mul_le_mul_left w (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    have g1 := (ule_B ρ _ _).1 f1
    have g2 := (ule_B ρ _ _).1 f2
    simp only [orT_B, Bool.or_eq_true, lt_B] at f3
    have eA : ∀ X : Tm, Tm.W ρ (Tm.rop .add (.rop .add X (.rop .mul n (.lit (BitVec.ofNat 64 w)))) (.lit (-1))) =
        X.W ρ + Lw + (-1 : Word) := fun X => by rw [← hLt]; rfl
    rw [eA A] at g1; rw [eA B] at g2; rw [eA A, eA B] at f3
    have nA0 := nowrap_of hpos (BitVec.not_lt.2 g1)
    have nB0 := nowrap_of hpos (BitVec.not_lt.2 g2)
    have hL64 : Lw.toNat < 2 ^ 64 := Lw.isLt
    have nA := nA0; have nB := nB0
    rw [hLW] at nA nB hL64
    have hs : (A.W ρ).toNat + w * (n.W ρ).toNat ≤ (B.W ρ).toNat ∨
        (B.W ρ).toNat + w * (n.W ρ).toNat ≤ (A.W ρ).toNat := by
      rcases f3 with f | f
      · left; have := before_of hpos nA0 f; rw [hLW] at this; exact this
      · right; have := before_of hpos nB0 f; rw [hLW] at this; exact this
    exact disj_nat _ _ _ w j bb hL64 nA nB hs hjb

/-- The integer part of `ASpec.Pre` as entry facts: the trip count at most `N`; when the
    multiple is a power of two `2^k > 1`, its low `k` bits zero; a map loop's output array the
    same as or apart from each array read (`disjT`; from the signature's capabilities). -/
def intFacts (S : ASpec) : List Tm :=
  match S.loop with
  | some L => [.bnot (.br .bltu (.lit (BitVec.ofNat 64 L.N)) L.n)] ++
      (if L.mul = 1 then [] else [.br .beq (.rop .and L.n (.lit (BitVec.ofNat 64 (L.mul - 1)))) (.lit 0)]) ++
      (match S.aout with
       | some A => L.arrs.map fun q => disjT S.w L.n A q.1
       | none => [])
  | none => []

/-- The facts express the integer part: `N` a word, the multiple 1 or a power of two below `2^64`. -/
def intOk (S : ASpec) : Bool :=
  match S.loop with
  | some L => decide (L.N < 2 ^ 64) && decide (S.w * L.N < 2 ^ 64) &&
      (L.mul == 1 || (L.mul == 2 ^ L.mul.log2 && decide (L.mul.log2 < 64)))
  | none => true

/-- The rest of `ASpec.Pre`: the inputs' ranges, the arrays' elements finite and bounded. -/
def ASpec.PreFP (S : ASpec) (s : Arm64.State) : Prop :=
  (RangesOk (NoCompiler.Rel.Gen.entryEnv (M := mach) s) S.dbl S.rng ∧
    ProxOk (NoCompiler.Rel.Gen.entryEnv (M := mach) s) S.dbl S.prox) ∧
    (∀ L, S.loop = some L → ∀ q ∈ L.arrs, ∀ i, i < (L.n.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s)).toNat →
      finAt S.dbl S.w (mach.mem s) (q.1.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s) + BitVec.ofNat 64 (S.w * i)) q.2)

theorem and_low_mod (x : Word) (k : Nat) (hk : k < 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    omega)]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem pre_of_facts {S : ASpec} {s : Arm64.State} (hok : intOk S = true)
    (hf : ∀ f ∈ intFacts S, f.B (NoCompiler.Rel.Gen.entryEnv (M := mach) s) = true) (hp : S.PreFP s) : S.Pre s := by
  have hloop : ∀ L, S.loop = some L → L.Pre S.dbl S.w s ∧
      S.w * (L.n.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s)).toNat < 2 ^ 64 := by
    intro L hL
    have hf0 : ∀ f ∈ [Tm.bnot (.br .bltu (.lit (BitVec.ofNat 64 L.N)) L.n)] ++
        (if L.mul = 1 then [] else [.br .beq (.rop .and L.n (.lit (BitVec.ofNat 64 (L.mul - 1)))) (.lit 0)]),
        f.B (NoCompiler.Rel.Gen.entryEnv (M := mach) s) = true := fun f hm =>
      hf f (by simp only [intFacts, hL]; exact List.mem_append_left _ hm)
    simp only [intOk, hL, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hN, hwN⟩, hm⟩ := hok
    have h1 := hf0 _ (List.mem_append_left _ (List.mem_singleton_self _))
    rw [ule_B] at h1
    have hnN : (L.n.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s)).toNat ≤ L.N := by
      rw [BitVec.le_def] at h1
      have e : (Tm.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s) (Tm.lit (BitVec.ofNat 64 L.N))).toNat = L.N := by
        show (BitVec.ofNat 64 L.N).toNat = L.N
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
      rw [e] at h1; exact h1
    refine ⟨⟨hnN, ?_, fun q hq i hi => hp.2 L hL q hq i hi⟩,
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hnN) hwN⟩
    rcases hm with hm | ⟨hm, hk⟩
    · rw [hm]; exact Nat.mod_one _
    · by_cases h1m : L.mul = 1
      · rw [h1m]; exact Nat.mod_one _
      · have h2 := hf0 (.br .beq (.rop .and L.n (.lit (BitVec.ofNat 64 (L.mul - 1)))) (.lit 0)) (List.mem_append_right _ (by simp [h1m]))
        have h3 : (L.n.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s) &&& BitVec.ofNat 64 (L.mul - 1)) = 0#64 := by
          rw [B_eqLit, beq_iff_eq] at h2; exact h2
        rw [hm] at h3 ⊢
        have := and_low_mod (L.n.W (NoCompiler.Rel.Gen.entryEnv (M := mach) s)) _ hk
        rw [h3] at this; simp at this; omega
  refine ⟨hp.1, fun L hL => (hloop L hL).1, ?_⟩
  intro A L hA hL q hq
  have hd := hf (disjT S.w L.n A q.1) (by
    simp only [intFacts, hL, hA]
    exact List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩))
  exact disjT_sound (hloop L hL).2 hd

/-- What a typed pair needs beyond the approximate check: the signatures entail the certificate's
    entry facts (`sigPreOk2`), the observation covers their outputs (`outsOk`), and the left
    signature entails the trip count's bound and multiple and a map loop's arrays apart from its
    output (`intFacts`). -/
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
