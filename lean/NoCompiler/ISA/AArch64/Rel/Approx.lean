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
Straight-line code, or one reduction loop (`ALoop`: the trip count assumed at most `N`; the
invariant `LInv` bounds the accumulators and their difference by the iterations done); one entry
memory.
-/
namespace NoCompiler.ISA.AArch64.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.FP Arm64
open NoCompiler.ISA.AArch64 (preservedRegs)
open NoCompiler.ISA.AArch64.Rel (mach isa Obs obsOf RelEntry sym_sound)

/-- A reduction loop (one cut, at its head): a counter counting the iterations left down to 0,
    one accumulator per side (the low lane of a vector register, bound at the cut), and arrays
    read one element per iteration. The trip count is bounded by `N` (assumed); the error bound
    grows with it. -/
structure ALoop where
  /-- The bound on the trip count. -/
  N : Nat
  /-- The trip count, over the entry registers. -/
  n : Tm
  /-- Arrays: the base address (over the entry registers), the bound on each of its `n`
      elements, and the left and right pointers into it at the cut (terms over the cut's
      variables and the entry registers). -/
  arrs : List (Tm × Rat × Tm × Tm) := []
  /-- Cut variables: the counter, the left and right accumulators. -/
  c : Nat
  a : Nat
  b : Nat
  /-- Per iteration: the growth of each accumulator's magnitude and of their difference. -/
  m : Rat
  d : Rat

/-- What is approximate, and how much. -/
structure ASpec where
  dbl : Bool
  /-- Inputs: a term over the entry state (`var r`: register `r`, `var (vS j 0)`: the low lane
      of vector register `j`, loads from `mvar 0`) and a bound on its magnitude. -/
  rng : List (Tm × Rat)
  /-- Addresses of the outputs, over the entry registers. -/
  outs : List Tm
  eps : Rat
  loop : Option ALoop := none

/-- An output's width in bytes. -/
def ASpec.w (S : ASpec) : Nat := if S.dbl then 8 else 4

/-- A finite float of magnitude at most `X` at address `x`. -/
def finAt (dbl : Bool) (w : Nat) (M : Mem) (x : Word) (X : Rat) : Prop :=
  ∃ v, valW dbl (BitVec.ofNat 64 (readLE M x w)) = some v ∧ v.abs ≤ X

/-- A loop's precondition: the trip count at most `N`, each array's elements finite and bounded. -/
def ALoop.Pre (L : ALoop) (dbl : Bool) (w : Nat) (s : Arm64.State) : Prop :=
  (L.n.W (entryEnv (M := mach) s)).toNat ≤ L.N ∧
    ∀ q ∈ L.arrs, ∀ i, i < (L.n.W (entryEnv (M := mach) s)).toNat →
      finAt dbl w (mach.mem s) (q.1.W (entryEnv (M := mach) s) + BitVec.ofNat 64 (w * i)) q.2.1

/-- The input precondition, on the entry state. -/
def ASpec.Pre (S : ASpec) (s : Arm64.State) : Prop :=
  RangesOk (entryEnv (M := mach) s) S.dbl S.rng ∧ ∀ L, S.loop = some L → L.Pre S.dbl S.w s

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

/-! ## Loops -/

/-- A condition the path proves. -/
def proves (dec : Path → Tm → Option Bool) (P : Path) (f : Tm) : Bool :=
  dec P (norm (simpP dec P f)) == some true

theorem proves_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {f : Tm}
    {ρ : Env} (h : proves dec P f = true) (hP : P.Holds ρ) : f.B ρ = true := by
  have := hdec ρ P _ true (by simpa [proves] using h) hP
  rw [norm_B, Tm.B, simpP_eval hdec hP, ← Tm.B] at this
  exact this

/-- The element a pointer variable points at, in the cut's memory. -/
def ldAt (S : ASpec) (C : Cut) (p : Tm) : Tm := nf (.ld (ldOfWidth S.w) (.mvar C.mem) p)

/-- The leaves of a segment from the loop's cut, with their bounds: the accumulators (at most
    `N · m`), the current elements. -/
def loopRng (S : ASpec) (L : ALoop) (C : Cut) : List (Tm × Rat) :=
  (.var L.a, (L.N : Rat) * L.m) :: (.var L.b, (L.N : Rat) * L.m) ::
    L.arrs.flatMap fun q => [(ldAt S C q.2.2.1, q.2.1), (ldAt S C q.2.2.2, q.2.1)]

/-- The counter is not 0 (an iteration is left). -/
def ALoop.live (L : ALoop) : Tm := .br .bne (.var L.c) (.lit 0)

/-- The loop's first arrival at its cut: the counter is the trip count, the pointers the arrays'
    bases, the memory the entry's, both accumulators `+0`. -/
def initOk (dec : Path → Tm → Option Bool) (L : ALoop) (θ μ : Nat → Option Tm) (base : Tm)
    (P : Path) : Bool :=
  match θ L.c, θ L.a, θ L.b with
  | some tc, some ta, some tb =>
    eqUnder dec 4 P tc L.n && base == .mvar 0 && ta == .lit 0 && tb == .lit 0 &&
      L.arrs.all fun q =>
        eqUnder dec 4 P (substUsing θ μ q.2.2.1) q.1 && eqUnder dec 4 P (substUsing θ μ q.2.2.2) q.1
  | _, _, _ => false

/-- One iteration from the cut back to it: the counter down by one (from a nonzero value), the
    pointers up by one element, the memory unchanged, each accumulator moved by at most `m`
    and their difference by at most `d` (`grow_sound`, `pair_sound`). -/
def stepOk (dec : Path → Tm → Option Bool) (S : ASpec) (L : ALoop) (C : Cut)
    (θ μ : Nat → Option Tm) (base : Tm) (P : Path) : Bool :=
  let R := loopRng S L C
  match θ L.c, θ L.a, θ L.b with
  | some tc, some ta, some tb =>
    proves dec P L.live && eqUnder dec 4 P (.rop .add tc (.lit 1)) (.var L.c) &&
      base == .mvar C.mem &&
      (L.arrs.all fun q =>
        eqUnder dec 4 P (substUsing θ μ q.2.2.1) (.rop .add q.2.2.1 (.lit (BitVec.ofNat 64 S.w))) &&
          eqUnder dec 4 P (substUsing θ μ q.2.2.2) (.rop .add q.2.2.2 (.lit (BitVec.ofNat 64 S.w)))) &&
      match restOf S.dbl (.var L.a) ta, restOf S.dbl (.var L.b) tb, infer R S.dbl ta,
          infer R S.dbl tb with
      | some rA, some rB, some iA, some iB =>
        rA.isPerm rB &&
          match polyB R rA, polyB R rB with
          | some xA, some xB =>
            decide (xA + iA.2 ≤ L.m) && decide (xB + iB.2 ≤ L.m) && decide (iA.2 + iB.2 ≤ L.d)
          | _, _ => false
      | _, _, _, _ => false
  | _, _, _ => false

/-- The approximate cut check. -/
def approxCut (dec : Path → Tm → Option Bool) (S : ASpec) (C : Cut) (cr : List (Nat × Tm))
    (σL σR : Side) (P : Path) : Bool :=
  match S.loop with
  | some L =>
    initOk dec L (pin C cr σL σR) (C.memories σL σR) (C.base σL σR) P ||
      stepOk dec S L C (pin C cr σL σR) (C.memories σL σR) (C.base σL σR) P
  | none => false

/-- An output after the loop: the accumulators' difference (at most `N · d`) and the two
    inferred errors within `ε`. -/
def pairOut (dec : Path → Tm → Option Bool) (S : ASpec) (L : ALoop) (C : Cut) (P : Path)
    (tL tR : Tm) : Bool :=
  let R := loopRng S L C
  proves dec P L.live &&
    match restOf S.dbl (.var L.a) tL, restOf S.dbl (.var L.b) tR, infer R S.dbl tL,
        infer R S.dbl tR with
    | some rL, some rR, some iL, some iR =>
      rL.isPerm rR && decide ((L.N : Rat) * L.d + (iL.2 + iR.2) ≤ S.eps)
    | _, _, _, _ => false

/-- An output: within `ε` from the inputs' ranges, or after the loop. -/
def outOk (dec : Path → Tm → Option Bool) (X : Cert) (S : ASpec) (P : Path) (tL tR : Tm) : Bool :=
  approxOk S.rng S.dbl S.eps tL tR ||
    match S.loop, X.cuts with
    | some L, [C] => pairOut dec S L C P tL tR
    | _, _ => false

/-- The approximate return check. -/
def approxFinal (dec : Path → Tm → Option Bool) (X : Cert) (S : ASpec) : SegmentChecks where
  cut := approxCut dec S
  final := fun L R P =>
    isa.cutOk L R &&
      ((X.outs ++ preservedRegs).all (fun r => eqUnder dec 4 P (get L r) (get R r)) &&
        (memEqX (eqUnder dec 4 P) X.zone S L.mem R.mem &&
          S.outs.all fun A => outOk dec X S P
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

/-- What the loop's invariant needs of its cut: the loop's variables below 64 (so they are 0 at
    the entry, where the invariant holds with no iteration counted), one memory other than the
    entry's, replaced at each arrival, and no other inputs. -/
def loopStatic (S : ASpec) (L : ALoop) (C : Cut) : Bool :=
  C.wf && C.mem != 0 && C.memRight.isNone && !C.keepMemL && S.rng.isEmpty &&
    [L.c, L.a, L.b].all (fun v => decide (32 ≤ v ∧ v < 64)) && decide (0 ≤ L.m) &&
    decide (0 ≤ L.d) && regOnly L.n && L.arrs.all (fun q => regOnly q.1) &&
    L.arrs.all (fun q => noHv q.2.2.1 && noHv q.2.2.2)

/-- Straight-line code (no cuts), or one reduction loop (`ALoop`). -/
def cutsOk (X : Cert) (S : ASpec) : Bool :=
  match S.loop, X.cuts with
  | none, [] => true
  | some L, [C] => loopStatic S L C
  | _, _ => false

/-- The checker: straight-line segments or one reduction loop, one entry memory, outputs over
    the entry registers. -/
def checkWithA (dec : Path → Tm → Option Bool) (cL : Code) (DL : Dom) (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (X : Cert) (S : ASpec) : Bool :=
  cutsOk X S && X.entryMemR == 0 && S.outs.all regOnly &&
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

/-! ### The loop's invariant -/

/-- At the loop's cut, with `c` iterations left (`k = N - c` counted): each accumulator finite
    with magnitude at most `k · m`, their difference at most `k · d`; the `c` elements left of
    each array finite and bounded. -/
def LInv (S : ASpec) (L : ALoop) (C : Cut) (env : Env) : Prop :=
  (env.w L.c).toNat ≤ L.N ∧
    (∃ A B, valW S.dbl (env.w L.a) = some A ∧ valW S.dbl (env.w L.b) = some B ∧
      A.abs ≤ ((L.N - (env.w L.c).toNat : Nat) : Rat) * L.m ∧
      B.abs ≤ ((L.N - (env.w L.c).toNat : Nat) : Rat) * L.m ∧
      (A - B).abs ≤ ((L.N - (env.w L.c).toNat : Nat) : Rat) * L.d) ∧
    ∀ q ∈ L.arrs, ∀ i, i < (env.w L.c).toNat →
      finAt S.dbl S.w (env.m C.mem) (q.2.2.1.W env + BitVec.ofNat 64 (S.w * i)) q.2.1 ∧
      finAt S.dbl S.w (env.m C.mem) (q.2.2.2.W env + BitVec.ofNat 64 (S.w * i)) q.2.1

/-- What the proof keeps about each segment's valuation. -/
def AInv (X : Cert) (S : ASpec) (s : Arm64.State) (env : Env) : Prop :=
  env.u = fpU ∧ RangesOk env S.dbl S.normed.rng ∧ (∀ i, i < 32 → env.w i = mach.reg s i) ∧
    env.m 0 = mach.mem s ∧ ∀ L C, S.loop = some L → X.cuts = [C] → LInv S L C env

theorem valW_zero (dbl : Bool) : valW dbl 0 = some 0 := by cases dbl <;> rfl

theorem nat_sub_le_rat (N c : Nat) {m : Rat} (hm : 0 ≤ m) : ((N - c : Nat) : Rat) * m ≤ (N : Rat) * m :=
  mul_le_mul_r (by exact_mod_cast Nat.sub_le N c) hm

theorem nat_mul_nonneg (k : Nat) {m : Rat} (hm : 0 ≤ m) : 0 ≤ (k : Rat) * m :=
  Rat.mul_nonneg (by exact_mod_cast Nat.zero_le k) hm

theorem loopStatic_parts {S : ASpec} {L : ALoop} {C : Cut} (h : loopStatic S L C = true) :
    C.wf = true ∧ C.mem ≠ 0 ∧ C.memRight = none ∧ C.keepMemL = false ∧ S.rng = [] ∧
      (32 ≤ L.c ∧ L.c < 64) ∧ (32 ≤ L.a ∧ L.a < 64) ∧ (32 ≤ L.b ∧ L.b < 64) ∧ 0 ≤ L.m ∧
      0 ≤ L.d ∧ regOnly L.n = true ∧ (∀ q ∈ L.arrs, regOnly q.1 = true) ∧
      ∀ q ∈ L.arrs, noHv q.2.2.1 = true ∧ noHv q.2.2.2 = true := by
  simp only [loopStatic, Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true', List.isEmpty_iff, List.all_cons, List.all_nil, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hm⟩, hr⟩, hk⟩, hrng⟩, ⟨hc, ha, hb, -⟩⟩, hm0⟩, hd0⟩, hn⟩, harr⟩, hnh⟩ := h
  exact ⟨hwf, hm, hr, hk, hrng, hc, ha, hb, hm0, hd0, hn, harr, hnh⟩

theorem LInv_entry {S : ASpec} {L : ALoop} {C : Cut} (h : loopStatic S L C = true) (s : Arm64.State) :
    LInv S L C (entryEnv (M := mach) s) := by
  obtain ⟨-, -, -, -, -, hc, ha, hb, hm, hd, -⟩ := loopStatic_parts h
  have z : ∀ v, 32 ≤ v ∧ v < 64 → (entryEnv (M := mach) s).w v = 0 := fun v hv => by
    simp [entryEnv, Gen.regN, show ¬ v < 32 by omega, show ¬ 64 ≤ v by omega]
  refine ⟨by rw [z _ hc]; simp, ⟨0, 0, by rw [z _ ha]; exact valW_zero _, by rw [z _ hb]; exact valW_zero _,
    ?_, ?_, ?_⟩, fun q _ i hi => by rw [z _ hc] at hi; simp at hi⟩
  · exact Rat.le_trans (by decide) (nat_mul_nonneg _ hm)
  · exact Rat.le_trans (by decide) (nat_mul_nonneg _ hm)
  · exact Rat.le_trans (show ((0:Rat) - 0).abs ≤ 0 by rw [Rat.sub_self]; decide) (nat_mul_nonneg _ hd)

/-- The invariant does not read the start registers (`hv`). -/
theorem LInv_h {S : ASpec} {L : ALoop} {C : Cut} {ρ : Env} (h' : Bool → Nat → Word)
    (hn : ∀ q ∈ L.arrs, noHv q.2.2.1 = true ∧ noHv q.2.2.2 = true) (hI : LInv S L C ρ) :
    LInv S L C { ρ with h := h' } := by
  obtain ⟨h1, h2, h3⟩ := hI
  refine ⟨h1, h2, fun q hq i hi => ?_⟩
  have e1 : q.2.2.1.W { ρ with h := h' } = q.2.2.1.W ρ := by
    unfold Tm.W; rw [noHv_eval _ _ (hn q hq).1]
  have e2 : q.2.2.2.W { ρ with h := h' } = q.2.2.2.W ρ := by
    unfold Tm.W; rw [noHv_eval _ _ (hn q hq).2]
  rw [e1, e2]; exact h3 q hq i hi

theorem ldAt_W (ρ : Env) (S : ASpec) (C : Cut) (p : Tm) :
    (ldAt S C p).W ρ = BitVec.ofNat 64 (readLE (ρ.m C.mem) (p.W ρ) S.w) :=
  ld_out_W ρ S (.mvar C.mem) p

theorem leafV_of {ρ : Env} {dbl : Bool} {v : Nat} {A : Rat} (h : valW dbl (ρ.w v) = some A) :
    leafV ρ dbl (.var v) = A := by
  show (valW dbl (ρ.w v)).getD 0 = A
  rw [h]; rfl

/-- The leaves' ranges hold at the cut while an iteration is left. -/
theorem loopRng_ok {S : ASpec} {L : ALoop} {C : Cut} {ρ : Env} (hI : LInv S L C ρ) (hm : 0 ≤ L.m)
    (hc : ρ.w L.c ≠ 0) : RangesOk ρ S.dbl (loopRng S L C) := by
  obtain ⟨-, ⟨A, B, hA, hB, hA', hB', -⟩, harr⟩ := hI
  have hc0 : 0 < (ρ.w L.c).toNat := by
    have : (ρ.w L.c).toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by simpa using h0))
    omega
  intro p hp
  simp only [loopRng, List.mem_cons, List.mem_flatMap, List.mem_singleton, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl | ⟨q, hq, rfl | rfl⟩
  · exact ⟨A, hA, Rat.le_trans hA' (nat_sub_le_rat _ _ hm)⟩
  · exact ⟨B, hB, Rat.le_trans hB' (nat_sub_le_rat _ _ hm)⟩
  · obtain ⟨v, hv, hb⟩ := (harr q hq 0 hc0).1
    refine ⟨v, ?_, hb⟩
    show valW S.dbl ((ldAt S C q.2.2.1).W ρ) = some v
    rw [ldAt_W]; simpa using hv
  · obtain ⟨v, hv, hb⟩ := (harr q hq 0 hc0).2
    refine ⟨v, ?_, hb⟩
    show valW S.dbl ((ldAt S C q.2.2.2).W ρ) = some v
    rw [ldAt_W]; simpa using hv

theorem live_ne {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {L : ALoop}
    {ρ : Env} (h : proves dec P L.live = true) (hP : P.Holds ρ) : ρ.w L.c ≠ 0 := by
  have := proves_sound hdec h hP
  simpa [ALoop.live, Tm.B, Tm.eval, evalBr] using this

theorem memories_mem {C : Cut} {σL σR : Side} (hr : C.memRight = none) (hk : C.keepMemL = false) :
    C.memories σL σR C.mem = some (C.base σL σR) := by
  simp [Cut.memories, hr, hk]

theorem memories_zero {C : Cut} {σL σR : Side} (hr : C.memRight = none) (hm : C.mem ≠ 0) :
    C.memories σL σR 0 = none := by
  simp [Cut.memories, hr, Ne.symm hm]

theorem cutUsing_w_some {ρ : Env} {θ μ : Nat → Option Tm} {v : Nat} {t : Tm} (h : θ v = some t) :
    (ρ.cutUsing θ μ).w v = t.W ρ := by
  simp [Env.cutUsing, h]

theorem cutUsing_m_some {ρ : Env} {θ μ : Nat → Option Tm} {j : Nat} {t : Tm} (h : μ j = some t) :
    (ρ.cutUsing θ μ).m j = t.M ρ := by
  simp [Env.cutUsing, h]

theorem subst_W {ρ : Env} {θ μ : Nat → Option Tm} (hθ : ∀ i t, θ i = some t → isWT t = true)
    (hμ : ∀ j t, μ j = some t → t.isM = true) (e : Tm) :
    (substUsing θ μ e).W ρ = e.W (ρ.cutUsing θ μ) := by
  unfold Tm.W; rw [substUsing_eval' ρ hθ hμ]

theorem addr_succ (p : Word) (w i : Nat) :
    p + BitVec.ofNat 64 w + BitVec.ofNat 64 (w * i) = p + BitVec.ofNat 64 (w * (i + 1)) := by
  rw [Nat.mul_succ, Nat.add_comm (w * i) w, BitVec.ofNat_add, BitVec.add_assoc]

/-- The invariant at an arrival at the loop's cut. -/
theorem loop_preserve {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : ASpec}
    {L : ALoop} {C : Cut} {cr : List (Nat × Tm)} {σL σR : Side} {P : Path} {ρ : Env}
    {s : Arm64.State} (hs : loopStatic S L C = true) (hI : LInv S L C ρ) (hu : ρ.u = fpU)
    (hw : ∀ i, i < 32 → ρ.w i = mach.reg s i) (hm0 : ρ.m 0 = mach.mem s)
    (hpre : L.Pre S.dbl S.w s) (hP : P.Holds ρ)
    (hθ : ∀ i t, pin C cr σL σR i = some t → isWT t = true)
    (hμ : ∀ j t, C.memories σL σR j = some t → t.isM = true)
    (h : (initOk dec L (pin C cr σL σR) (C.memories σL σR) (C.base σL σR) P ||
      stepOk dec S L C (pin C cr σL σR) (C.memories σL σR) (C.base σL σR) P) = true) :
    LInv S L C (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)) := by
  obtain ⟨-, hmem, hmr, hk, -, -, -, -, hm, hd, hn, harr, -⟩ := loopStatic_parts hs
  have hE : ∀ t, regOnly t = true → t.W ρ = t.W (entryEnv (M := mach) s) := fun t ht =>
    regOnly_W (fun i hi => by rw [hw i hi]; simp [entryEnv, Gen.regN, hi]) t ht
  have hM : (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)).m C.mem = (C.base σL σR).M ρ :=
    cutUsing_m_some (memories_mem hmr hk)
  have eqs (x y : Tm) (h : eqUnder dec 4 P x y = true) := eqUnder_sound hdec 4 P x y h hP
  rcases Bool.or_eq_true _ _ ▸ h with hi | hst
  · -- the first arrival
    unfold initOk at hi
    split at hi
    · rename_i tc ta tb htc hta htb
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hi
      obtain ⟨⟨⟨⟨hcn, hb0⟩, ha0⟩, hb0'⟩, hptr⟩ := hi
      have wc : (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)).w L.c =
          L.n.W (entryEnv (M := mach) s) := by
        rw [cutUsing_w_some htc, eqs _ _ hcn, hE _ hn]
      have m0 : (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)).m C.mem = mach.mem s := by
        rw [hM, hb0]; exact hm0
      refine ⟨by rw [wc]; exact hpre.1, ⟨0, 0, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [cutUsing_w_some hta, ha0]; exact valW_zero _
      · rw [cutUsing_w_some htb, hb0']; exact valW_zero _
      · exact Rat.le_trans (by decide) (nat_mul_nonneg _ hm)
      · exact Rat.le_trans (by decide) (nat_mul_nonneg _ hm)
      · exact Rat.le_trans (show ((0:Rat) - 0).abs ≤ 0 by rw [Rat.sub_self]; decide) (nat_mul_nonneg _ hd)
      · intro q hq i hi'
        rw [wc] at hi'
        have hq' := hptr q hq
        rw [m0, ← subst_W hθ hμ, ← subst_W hθ hμ, eqs _ _ hq'.1, eqs _ _ hq'.2, hE _ (harr q hq)]
        exact ⟨hpre.2 q hq i hi', hpre.2 q hq i hi'⟩
    · cases hi
  · -- one more iteration
    unfold stepOk at hst
    split at hst
    · rename_i tc ta tb htc hta htb
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hst
      obtain ⟨⟨⟨⟨hlive, hcdec⟩, hbase⟩, hptr⟩, hacc⟩ := hst
      have hc := live_ne hdec hlive hP
      have hdec1 := eqs _ _ hcdec
      have hcW : (tc.W ρ).toNat + 1 = (ρ.w L.c).toNat := by
        have e : tc.W ρ + 1#64 = ρ.w L.c := hdec1
        bv_omega
      obtain ⟨hcN, ⟨A, B, hA, hB, hA', hB', hAB⟩, harrI⟩ := hI
      have wc : (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)).w L.c = tc.W ρ := cutUsing_w_some htc
      have hk1 : L.N - (tc.W ρ).toNat = (L.N - (ρ.w L.c).toNat) + 1 := by omega
      have hcast : ((L.N - (tc.W ρ).toNat : Nat) : Rat) = ((L.N - (ρ.w L.c).toNat : Nat) : Rat) + 1 := by
        rw [hk1]; push_cast; rfl
      have mm : (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)).m C.mem = ρ.m C.mem := by
        rw [hM, hbase]; rfl
      refine ⟨by rw [wc]; omega, ?_, ?_⟩
      · split at hacc
        · rename_i rA rB iA iB hrA hrB hiA hiB
          simp only [Bool.and_eq_true] at hacc
          obtain ⟨hperm, hb⟩ := hacc
          split at hb
          · rename_i xA xB hxA hxB
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
            obtain ⟨⟨h1, h2⟩, h3⟩ := hb
            have hr := loopRng_ok ⟨hcN, ⟨A, B, hA, hB, hA', hB', hAB⟩, harrI⟩ hm hc
            obtain ⟨vA, hvA, gA⟩ := grow_sound hr hu hrA hiA hxA
            obtain ⟨vB, hvB, gB⟩ := grow_sound hr hu hrB hiB hxB
            obtain ⟨vA', vB', hvA', hvB', gAB⟩ := pair_sound hr hu hrA hrB hperm hiA hiB
            rw [hvA] at hvA'; cases hvA'
            rw [hvB] at hvB'; cases hvB'
            rw [leafV_of hA] at gA gAB
            rw [leafV_of hB] at gB gAB
            refine ⟨vA, vB, by rw [cutUsing_w_some hta]; exact hvA, by rw [cutUsing_w_some htb]; exact hvB,
              ?_, ?_, ?_⟩
            · rw [wc, hcast]
              have t := abs_sub_tri vA A 0
              rw [show vA - 0 = vA by grind, show A - 0 = A by grind] at t
              grind
            · rw [wc, hcast]
              have t := abs_sub_tri vB B 0
              rw [show vB - 0 = vB by grind, show B - 0 = B by grind] at t
              grind
            · rw [wc, hcast]
              grind
          · cases hb
        · cases hacc
      · intro q hq i hi'
        rw [wc] at hi'
        have hq' := hptr q hq
        rw [mm, ← subst_W hθ hμ, ← subst_W hθ hμ, eqs _ _ hq'.1, eqs _ _ hq'.2]
        have := harrI q hq (i + 1) (by omega)
        exact ⟨by rw [show (Tm.rop .add q.2.2.1 (.lit (BitVec.ofNat 64 S.w))).W ρ =
            q.2.2.1.W ρ + BitVec.ofNat 64 S.w from rfl, addr_succ]; exact this.1,
          by rw [show (Tm.rop .add q.2.2.2 (.lit (BitVec.ofNat 64 S.w))).W ρ =
            q.2.2.2.W ρ + BitVec.ofNat 64 S.w from rfl, addr_succ]; exact this.2⟩
    · cases hst

/-- An output after the loop is within `ε`. -/
theorem pairOut_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : ASpec}
    {L : ALoop} {C : Cut} {P : Path} {ρ : Env} {tL tR : Tm} (hs : loopStatic S L C = true)
    (hI : LInv S L C ρ) (hu : ρ.u = fpU) (hP : P.Holds ρ) (h : pairOut dec S L C P tL tR = true) :
    ∃ vL vR, valW S.dbl (tL.W ρ) = some vL ∧ valW S.dbl (tR.W ρ) = some vR ∧
      (vL - vR).abs ≤ S.eps := by
  obtain ⟨-, -, -, -, -, -, -, -, hm, hd, -⟩ := loopStatic_parts hs
  unfold pairOut at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hlive, h⟩ := h
  have hc := live_ne hdec hlive hP
  have hr := loopRng_ok hI hm hc
  obtain ⟨-, ⟨A, B, hA, hB, -, -, hAB⟩, -⟩ := hI
  split at h
  · rename_i rL rR iL iR hrL hrR hiL hiR
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hperm, hle⟩ := h
    obtain ⟨vL, vR, hvL, hvR, g⟩ := pair_sound hr hu hrL hrR hperm hiL hiR
    rw [leafV_of hA, leafV_of hB] at g
    have := nat_sub_le_rat L.N (ρ.w L.c).toNat hd
    exact ⟨vL, vR, hvL, hvR, by grind⟩
  · cases h

theorem checkWithA_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert} {S : ASpec}
    (h : checkWithA dec cL DL eL cR DR eR X S = true) :
    ApproxEquiv cL DL eL cR DR eR (Rel.Pre X) (obsOf X) S := by
  intro s sL sR ⟨hpc, hent, hpre, hrng⟩ hrL hrR
  unfold checkWithA at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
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
  have hck0 := hck
  simp only [checkWithChecks, Bool.and_eq_true, List.all_eq_true] at hck0
  have hwfAll := hck0.1.1.1
  -- the static loop conditions, for the one cut
  have hloop : ∀ C, C ∈ X.cuts → ∃ L, S.loop = some L ∧ X.cuts = [C] ∧ loopStatic S L C = true := by
    intro C hC
    unfold cutsOk at hcuts
    split at hcuts
    · rename_i hx; rw [hx] at hC; cases hC
    · rename_i L C0 hl hx
      rw [hx] at hC; simp at hC; subst hC
      exact ⟨L, hl, hx, hcuts⟩
    · cases hcuts
  have hentry : AInv X S s (entryEnv (M := mach) s) := by
    refine ⟨rfl, ASpec.normed_ok hrng.1, fun i hi => by simp [entryEnv, Gen.regN, hi], rfl, ?_⟩
    intro L C hl hx
    obtain ⟨L', hl', hx', hs⟩ := hloop C (by rw [hx]; simp)
    rw [hl] at hl'; cases hl'
    exact LInv_entry hs s
  exact checkWith_sound_with (M := mach) (Inv := AInv X S s)
    (Observation := ObsEq (obsOf X) S s) sym_sound hdec' hck
    (fun _ _ _ _ _ h => h)
    (fun C cr a b path ρ uL uR hC inv hpath hcheck hcut => by
      obtain ⟨L, hl, hx, hs⟩ := hloop C hC
      obtain ⟨hu, -, hw, hm0, hI⟩ := inv
      have hcc := hcheck
      unfold checkCut at hcc
      simp only [Bool.and_eq_true] at hcc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hvarsC⟩, hMb⟩, hMR⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hcc
      obtain ⟨hwf, hmem, hmr, -, hrng0, -⟩ := loopStatic_parts hs
      have hn32 : ∀ i, i < 32 → i ∉ C.vars := fun i hi hm => by
        simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
        have := hwf.1.1.1.1.1.1.1 i hm; omega
      refine ⟨hu, by simp [ASpec.normed, hrng0, RangesOk], fun i hi => ?_, ?_, ?_⟩
      · show (ρ.cutUsing (pin C cr a b) (C.memories a b)).w i = _
        simp only [Env.cutUsing, pin_none (hn32 i hi)]; exact hw i hi
      · show (ρ.cutUsing (pin C cr a b) (C.memories a b)).m 0 = _
        simp only [Env.cutUsing, memories_zero hmr hmem]; exact hm0
      · intro L' C' hl' hx'
        rw [hl] at hl'; cases hl'
        rw [hx] at hx'; cases hx'
        have hcut' : (initOk (decLem X.lemmas dec) L (pin C cr a b) (C.memories a b) (C.base a b) path ||
            stepOk (decLem X.lemmas dec) S.normed L C (pin C cr a b) (C.memories a b) (C.base a b)
              path) = true := by
          simpa [approxFinal, approxCut, ASpec.normed, hl] using hcut
        exact LInv_h _ (loopStatic_parts hs).2.2.2.2.2.2.2.2.2.2.2.2
          (loop_preserve hdec' hs (hI L C hl hx) hu hw hm0 (hrng.2 L hl) hpath (pin_isW hvarsC)
            (cutMemories_isM hMb hMR) hcut'))
    hctx hL hR rfl rfl (factsPath_holds hpre) hentry
    (fun env a b path u v inv hpath checked ctx left right hpcab _ => by
      obtain ⟨hu, hr, -, -, hI⟩ := inv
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
        have hO : ∃ vL vR, valW S.dbl ((low32 S.dbl (nf (.ld (ldOfWidth S.w) a.mem A))).W env) = some vL ∧
            valW S.dbl ((low32 S.dbl (nf (.ld (ldOfWidth S.w) b.mem A))).W env) = some vR ∧
            (vL - vR).abs ≤ S.eps := by
          have ho := hout A hA'
          simp only [outOk, Bool.or_eq_true] at ho
          rcases ho with ho | ho
          · exact approxOk_sound hr hu ho
          · split at ho
            · rename_i L C hl hx
              have hl' : S.loop = some L := by simpa [ASpec.normed] using hl
              obtain ⟨L', hl2, -, hs⟩ := hloop C (by rw [hx]; simp)
              rw [hl'] at hl2; cases hl2
              exact pairOut_sound hdec' (S := S.normed) (by simpa [loopStatic, ASpec.normed] using hs)
                (hI L C hl' hx) hu hpath ho
            · cases ho
        obtain ⟨vL, vR, h1, h2, h3⟩ := hO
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
