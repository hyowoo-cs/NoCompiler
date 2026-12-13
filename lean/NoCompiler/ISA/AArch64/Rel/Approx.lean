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
inside an output differ). `checkA_sound`: an accepted certificate proves `ApproxEquiv`. The
specification (`ASpec`: outputs, `eps`, input ranges, the loop's trip bound and arrays) is apart
from the proof's hints (`AHint`: the loop's cut variables and growths), which `combine` fills in
for the checker (`AFull`); `ASpec.Pre` reads only the specification.
Straight-line code, or one reduction loop (`ALoop`: the trip count assumed at most `N`; the
invariant `LInv` bounds the accumulators and their difference by the iterations done); one entry
memory.
-/
namespace NoCompiler.ISA.AArch64.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.FP Arm64
open NoCompiler.ISA.AArch64 (preservedRegs)
open NoCompiler.ISA.AArch64.Rel (mach isa Obs obsOf RelEntry sym_sound)

/-- A reduction loop as the checker sees it (one cut, at its head; `combine`): the specified trip
    count and arrays (`ALoopSpec`) with the hints (`AHint`): a counter of the elements left,
    counting down to 0, accumulators on each side (vector register lanes, bound at the cut: one,
    or a lane per element of an iteration), arrays read `u` elements per iteration. -/
structure ALoop where
  /-- The bound on the trip count. -/
  N : Nat
  /-- The trip count, over the entry registers. -/
  n : Tm
  /-- Arrays: the base address (over the entry registers), the bound on each of its `n`
      elements, and the left and right pointers into it at the cut (terms over the cut's
      variables and the entry registers). -/
  arrs : List (Tm × Rat × Tm × Tm) := []
  /-- Cut variables: the counter, the left and right accumulators (their sums compared). -/
  c : Nat
  /-- An accumulator `(v, k)`: the word of variable `v` (`k = 0`), or its low / high 32-bit
      lane (`k = 1, 2`: binary32 lanes of a vector register's half, `accT`). -/
  as : List (Nat × Nat)
  bs : List (Nat × Nat)
  /-- Elements per iteration. -/
  u : Nat := 1
  /-- Per element: the growth of each accumulator's magnitude and of the sums' difference. -/
  m : Rat
  d : Rat

/-- The checker's form: the specification (`ASpec`) with the loop's hints (`AHint`) filled in
    (`combine`). -/
structure AFull where
  dbl : Bool
  /-- Inputs: a term over the entry state (`var r`: register `r`, `var (vS j 0)`: the low lane
      of vector register `j`, loads from `mvar 0`) and a bound on its magnitude. -/
  rng : List (Tm × Rat)
  /-- Addresses of the outputs, over the entry registers. -/
  outs : List Tm
  eps : Rat
  loop : Option ALoop := none
  /-- Vector register lanes that are outputs: `(j, i)`, lane `i` of `vj` at the precision's
      size (64 or 32 bits); `(0, 0)` is `d0` (`s0`), a C function's `double` (`float`) result,
      `(0, 1)` the second lane of a returned `float64x2_t`. -/
  vouts : List (Nat × Nat) := []

/-- An output's width in bytes. -/
def AFull.w (S : AFull) : Nat := if S.dbl then 8 else 4

/-- An output lane's size in bits. -/
def AFull.e (S : AFull) : Nat := if S.dbl then 64 else 32

/-- A finite float of magnitude at most `X` at address `x`. -/
def finAt (dbl : Bool) (w : Nat) (M : Mem) (x : Word) (X : Rat) : Prop :=
  ∃ v, valW dbl (BitVec.ofNat 64 (readLE M x w)) = some v ∧ v.abs ≤ X

/-- A loop's precondition: the trip count at most `N` and a multiple of `u`, each array's
    elements finite and bounded. -/
def ALoop.Pre (L : ALoop) (dbl : Bool) (w : Nat) (s : Arm64.State) : Prop :=
  (L.n.W (entryEnv (M := mach) s)).toNat ≤ L.N ∧ (L.n.W (entryEnv (M := mach) s)).toNat % L.u = 0 ∧
    ∀ q ∈ L.arrs, ∀ i, i < (L.n.W (entryEnv (M := mach) s)).toNat →
      finAt dbl w (mach.mem s) (q.1.W (entryEnv (M := mach) s) + BitVec.ofNat 64 (w * i)) q.2.1

/-- The input precondition, on the entry state. -/
def AFull.Pre (S : AFull) (s : Arm64.State) : Prop :=
  RangesOk (entryEnv (M := mach) s) S.dbl S.rng ∧ ∀ L, S.loop = some L → L.Pre S.dbl S.w s

/-- The value an output holds in a final state. -/
def outVal (S : AFull) (s0 s : Arm64.State) (A : Tm) : Option Rat :=
  valW S.dbl (BitVec.ofNat 64 (readLE (NoCompiler.ISA.AArch64.mem s) (A.W (entryEnv (M := mach) s0)) S.w))

/-- The observation: `Obs.Eq` with the memory comparison exempting the outputs, and the outputs
    finite and within `eps`. -/
def ObsEq (o : Obs) (S : AFull) (s0 sL sR : Arm64.State) : Prop :=
  sL.pc = sR.pc ∧ sL.status = sR.status ∧
    (∀ r ∈ o.outs ++ preservedRegs, NoCompiler.ISA.AArch64.reg sL r = NoCompiler.ISA.AArch64.reg sR r) ∧
    (∀ x, ¬ (Spec.stackRegion s0 o.zone).mem x →
      (∀ A ∈ S.outs, S.w ≤ (x - A.W (entryEnv (M := mach) s0)).toNat) →
      NoCompiler.ISA.AArch64.mem sL x = NoCompiler.ISA.AArch64.mem sR x) ∧
    (∀ A ∈ S.outs, ∃ vL vR, outVal S s0 sL A = some vL ∧ outVal S s0 sR A = some vR ∧
      (vL - vR).abs ≤ S.eps) ∧
    (∀ q ∈ S.vouts, ∃ vL vR, valW S.dbl (laneN (vreg sL q.1) S.e q.2) = some vL ∧
      valW S.dbl (laneN (vreg sR q.1) S.e q.2) = some vR ∧ (vL - vR).abs ≤ S.eps)

def ApproxEquivF (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (pre : Arm64.State → Prop) (o : Obs) (S : AFull) : Prop :=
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
def memEqX (eq : Tm → Tm → Bool) (z : Nat) (S : AFull) (ML MR : Tm) : Bool :=
  ML == MR ||
    (Rel.base ML == Rel.base MR &&
      (stores ML ++ stores MR).all fun p =>
        inZone isa z p.1 p.2 || S.outs.any (fun A => inside A S.w p.1 p.2) ||
          wordEq eq ML MR p.1 p.2 ||
          (List.range p.2).all fun i => eq (byteAt ML p.1 i) (byteAt MR p.1 i))

theorem memEqX_sound (ρ : Env) {eq : Tm → Tm → Bool} (heq : ∀ a b, eq a b = true → a.W ρ = b.W ρ)
    {z : Nat} {S : AFull} {ML MR : Tm} (h : memEqX eq z S ML MR = true) (x : Word)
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
      · have hw8 : S.w ≤ 8 := by unfold AFull.w; split <;> omega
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
def ldAt (S : AFull) (C : Cut) (p : Tm) : Tm := nf (.ld (ldOfWidth S.w) (.mvar C.mem) p)

/-- The `i`-th element from a pointer. -/
def elemAt (S : AFull) (C : Cut) (p : Tm) (i : Nat) : Tm :=
  if i = 0 then ldAt S C p else ldAt S C (.rop .add p (.lit (BitVec.ofNat 64 (S.w * i))))

/-- An accumulator's leaf: the word of its variable, or the 32-bit lane of it the symbolic step
    reads (`rdL`'s `cutT`). -/
def accT (q : Nat × Nat) : Tm := if q.2 = 0 then .var q.1 else cutT 32 (.var q.1) (q.2 - 1)

/-- A binary32 operation's result (zero-extended, `fpU`). -/
def small32 : Tm → Bool
  | .uf k _ _ _ => (k / 16) % 2 == 0 && (k % 16 == 1 || k % 16 == 2 || k % 16 == 3)
  | _ => false

/-- An accumulator's next value, from what the cut binds its variable to: the word, or a lane of
    a half `atCut` put together from two binary32 lanes (`joinHalf`). -/
def newT (dbl : Bool) (θ : Nat → Option Tm) (q : Nat × Nat) : Option Tm :=
  if q.2 = 0 then θ q.1 else
  if dbl then none else
  match θ q.1 with
  | some (.rop .or x (.sh .slli y 32)) =>
    if q.2 = 1 then some x else if q.2 = 2 && small32 x then some y else none
  | _ => none

/-- The leaves of a segment from the loop's cut, with their bounds: the accumulators (at most
    `N · m`), an iteration's elements. -/
def loopRng (S : AFull) (L : ALoop) (C : Cut) : List (Tm × Rat) :=
  L.as.map (fun a => (accT a, (L.N : Rat) * L.m)) ++ L.bs.map (fun b => (accT b, (L.N : Rat) * L.m)) ++
    L.arrs.flatMap fun q => (List.range L.u).flatMap fun i =>
      [(elemAt S C q.2.2.1 i, q.2.1), (elemAt S C q.2.2.2 i, q.2.1)]

/-- The counter is not 0 (an iteration is left). -/
def ALoop.live (L : ALoop) : Tm := .br .bne (.var L.c) (.lit 0)

/-- Each accumulator's leaf with its next value. -/
def lanesOf (dbl : Bool) (θ : Nat → Option Tm) (as : List (Nat × Nat)) : Option (List (Tm × Tm)) :=
  as.mapM fun q => (newT dbl θ q).map fun t => (accT q, t)

/-- The loop's first arrival at its cut: the counter is the trip count, the pointers the arrays'
    bases, the memory the entry's, the accumulators `+0`. -/
def initOk (dec : Path → Tm → Option Bool) (L : ALoop) (θ μ : Nat → Option Tm) (base : Tm)
    (P : Path) : Bool :=
  match θ L.c with
  | some tc =>
    eqUnder dec 4 P tc L.n && base == .mvar 0 &&
      (L.as ++ L.bs).all (fun a => θ a.1 == some (.lit 0)) &&
      L.arrs.all fun q =>
        eqUnder dec 4 P (substUsing θ μ q.2.2.1) q.1 && eqUnder dec 4 P (substUsing θ μ q.2.2.2) q.1
  | none => false

/-- One iteration from the cut back to it: the counter down by `u` (from a nonzero value), the
    pointers up by `u` elements, the memory unchanged, each accumulator moved by at most `u · m`
    and the sums' difference by at most `u · d` (`lanesB_sound`). -/
def stepOk (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut)
    (θ μ : Nat → Option Tm) (base : Tm) (P : Path) : Bool :=
  let R := loopRng S L C
  match θ L.c with
  | some tc =>
    proves dec P L.live && eqUnder dec 4 P (.rop .add tc (.lit (BitVec.ofNat 64 L.u))) (.var L.c) &&
      base == .mvar C.mem &&
      (L.arrs.all fun q =>
        eqUnder dec 4 P (substUsing θ μ q.2.2.1)
            (.rop .add q.2.2.1 (.lit (BitVec.ofNat 64 (S.w * L.u)))) &&
          eqUnder dec 4 P (substUsing θ μ q.2.2.2)
            (.rop .add q.2.2.2 (.lit (BitVec.ofNat 64 (S.w * L.u))))) &&
      match lanesOf S.dbl θ L.as, lanesOf S.dbl θ L.bs with
      | some lA, some lB =>
        match lanesB R S.dbl lA, lanesB R S.dbl lB with
        | some (rA, gA, eA), some (rB, gB, eB) =>
          rA.isPerm rB && decide (gA ≤ (L.u : Rat) * L.m) && decide (gB ≤ (L.u : Rat) * L.m) &&
            decide (eA + eB ≤ (L.u : Rat) * L.d)
        | _, _ => false
      | _, _ => false
  | none => false

/-- The approximate cut check. -/
def approxCut (dec : Path → Tm → Option Bool) (S : AFull) (C : Cut) (cr : List (Nat × Tm))
    (σL σR : Side) (P : Path) : Bool :=
  match S.loop with
  | some L =>
    initOk dec L (pin C cr σL σR) (C.memories σL σR) (C.base σL σR) P ||
      stepOk dec S L C (pin C cr σL σR) (C.memories σL σR) (C.base σL σR) P
  | none => false

/-- An output after the loop: the accumulators' sums' difference (at most `N · d`) and the two
    inferred errors within `ε`. -/
def pairOut (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (tL tR : Tm) : Bool :=
  let R := loopRng S L C
  proves dec P L.live &&
    match restOfL S.dbl (L.as.map accT) tL, restOfL S.dbl (L.bs.map accT) tR, infer R S.dbl tL,
        infer R S.dbl tR with
    | some rL, some rR, some iL, some iR =>
      rL.isPerm rR && decide ((L.N : Rat) * L.d + (iL.2 + iR.2) ≤ S.eps)
    | _, _, _, _ => false

/-- An output: within `ε` from the inputs' ranges, or after the loop. -/
def outOk (dec : Path → Tm → Option Bool) (X : Cert) (S : AFull) (P : Path) (tL tR : Tm) : Bool :=
  approxOk S.rng S.dbl S.eps tL tR ||
    match S.loop, X.cuts with
    | some L, [C] => pairOut dec S L C P tL tR
    | _, _ => false

/-- The approximate return check. -/
def approxFinal (dec : Path → Tm → Option Bool) (X : Cert) (S : AFull) : SegmentChecks where
  cut := approxCut dec S
  final := fun L R P =>
    isa.cutOk L R &&
      ((X.outs ++ preservedRegs).all (fun r => eqUnder dec 4 P (get L r) (get R r)) &&
        (memEqX (eqUnder dec 4 P) X.zone S L.mem R.mem &&
          (S.outs.all fun A => outOk dec X S P
            (low32 S.dbl (nf (.ld (ldOfWidth S.w) L.mem A)))
            (low32 S.dbl (nf (.ld (ldOfWidth S.w) R.mem A)))) &&
          S.vouts.all fun q => decide (q.1 < 32) && decide (q.2 < 128 / S.e) &&
            outOk dec X S P (low32 S.dbl (rdL L q.1 S.e q.2)) (low32 S.dbl (rdL R q.1 S.e q.2))))

/-- The inputs in the checker's canonical form (the terms the symbolic states hold). -/
def AFull.normed (S : AFull) : AFull := { S with rng := S.rng.map fun p => (norm p.1, p.2) }

theorem AFull.normed_ok {ρ : Env} {S : AFull} (h : RangesOk ρ S.dbl S.rng) : RangesOk ρ S.dbl S.normed.rng := by
  intro p hp
  simp only [AFull.normed, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨v, hv, hb⟩ := h q hq
  exact ⟨v, by rw [norm_W]; exact hv, hb⟩

/-- What the loop's invariant needs of its cut: the loop's variables below 64 (so they are 0 at
    the entry, where the invariant holds with no iteration counted), one memory other than the
    entry's, replaced at each arrival, and no other inputs. -/
def loopStatic (S : AFull) (L : ALoop) (C : Cut) : Bool :=
  C.wf && C.mem != 0 && C.memRight.isNone && !C.keepMemL && S.rng.isEmpty &&
    ((L.c, 0) :: (L.as ++ L.bs)).all (fun v => decide (32 ≤ v.1 ∧ v.1 < 64 ∧ v.2 ≤ 2 ∧
      (v.2 = 0 ∨ S.dbl = false))) && decide (0 ≤ L.m) &&
    decide (0 ≤ L.d) && decide (0 < L.u) && regOnly L.n && L.arrs.all (fun q => regOnly q.1) &&
    L.arrs.all (fun q => noHv q.2.2.1 && noHv q.2.2.2)

theorem loopStatic_normed (S : AFull) (L : ALoop) (C : Cut) :
    loopStatic S.normed L C = loopStatic S L C := by
  cases S with
  | mk dbl rng outs eps loop vouts => cases rng <;> rfl

/-- Straight-line code (no cuts), or one reduction loop (`ALoop`). -/
def cutsOk (X : Cert) (S : AFull) : Bool :=
  match S.loop, X.cuts with
  | none, [] => true
  | some L, [C] => loopStatic S L C
  | _, _ => false

/-- The checker: straight-line segments or one reduction loop, one entry memory, outputs over
    the entry registers. -/
def checkWithF (dec : Path → Tm → Option Bool) (cL : Code) (DL : Dom) (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (X : Cert) (S : AFull) : Bool :=
  cutsOk X S && X.entryMemR == 0 && S.outs.all regOnly &&
    checkWithChecks isa (decLem X.lemmas dec) (approxFinal (decLem X.lemmas dec) X S.normed) (fun _ _ p => p)
      cL DL cR DR X (entrySide eL) (X.rightEntry eR)

/-! ## Soundness -/

theorem ld_out_W (ρ : Env) (S : AFull) (Mt A : Tm) :
    (nf (.ld (ldOfWidth S.w) Mt A)).W ρ = BitVec.ofNat 64 (readLE (Mt.M ρ) (A.W ρ) S.w) := by
  rw [nf_W]
  exact ld_width_W ρ Mt A (by unfold AFull.w; split <;> rfl)

/-! ### The loop's invariant -/

/-- At the loop's cut, with `c` elements left (`k = N - c` counted): each accumulator finite
    with magnitude at most `k · m`, the sums' difference at most `k · d`; the `c` elements left of
    each array finite and bounded. -/
def LInv (S : AFull) (L : ALoop) (C : Cut) (env : Env) : Prop :=
  (env.w L.c).toNat ≤ L.N ∧ (env.w L.c).toNat % L.u = 0 ∧
    (∀ a ∈ L.as ++ L.bs, ∃ A, valW S.dbl ((accT a).W env) = some A ∧
      A.abs ≤ ((L.N - (env.w L.c).toNat : Nat) : Rat) * L.m) ∧
    (sumV env S.dbl (L.as.map accT) - sumV env S.dbl (L.bs.map accT)).abs ≤
      ((L.N - (env.w L.c).toNat : Nat) : Rat) * L.d ∧
    ∀ q ∈ L.arrs, ∀ i, i < (env.w L.c).toNat →
      finAt S.dbl S.w (env.m C.mem) (q.2.2.1.W env + BitVec.ofNat 64 (S.w * i)) q.2.1 ∧
      finAt S.dbl S.w (env.m C.mem) (q.2.2.2.W env + BitVec.ofNat 64 (S.w * i)) q.2.1

/-- What the proof keeps about each segment's valuation. -/
def AInv (X : Cert) (S : AFull) (s : Arm64.State) (env : Env) : Prop :=
  env.u = fpU ∧ RangesOk env S.dbl S.normed.rng ∧ (∀ i, i < 32 → env.w i = mach.reg s i) ∧
    env.m 0 = mach.mem s ∧ ∀ L C, S.loop = some L → X.cuts = [C] → LInv S L C env

theorem valW_zero (dbl : Bool) : valW dbl 0 = some 0 := by cases dbl <;> rfl

theorem nat_sub_le_rat (N c : Nat) {m : Rat} (hm : 0 ≤ m) : ((N - c : Nat) : Rat) * m ≤ (N : Rat) * m :=
  mul_le_mul_r (by exact_mod_cast Nat.sub_le N c) hm

theorem nat_mul_nonneg (k : Nat) {m : Rat} (hm : 0 ≤ m) : 0 ≤ (k : Rat) * m :=
  Rat.mul_nonneg (by exact_mod_cast Nat.zero_le k) hm

theorem loopStatic_parts {S : AFull} {L : ALoop} {C : Cut} (h : loopStatic S L C = true) :
    C.wf = true ∧ C.mem ≠ 0 ∧ C.memRight = none ∧ C.keepMemL = false ∧ S.rng = [] ∧
      (32 ≤ L.c ∧ L.c < 64 ∧ 0 ≤ 2 ∧ (True ∨ S.dbl = false)) ∧
      (∀ a ∈ L.as ++ L.bs, 32 ≤ a.1 ∧ a.1 < 64 ∧ a.2 ≤ 2 ∧ (a.2 = 0 ∨ S.dbl = false)) ∧ 0 ≤ L.m ∧
      0 ≤ L.d ∧ 0 < L.u ∧ regOnly L.n = true ∧ (∀ q ∈ L.arrs, regOnly q.1 = true) ∧
      ∀ q ∈ L.arrs, noHv q.2.2.1 = true ∧ noHv q.2.2.2 = true := by
  simp only [loopStatic, Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true', List.isEmpty_iff, List.all_cons, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hm⟩, hr⟩, hk⟩, hrng⟩, ⟨hc, hab⟩⟩, hm0⟩, hd0⟩, hu⟩, hn⟩, harr⟩, hnh⟩ := h
  exact ⟨hwf, hm, hr, hk, hrng, hc, hab, hm0, hd0, hu, hn, harr, hnh⟩

theorem leafV_var (ρ : Env) (dbl : Bool) (v : Nat) : leafV ρ dbl (.var v) = (valW dbl (ρ.w v)).getD 0 := rfl

theorem cutT32_bit (ρ : Env) (t : Tm) (k b : Nat) (hb : b < 64) :
    ((cutT 32 t k).W ρ).getLsbD b = (decide (b < 32) && (t.W ρ).getLsbD (b + 32 * k)) := by
  rw [cutT_W ρ (by decide), mskT_getLsbD ρ (by decide) _ b hb, W_nfSh]
  simp only [evalSh, BitVec.getLsbD_ushiftRight]
  rw [Nat.add_comm (32 * k) b]

/-- An accumulator's leaf reads only its variable. -/
theorem accT_dep {ρ ρ' : Env} (q : Nat × Nat) (h : ρ'.w q.1 = ρ.w q.1) :
    (accT q).W ρ' = (accT q).W ρ := by
  unfold accT
  split
  · exact h
  · apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [cutT32_bit _ _ _ _ hb, cutT32_bit _ _ _ _ hb,
      show (Tm.var q.1).W ρ' = ρ'.w q.1 from rfl, show (Tm.var q.1).W ρ = ρ.w q.1 from rfl, h]

theorem accT_zero {ρ : Env} (q : Nat × Nat) (h : ρ.w q.1 = 0) : (accT q).W ρ = 0 := by
  unfold accT
  split
  · exact h
  · apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [cutT32_bit _ _ _ _ hb, show (Tm.var q.1).W ρ = ρ.w q.1 from rfl, h]; simp

theorem valW_low {w w' : Word} (h : ∀ b, b < 32 → w.getLsbD b = w'.getLsbD b) :
    valW false w = valW false w' := by
  unfold valW
  have e : view false w = view false w' := by
    show w.truncate 32 = w'.truncate 32
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
    simp [hb, h b hb]
  rw [e]

theorem small32_lt {ρ : Env} {t : Tm} (hu : ρ.u = fpU) (h : small32 t = true) : (t.W ρ).toNat < 2 ^ 32 := by
  cases t with
  | uf k a b c =>
    simp only [small32, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨hd, hk⟩ := h
    change (ρ.u k (a.W ρ) (b.W ρ) (c.W ρ)).toNat < 2 ^ 32
    rw [hu]
    unfold fpU
    have hdbl : ((k / 16) % 2 == 1) = false := by simp [hd]
    rcases hk with (hk | hk) | hk <;> simp only [hk, hdbl] <;>
      simp [BitVec.toNat_setWidth, Nat.mod_lt _ (by decide : 0 < 2 ^ 32)] <;> omega
  | _ => simp [small32] at h

/-- A next value is the accumulator's leaf at the arrival. -/
theorem newT_spec {θ : Nat → Option Tm} {ρ ρ' : Env} {dbl : Bool} (hu : ρ.u = fpU)
    (hθ : ∀ v t, θ v = some t → ρ'.w v = t.W ρ) {q : Nat × Nat} {t : Tm}
    (h : newT dbl θ q = some t) : valW dbl ((accT q).W ρ') = valW dbl (t.W ρ) := by
  unfold newT at h
  split at h
  · rename_i h0
    unfold accT; rw [if_pos h0]; exact congrArg _ (hθ _ _ h)
  · rename_i h0
    split at h
    · cases h
    · rename_i hdbl
      simp only [Bool.not_eq_true] at hdbl
      subst hdbl
      split at h
      · rename_i x y hxy
        have hw : ρ'.w q.1 = x.W ρ ||| (y.W ρ <<< 32) := hθ _ _ hxy
        unfold accT; rw [if_neg h0]
        apply valW_low
        intro b hb
        rw [cutT32_bit _ _ _ _ (by omega), show (Tm.var q.1).W ρ' = ρ'.w q.1 from rfl, hw]
        split at h
        · rename_i h1
          cases h
          rw [h1]
          simp [hb, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
          try omega
        · split at h
          · rename_i h2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            cases h
            have hx := small32_lt hu h2.2
            have hz : (x.W ρ).getLsbD (b + 32) = false := by
              rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
                (Nat.pow_le_pow_right (by decide) (by omega)))]
            rw [h2.1]
            simp [hb, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hz]
            try omega
          · cases h
      · cases h

theorem sumV_zero (env : Env) (dbl : Bool) (l : List (Nat × Nat)) (h : ∀ a ∈ l, env.w a.1 = 0) :
    sumV env dbl (l.map accT) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, sumV, List.foldr] at ih' ⊢
    rw [ih']
    show (valW dbl ((accT a).W env)).getD 0 + 0 = 0
    rw [accT_zero a (h a List.mem_cons_self), valW_zero]
    show (0 : Rat) + 0 = 0
    grind

theorem sumV_vars (ρ ρ' : Env) (dbl : Bool) (l : List (Nat × Nat)) (h : ∀ a ∈ l, ρ'.w a.1 = ρ.w a.1) :
    sumV ρ' dbl (l.map accT) = sumV ρ dbl (l.map accT) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, sumV, List.foldr] at ih' ⊢
    rw [ih']
    show (valW dbl ((accT a).W ρ')).getD 0 + _ = (valW dbl ((accT a).W ρ)).getD 0 + _
    rw [accT_dep a (h a List.mem_cons_self)]

theorem LInv_entry {S : AFull} {L : ALoop} {C : Cut} (h : loopStatic S L C = true) (s : Arm64.State) :
    LInv S L C (entryEnv (M := mach) s) := by
  obtain ⟨-, -, -, -, -, hc, hab, hm, hd, -⟩ := loopStatic_parts h
  have z : ∀ v, 32 ≤ v ∧ v < 64 → (entryEnv (M := mach) s).w v = 0 := fun v hv => by
    simp [entryEnv, Gen.regN, show ¬ v < 32 by omega, show ¬ 64 ≤ v by omega]
  refine ⟨by rw [z _ ⟨hc.1, hc.2.1⟩]; simp, by rw [z _ ⟨hc.1, hc.2.1⟩]; simp,
    fun a ha => ⟨0, by rw [accT_zero a (z _ ⟨(hab a ha).1, (hab a ha).2.1⟩)]; exact valW_zero _,
      Rat.le_trans (by decide) (nat_mul_nonneg _ hm)⟩,
    ?_, fun q _ i hi => by rw [z _ ⟨hc.1, hc.2.1⟩] at hi; simp at hi⟩
  rw [sumV_zero _ _ _ (fun a ha => z _ ⟨(hab a (List.mem_append_left _ ha)).1, (hab a (List.mem_append_left _ ha)).2.1⟩),
    sumV_zero _ _ _ (fun a ha => z _ ⟨(hab a (List.mem_append_right _ ha)).1, (hab a (List.mem_append_right _ ha)).2.1⟩)]
  exact Rat.le_trans (show ((0:Rat) - 0).abs ≤ 0 by rw [Rat.sub_self]; decide) (nat_mul_nonneg _ hd)

/-- The invariant does not read the start registers (`hv`). -/
theorem LInv_h {S : AFull} {L : ALoop} {C : Cut} {ρ : Env} (h' : Bool → Nat → Word)
    (hn : ∀ q ∈ L.arrs, noHv q.2.2.1 = true ∧ noHv q.2.2.2 = true) (hI : LInv S L C ρ) :
    LInv S L C { ρ with h := h' } := by
  obtain ⟨h1, h0, h2, h3, h4⟩ := hI
  refine ⟨h1, h0, fun a ha => by rw [accT_dep (ρ' := { ρ with h := h' }) (ρ := ρ) a rfl]; exact h2 a ha, ?_, fun q hq i hi => ?_⟩
  · rw [sumV_vars ρ { ρ with h := h' } S.dbl L.as (fun _ _ => rfl),
      sumV_vars ρ { ρ with h := h' } S.dbl L.bs (fun _ _ => rfl)]; exact h3
  have e1 : q.2.2.1.W { ρ with h := h' } = q.2.2.1.W ρ := by
    unfold Tm.W; rw [noHv_eval _ _ (hn q hq).1]
  have e2 : q.2.2.2.W { ρ with h := h' } = q.2.2.2.W ρ := by
    unfold Tm.W; rw [noHv_eval _ _ (hn q hq).2]
  rw [e1, e2]; exact h4 q hq i hi

theorem ldAt_W (ρ : Env) (S : AFull) (C : Cut) (p : Tm) :
    (ldAt S C p).W ρ = BitVec.ofNat 64 (readLE (ρ.m C.mem) (p.W ρ) S.w) :=
  ld_out_W ρ S (.mvar C.mem) p

theorem elemAt_W (ρ : Env) (S : AFull) (C : Cut) (p : Tm) (i : Nat) :
    (elemAt S C p i).W ρ = BitVec.ofNat 64 (readLE (ρ.m C.mem) (p.W ρ + BitVec.ofNat 64 (S.w * i)) S.w) := by
  unfold elemAt
  split
  · rename_i h; subst h; rw [ldAt_W]; simp
  · rw [ldAt_W]; rfl

theorem leafV_of {ρ : Env} {dbl : Bool} {t : Tm} {A : Rat} (h : valW dbl (t.W ρ) = some A) :
    leafV ρ dbl t = A := by
  show (valW dbl (t.W ρ)).getD 0 = A
  rw [h]; rfl

theorem live_ne {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {L : ALoop}
    {ρ : Env} (h : proves dec P L.live = true) (hP : P.Holds ρ) : ρ.w L.c ≠ 0 := by
  have := proves_sound hdec h hP
  simpa [ALoop.live, Tm.B, Tm.eval, evalBr] using this

/-- An iteration is left: at least `u` elements. -/
theorem left_ge {L : ALoop} {ρ : Env} (hmod : (ρ.w L.c).toNat % L.u = 0) (hu : 0 < L.u)
    (hc : ρ.w L.c ≠ 0) : L.u ≤ (ρ.w L.c).toNat := by
  have : (ρ.w L.c).toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by simpa using h0))
  exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)

/-- The leaves' ranges hold at the cut while an iteration is left. -/
theorem loopRng_ok {S : AFull} {L : ALoop} {C : Cut} {ρ : Env} (hI : LInv S L C ρ) (hm : 0 ≤ L.m)
    (hu : 0 < L.u) (hc : ρ.w L.c ≠ 0) : RangesOk ρ S.dbl (loopRng S L C) := by
  obtain ⟨-, hmod, hacc, -, harr⟩ := hI
  have hc0 := left_ge hmod hu hc
  intro p hp
  simp only [loopRng, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨q, hq, i, hi, rfl | rfl⟩
  · obtain ⟨A, hA, hA'⟩ := hacc a (List.mem_append_left _ ha)
    exact ⟨A, hA, Rat.le_trans hA' (nat_sub_le_rat _ _ hm)⟩
  · obtain ⟨A, hA, hA'⟩ := hacc b (List.mem_append_right _ hb)
    exact ⟨A, hA, Rat.le_trans hA' (nat_sub_le_rat _ _ hm)⟩
  · obtain ⟨v, hv, hb⟩ := (harr q hq i (by omega)).1
    exact ⟨v, by show valW S.dbl ((elemAt S C q.2.2.1 i).W ρ) = some v; rw [elemAt_W]; exact hv, hb⟩
  · obtain ⟨v, hv, hb⟩ := (harr q hq i (by omega)).2
    exact ⟨v, by show valW S.dbl ((elemAt S C q.2.2.2 i).W ρ) = some v; rw [elemAt_W]; exact hv, hb⟩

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

theorem addr_step (p : Word) (w u i : Nat) :
    p + BitVec.ofNat 64 (w * u) + BitVec.ofNat 64 (w * i) = p + BitVec.ofNat 64 (w * (u + i)) := by
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem abs_diff3 (x y a b P : Rat) :
    (x - y).abs ≤ (x - (a + P)).abs + (a - b).abs + (y - (b + P)).abs := by
  have e : x - y = (x - (a + P)) + (a - b) + -(y - (b + P)) := by grind
  rw [e]
  have t1 := abs_add_le ((x - (a + P)) + (a - b)) (-(y - (b + P)))
  have t2 := abs_add_le (x - (a + P)) (a - b)
  rw [abs_neg'] at t1
  grind

/-- The accumulators' lanes: their next values are their leaves at the arrival. -/
theorem lanesOf_spec {θ : Nat → Option Tm} {ρ ρ' : Env} {dbl : Bool} (hu : ρ.u = fpU)
    (hθ : ∀ v t, θ v = some t → ρ'.w v = t.W ρ) :
    ∀ (as : List (Nat × Nat)) {l : List (Tm × Tm)}, lanesOf dbl θ as = some l →
      l.map (·.1) = as.map accT ∧ sumV ρ' dbl (as.map accT) = sumV ρ dbl (l.map (·.2)) ∧
      ∀ a ∈ as, ∃ t, valW dbl ((accT a).W ρ') = valW dbl (t.W ρ) ∧ (accT a, t) ∈ l
  | [], l, h => by
    simp only [lanesOf, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp [sumV]
  | a :: as, l, h => by
    unfold lanesOf at h
    rw [List.mapM_cons] at h
    cases hta : newT dbl θ a with
    | none => simp [hta] at h
    | some t =>
      cases hl : List.mapM (fun q => (newT dbl θ q).map fun t => (accT q, t)) as with
      | none => simp [hta, hl] at h
      | some l' =>
        simp only [hta, hl, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        obtain ⟨e1, e2, e3⟩ := lanesOf_spec (dbl := dbl) hu hθ as (l := l') hl
        have ea := newT_spec hu hθ hta
        refine ⟨by simp [e1], ?_, ?_⟩
        · simp only [List.map_cons, sumV, List.foldr] at e2 ⊢
          rw [e2]
          show (valW dbl ((accT a).W ρ')).getD 0 + _ = (valW dbl (t.W ρ)).getD 0 + _
          rw [ea]
        · intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact ⟨t, ea, List.mem_cons_self⟩
          · obtain ⟨t', h1, h2⟩ := e3 b hb
            exact ⟨t', h1, List.mem_cons_of_mem _ h2⟩

set_option maxHeartbeats 1000000 in
/-- The invariant at an arrival at the loop's cut. -/
theorem loop_preserve {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull}
    {L : ALoop} {C : Cut} {cr : List (Nat × Tm)} {σL σR : Side} {P : Path} {ρ : Env}
    {s : Arm64.State} (hs : loopStatic S L C = true) (hI : LInv S L C ρ) (hu : ρ.u = fpU)
    (hw : ∀ i, i < 32 → ρ.w i = mach.reg s i) (hm0 : ρ.m 0 = mach.mem s)
    (hpre : L.Pre S.dbl S.w s) (hP : P.Holds ρ)
    (hθ : ∀ i t, pin C cr σL σR i = some t → isWT t = true)
    (hμ : ∀ j t, C.memories σL σR j = some t → t.isM = true)
    (h : (initOk dec L (pin C cr σL σR) (C.memories σL σR) (C.base σL σR) P ||
      stepOk dec S L C (pin C cr σL σR) (C.memories σL σR) (C.base σL σR) P) = true) :
    LInv S L C (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)) := by
  obtain ⟨-, hmem, hmr, hk, -, -, -, hm, hd, hu0, hn, harr, -⟩ := loopStatic_parts hs
  have hE : ∀ t, regOnly t = true → t.W ρ = t.W (entryEnv (M := mach) s) := fun t ht =>
    regOnly_W (fun i hi => by rw [hw i hi]; simp [entryEnv, Gen.regN, hi]) t ht
  have hM : (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)).m C.mem = (C.base σL σR).M ρ :=
    cutUsing_m_some (memories_mem hmr hk)
  have eqs (x y : Tm) (h : eqUnder dec 4 P x y = true) := eqUnder_sound hdec 4 P x y h hP
  rcases Bool.or_eq_true _ _ ▸ h with hi | hst
  · -- the first arrival
    unfold initOk at hi
    split at hi
    · rename_i tc htc
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hi
      obtain ⟨⟨⟨hcn, hb0⟩, hz⟩, hptr⟩ := hi
      have wc : (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)).w L.c =
          L.n.W (entryEnv (M := mach) s) := by
        rw [cutUsing_w_some htc, eqs _ _ hcn, hE _ hn]
      have m0 : (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)).m C.mem = mach.mem s := by
        rw [hM, hb0]; exact hm0
      have z : ∀ a ∈ L.as ++ L.bs, (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)).w a.1 = 0 :=
        fun a ha => by rw [cutUsing_w_some (hz a ha)]; rfl
      refine ⟨by rw [wc]; exact hpre.1, by rw [wc]; exact hpre.2.1,
        fun a ha => ⟨0, by rw [accT_zero a (z a ha)]; exact valW_zero _,
          Rat.le_trans (by decide) (nat_mul_nonneg _ hm)⟩,
        ?_, ?_⟩
      · rw [sumV_zero _ _ _ (fun a ha => z a (List.mem_append_left _ ha)),
          sumV_zero _ _ _ (fun a ha => z a (List.mem_append_right _ ha))]
        exact Rat.le_trans (show ((0:Rat) - 0).abs ≤ 0 by rw [Rat.sub_self]; decide) (nat_mul_nonneg _ hd)
      · intro q hq i hi'
        rw [wc] at hi'
        have hq' := hptr q hq
        rw [m0, ← subst_W hθ hμ, ← subst_W hθ hμ, eqs _ _ hq'.1, eqs _ _ hq'.2, hE _ (harr q hq)]
        exact ⟨hpre.2.2 q hq i hi', hpre.2.2 q hq i hi'⟩
    · cases hi
  · -- one more iteration
    unfold stepOk at hst
    split at hst
    · rename_i tc htc
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hst
      obtain ⟨⟨⟨⟨hlive, hcdec⟩, hbase⟩, hptr⟩, hacc⟩ := hst
      have hc := live_ne hdec hlive hP
      obtain ⟨hcN, hmod, hacc0, hdiff, harrI⟩ := hI
      have hcu := left_ge hmod hu0 hc
      have hcW : (tc.W ρ).toNat + L.u = (ρ.w L.c).toNat := by
        have e : tc.W ρ + BitVec.ofNat 64 L.u = ρ.w L.c := eqs _ _ hcdec
        have e' := congrArg BitVec.toNat e
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at e'
        have := (tc.W ρ).isLt
        have := (ρ.w L.c).isLt
        omega
      have htc' : (tc.W ρ).toNat = (ρ.w L.c).toNat - L.u := by omega
      have wc : (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)).w L.c = tc.W ρ := cutUsing_w_some htc
      have hk1 : L.N - (tc.W ρ).toNat = (L.N - (ρ.w L.c).toNat) + L.u := by omega
      have hcast : ((L.N - (tc.W ρ).toNat : Nat) : Rat) = ((L.N - (ρ.w L.c).toNat : Nat) : Rat) + L.u := by
        rw [hk1]; push_cast; rfl
      have mm : (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)).m C.mem = ρ.m C.mem := by
        rw [hM, hbase]; rfl
      have hθw : ∀ v t, pin C cr σL σR v = some t →
          (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)).w v = t.W ρ := fun v t h => cutUsing_w_some h
      have hR := loopRng_ok ⟨hcN, hmod, hacc0, hdiff, harrI⟩ hm hu0 hc
      refine ⟨by rw [wc]; omega, by
        rw [wc, htc']; exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [hmod, Nat.mod_self]), ?_⟩
      split at hacc
      · rename_i lA lB hlA hlB
        split at hacc
        · rename_i rA gA eA rB gB eB hA hB
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
          obtain ⟨⟨⟨hperm, h1⟩, h2⟩, h3⟩ := hacc
          obtain ⟨sA1, sA2, -⟩ := lanesB_sound hR hu lA hA
          obtain ⟨sB1, sB2, -⟩ := lanesB_sound hR hu lB hB
          obtain ⟨lA1, lA2, lA3⟩ := lanesOf_spec (dbl := S.dbl) hu hθw L.as hlA
          obtain ⟨lB1, lB2, lB3⟩ := lanesOf_spec (dbl := S.dbl) hu hθw L.bs hlB
          refine ⟨?_, ?_, ?_⟩
          · intro a ha
            rw [wc, hcast]
            obtain ⟨A, hA0, hA'⟩ := hacc0 a ha
            have key : ∃ (t : Tm) (g : Rat), valW S.dbl ((accT a).W (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR))) =
                  valW S.dbl (t.W ρ) ∧ g ≤ (L.u : Rat) * L.m ∧
                ∃ v, valW S.dbl (t.W ρ) = some v ∧ (v - leafV ρ S.dbl (accT a)).abs ≤ g := by
              rcases List.mem_append.1 ha with ha' | ha'
              · obtain ⟨t, ht, hmemt⟩ := lA3 a ha'
                obtain ⟨v, hv, hb⟩ := sA1 _ hmemt
                exact ⟨t, gA, ht, h1, v, hv, hb⟩
              · obtain ⟨t, ht, hmemt⟩ := lB3 a ha'
                obtain ⟨v, hv, hb⟩ := sB1 _ hmemt
                exact ⟨t, gB, ht, h2, v, hv, hb⟩
            obtain ⟨t, g, ht, hg, v, hv, hb⟩ := key
            refine ⟨v, by rw [ht]; exact hv, ?_⟩
            rw [leafV_of hA0] at hb
            have t1 := abs_sub_tri v A 0
            rw [show v - 0 = v by grind, show A - 0 = A by grind] at t1
            grind
          · rw [wc, hcast, lA2, lB2]
            rw [lA1] at sA2
            rw [lB1, ← polyV_perm ρ S.dbl (List.isPerm_iff.1 hperm)] at sB2
            have := abs_diff3 (sumV ρ S.dbl (lA.map (·.2))) (sumV ρ S.dbl (lB.map (·.2)))
              (sumV ρ S.dbl (L.as.map accT)) (sumV ρ S.dbl (L.bs.map accT)) (polyV ρ S.dbl rA)
            grind
          · intro q hq i hi'
            rw [wc] at hi'
            have hq' := hptr q hq
            rw [mm, ← subst_W hθ hμ, ← subst_W hθ hμ, eqs _ _ hq'.1, eqs _ _ hq'.2]
            have := harrI q hq (L.u + i) (by omega)
            exact ⟨by rw [show (Tm.rop .add q.2.2.1 (.lit (BitVec.ofNat 64 (S.w * L.u)))).W ρ =
                q.2.2.1.W ρ + BitVec.ofNat 64 (S.w * L.u) from rfl, addr_step]; exact this.1,
              by rw [show (Tm.rop .add q.2.2.2 (.lit (BitVec.ofNat 64 (S.w * L.u)))).W ρ =
                q.2.2.2.W ρ + BitVec.ofNat 64 (S.w * L.u) from rfl, addr_step]; exact this.2⟩
        · cases hacc
      · cases hacc
    · cases hst

/-- An output after the loop is within `ε`. -/
theorem pairOut_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull}
    {L : ALoop} {C : Cut} {P : Path} {ρ : Env} {tL tR : Tm} (hs : loopStatic S L C = true)
    (hI : LInv S L C ρ) (hu : ρ.u = fpU) (hP : P.Holds ρ) (h : pairOut dec S L C P tL tR = true) :
    ∃ vL vR, valW S.dbl (tL.W ρ) = some vL ∧ valW S.dbl (tR.W ρ) = some vR ∧
      (vL - vR).abs ≤ S.eps := by
  obtain ⟨-, -, -, -, -, -, -, hm, hd, hu0, -⟩ := loopStatic_parts hs
  unfold pairOut at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hlive, h⟩ := h
  have hc := live_ne hdec hlive hP
  have hr := loopRng_ok hI hm hu0 hc
  obtain ⟨-, -, -, hAB, -⟩ := hI
  split at h
  · rename_i rL rR iL iR hrL hrR hiL hiR
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hperm, hle⟩ := h
    obtain ⟨vL, vR, hvL, hvR, g⟩ := pairL_sound hr hu hrL hrR hperm hiL hiR
    have := nat_sub_le_rat L.N (ρ.w L.c).toNat hd
    exact ⟨vL, vR, hvL, hvR, by grind⟩
  · cases h

theorem checkWithF_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert} {S : AFull}
    (h : checkWithF dec cL DL eL cR DR eR X S = true) :
    ApproxEquivF cL DL eL cR DR eR (Rel.Pre X) (obsOf X) S := by
  intro s sL sR ⟨hpc, hent, hpre, hrng⟩ hrL hrR
  unfold checkWithF at h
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
    refine ⟨rfl, AFull.normed_ok hrng.1, fun i hi => by simp [entryEnv, Gen.regN, hi], rfl, ?_⟩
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
      refine ⟨hu, by simp [AFull.normed, hrng0, RangesOk], fun i hi => ?_, ?_, ?_⟩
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
          simpa [approxFinal, approxCut, AFull.normed, hl] using hcut
        exact LInv_h _ (loopStatic_parts hs).2.2.2.2.2.2.2.2.2.2.2.2
          (loop_preserve hdec' hs (hI L C hl hx) hu hw hm0 (hrng.2 L hl) hpath (pin_isW hvarsC)
            (cutMemories_isM hMb hMR) hcut'))
    hctx hL hR rfl rfl (factsPath_holds hpre) hentry
    (fun env a b path u v inv hpath checked ctx left right hpcab _ => by
      obtain ⟨hu, hr, -, -, hI⟩ := inv
      simp only [approxFinal, Bool.and_eq_true, List.all_eq_true] at checked
      obtain ⟨_, hregs, ⟨hmem, hout⟩, hvout⟩ := checked
      have eqs (x y : Tm) (h : eqUnder (decLem X.lemmas dec) 4 path x y = true) :=
        eqUnder_sound hdec' 4 path x y h hpath
      have hA : ∀ A ∈ S.outs, A.W env = A.W (entryEnv (M := mach) s) := fun A hA =>
        regOnly_W (fun i hi => by rw [ctx.regs i hi]; simp [entryEnv, Gen.regN, hi]) A (hreg A hA)
      -- an output's two terms, checked by `outOk`: finite and within `eps`
      have hO : ∀ tL tR, outOk (decLem X.lemmas dec) X S.normed path tL tR = true →
          ∃ vL vR, valW S.dbl (tL.W env) = some vL ∧ valW S.dbl (tR.W env) = some vR ∧
            (vL - vR).abs ≤ S.eps := by
        intro tL tR ho
        simp only [outOk, Bool.or_eq_true] at ho
        rcases ho with ho | ho
        · exact approxOk_sound hr hu ho
        · split at ho
          · rename_i L C hl hx
            have hl' : S.loop = some L := by simpa [AFull.normed] using hl
            obtain ⟨L', hl2, -, hs⟩ := hloop C (by rw [hx]; simp)
            rw [hl'] at hl2; cases hl2
            exact pairOut_sound hdec' (S := S.normed) (by rw [loopStatic_normed]; exact hs)
              (hI L C hl' hx) hu hpath ho
          · cases ho
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
              have hl' : S.loop = some L := by simpa [AFull.normed] using hl
              obtain ⟨L', hl2, -, hs⟩ := hloop C (by rw [hx]; simp)
              rw [hl'] at hl2; cases hl2
              exact pairOut_sound hdec' (S := S.normed) (by rw [loopStatic_normed]; exact hs)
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
        · unfold outVal; rw [m2]; exact h2
      · intro q hq
        obtain ⟨⟨hj32, hi⟩, ho⟩ := hvout q hq
        have hj32 : q.1 < 32 := of_decide_eq_true hj32
        have hi : q.2 < 128 / S.e := of_decide_eq_true hi
        have he : okE S.e = true := by unfold AFull.e; split <;> decide
        obtain ⟨vL, vR, h1, h2, h3⟩ := hO _ _ ho
        change valW S.dbl ((low32 S.dbl (rdL a q.1 S.e q.2)).W env) = some vL at h1
        change valW S.dbl ((low32 S.dbl (rdL b q.1 S.e q.2)).W env) = some vR at h2
        rw [low32_val, rdL_W left.2.2.2.2.2 hj32 he hi] at h1
        rw [low32_val, rdL_W right.2.2.2.2.2 hj32 he hi] at h2
        exact ⟨vL, vR, h1, h2, h3⟩)
    hrL hrR

/-! ## The specification, apart from the proof's hints -/

/-- A reduction loop's specification: the trip count (a term over the entry registers), assumed
    at most `N` and a multiple of `mul`, and the arrays the loop reads (base address over the
    entry registers, each of the trip count's elements a finite float of magnitude at most the
    bound). -/
structure ALoopSpec where
  N : Nat
  n : Tm
  arrs : List (Tm × Rat) := []
  mul : Nat := 1

/-- What is approximate, and how much: the outputs (addresses over the entry registers) within
    `eps`, when the inputs (`rng`: terms over the entry state, each a finite float of magnitude at
    most its bound) and the loop's arrays are in range. -/
structure ASpec where
  dbl : Bool
  rng : List (Tm × Rat)
  outs : List Tm
  eps : Rat
  loop : Option ALoopSpec := none
  /-- Vector register lanes that are outputs (`AFull.vouts`). -/
  vouts : List (Nat × Nat) := []

/-- The proof's hints for a loop (inferred, not trusted; `ApproxLoopInfer.lean`): each array's
    left and right pointer at the cut, the counter and accumulator variables, the elements per
    iteration, the per-element growths. -/
structure AHint where
  ptrs : List (Tm × Tm) := []
  c : Nat
  as : List (Nat × Nat)
  bs : List (Nat × Nat)
  u : Nat := 1
  m : Rat
  d : Rat

/-- An output's width in bytes. -/
def ASpec.w (S : ASpec) : Nat := if S.dbl then 8 else 4

def ALoopSpec.Pre (L : ALoopSpec) (dbl : Bool) (w : Nat) (s : Arm64.State) : Prop :=
  (L.n.W (entryEnv (M := mach) s)).toNat ≤ L.N ∧ (L.n.W (entryEnv (M := mach) s)).toNat % L.mul = 0 ∧
    ∀ q ∈ L.arrs, ∀ i, i < (L.n.W (entryEnv (M := mach) s)).toNat →
      finAt dbl w (mach.mem s) (q.1.W (entryEnv (M := mach) s) + BitVec.ofNat 64 (w * i)) q.2

/-- The input precondition, on the entry state: specification fields only. -/
def ASpec.Pre (S : ASpec) (s : Arm64.State) : Prop :=
  RangesOk (entryEnv (M := mach) s) S.dbl S.rng ∧ ∀ L, S.loop = some L → L.Pre S.dbl S.w s

def ASpec.toF (S : ASpec) : AFull :=
  { dbl := S.dbl, rng := S.rng, outs := S.outs, eps := S.eps, vouts := S.vouts }

/-- Error-bounded equivalence: `PartialEquiv` (Spec.lean) with the declared outputs finite and
    within `S.eps` of each other, under `S.Pre`. -/
def ApproxEquiv (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (pre : Arm64.State → Prop) (o : Obs) (S : ASpec) : Prop :=
  Core.PartialEquiv (NoCompiler.ISA.AArch64.Step cL Perm.top) (NoCompiler.ISA.AArch64.InD DL)
    (NoCompiler.ISA.AArch64.Step cR Perm.top) (NoCompiler.ISA.AArch64.InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ pre s ∧ S.Pre s)
    (ObsEq o S.toF)

/-- The checker's loop: the specification's trip count and arrays with the hints. -/
def ALoopSpec.withHint (sp : ALoopSpec) (h : AHint) : ALoop :=
  { N := sp.N, n := sp.n, arrs := List.zipWith (fun a p => (a.1, a.2, p.1, p.2)) sp.arrs h.ptrs,
    c := h.c, as := h.as, bs := h.bs, u := h.u, m := h.m, d := h.d }

/-- The specification with the hints: the loop's elements per iteration must divide the
    specified multiple. -/
def combine (S : ASpec) (H : Option AHint) : Option AFull :=
  match S.loop, H with
  | none, none => some S.toF
  | some sp, some h => if sp.mul % h.u == 0 then some { S.toF with loop := some (sp.withHint h) } else none
  | _, _ => none

theorem mem_zipWith' {α β γ : Type} {f : α → β → γ} :
    ∀ {l1 : List α} {l2 : List β} {c : γ}, c ∈ List.zipWith f l1 l2 → ∃ a ∈ l1, ∃ b, c = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l1, b :: l2, c, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self .., b, h⟩
    · obtain ⟨a', ha', b', e⟩ := mem_zipWith' h
      exact ⟨a', List.mem_cons_of_mem _ ha', b', e⟩

theorem combine_pre {S : ASpec} {H : Option AHint} {F : AFull} (hc : combine S H = some F)
    {s : Arm64.State} (h : S.Pre s) : F.Pre s := by
  unfold combine at hc
  cases hs : S.loop <;> cases H <;> simp only [hs, reduceCtorEq] at hc
  · cases hc; exact ⟨h.1, fun L hl => by simp [ASpec.toF] at hl⟩
  · rename_i sp hd
    split at hc
    · rename_i hu
      cases hc
      refine ⟨h.1, fun L hl => ?_⟩
      simp only [Option.some.injEq] at hl
      subst hl
      obtain ⟨h1, h2, h3⟩ := h.2 sp hs
      simp only [beq_iff_eq] at hu
      refine ⟨h1, ?_, fun q hq i hi => ?_⟩
      · show (sp.n.W (entryEnv (M := mach) s)).toNat % hd.u = 0
        rw [← Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hu), h2, Nat.zero_mod]
      · obtain ⟨a, ha, b, rfl⟩ := mem_zipWith' hq
        exact h3 a ha i hi
    · cases hc

theorem combine_obs {S : ASpec} {H : Option AHint} {F : AFull} (hc : combine S H = some F) (o : Obs) :
    ObsEq o F = ObsEq o S.toF := by
  unfold combine at hc
  cases hs : S.loop <;> cases H <;> simp only [hs, reduceCtorEq] at hc
  · cases hc; rfl
  · split at hc
    · cases hc; rfl
    · cases hc

def checkWithA (dec : Path → Tm → Option Bool) (cL : Code) (DL : Dom) (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (X : Cert) (S : ASpec) (H : Option AHint) : Bool :=
  match combine S H with
  | some F => checkWithF dec cL DL eL cR DR eR X F
  | none => false

def checkA (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert)
    (S : ASpec) (H : Option AHint) : Bool :=
  checkWithA (decArithWith (refutesT X.table X.search)) cL DL eL cR DR eR X S H

def checkAV (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert)
    (S : ASpec) (H : Option AHint) : Bool :=
  checkWithA (decArithWith (refutesV X.table)) cL DL eL cR DR eR X S H

theorem checkWithA_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert} {S : ASpec} {H : Option AHint}
    (h : checkWithA dec cL DL eL cR DR eR X S H = true) :
    ApproxEquiv cL DL eL cR DR eR (Rel.Pre X) (obsOf X) S := by
  unfold checkWithA at h
  split at h
  · rename_i F hF
    intro s sL sR ⟨hpc, hent, hpre, hS⟩ hrL hrR
    rw [← combine_obs hF]
    exact checkWithF_sound hdec h s sL sR ⟨hpc, hent, hpre, combine_pre hF hS⟩ hrL hrR
  · cases h

/-- **Soundness**: an accepted certificate proves error-bounded equivalence. -/
theorem checkA_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert} {S : ASpec}
    {H : Option AHint} (h : checkA cL DL eL cR DR eR X S H = true) :
    ApproxEquiv cL DL eL cR DR eR (Rel.Pre X) (obsOf X) S :=
  checkWithA_sound (decArithWith_sound (refutesT_sound X.table X.search)) h

theorem checkAV_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert} {S : ASpec}
    {H : Option AHint} (h : checkAV cL DL eL cR DR eR X S H = true) (ht : TableOk X.table) :
    ApproxEquiv cL DL eL cR DR eR (Rel.Pre X) (obsOf X) S :=
  checkWithA_sound (decArithWith_sound (refutesV_sound ht)) h

end NoCompiler.ISA.AArch64.Rel.Approx
