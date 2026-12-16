import NoCompiler.Rel.Approx.Mem
import NoCompiler.Rel.Approx.Lip
import NoCompiler.Rel.Approx.Factor
import NoCompiler.Rel.Checker.Gen.Sound

/-!
# The approximate checker and the loop invariant (ISA-free)

The relational checker's approximate return and cut checks (`approxCut`, `outOk`, `memOk`, …),
the loop's invariant (`LInv`, `MInv`) and its preservation at each arrival at the cut
(`loop_preserve`), on the checker's terms. What they need of an ISA: how its symbolic step reads
a 32-bit lane of a word (`Lanes`), and that its uninterpreted functions are the IEEE operations,
binary32 results zero-extended (`UfSpec`); these are the class `Lanes`'s fields. The AArch64 statement, the return check and the
soundness of the whole check are in `ISA/AArch64/Rel/Approx.lean`.
-/
namespace NoCompiler.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.FP Arm64

/-- What the checker needs of an ISA: its checker instance (`isa`: the stack pointer of the zone
    outside which memory is compared) and how its symbolic step reads bits `32·k … 32·k+31` of a
    word term (`half`; AArch64: `cutT 32`). -/
class Lanes where
  {Img : Type}
  {DomT : Type}
  isa : Isa Img DomT
  half : Tm → Nat → Tm
  half_bit : ∀ (ρ : Env) (t : Tm) (k b : Nat), b < 64 →
    ((half t k).W ρ).getLsbD b = (decide (b < 32) && (t.W ρ).getLsbD (b + 32 * k))

/-- The binary32 operations' results are zero-extended (the high 32 bits 0). -/
def Zext32 (u : Nat → Word → Word → Word → Word) : Prop :=
  ∀ k a b c, (k / 16) % 2 = 0 → (k % 16 = 1 ∨ k % 16 = 2 ∨ k % 16 = 3) → (u k a b c).toNat < 2 ^ 32

/-- What the checker needs of the uninterpreted functions. -/
def UfSpec (u : Nat → Word → Word → Word → Word) : Prop := UfOk u ∧ Zext32 u ∧ UfOk1 u

section
variable [Lanes]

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
  arrs : List (Tm × Range × Tm × Tm) := []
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
  /-- Their constant parts (an update with a factor below 1 keeps them: `lanesStep`). -/
  m0 : Rat := 0
  d0 : Rat := 0
  /-- A map loop (`AFull.aout`): the left and right pointers into the output array at the cut. -/
  po : Option (Tm × Tm) := none
  /-- The trip count need not be a multiple of `u`: the last `n mod u` elements are left to a
      remainder (another cut, or the last segment), which stores fewer than `u` (`lastOk`). -/
  rem : Bool := false
  /-- A remainder after the lanes are merged (`faddp`): with fewer than `uX` elements left, each
      side's lanes but the first are `+0`, and the bounds have `mX`, `dX` more (the merge's
      rounding, once). `0`: none. -/
  uX : Nat := 0
  mX : Rat := 0
  dX : Rat := 0

/-- What the specification (`ASpec`) and the checker's form (`AFull`) share: the precision,
    the inputs, the outputs and how far apart they may be. -/
structure AOut where
  dbl : Bool
  /-- Inputs: a term over the entry state (`var r`: register `r`, `var (vS j 0)`: the low lane
      of vector register `j`, loads from `mvar 0`) and its range. -/
  rng : List (Tm × Range)
  /-- Addresses of the outputs, over the entry registers. -/
  outs : List Tm
  eps : Rat
  /-- Vector register lanes that are outputs: `(j, i)`, lane `i` of `vj` at the precision's
      size (64 or 32 bits); `(0, 0)` is `d0` (`s0`), a C function's `double` (`float`) result,
      `(0, 1)` the second lane of a returned `float64x2_t`. -/
  vouts : List (Nat × Nat) := []
  /-- The relative part of the default tolerance: outputs within `eps + rel · |left|`. -/
  rel : Rat := 0
  /-- Per-output tolerances `(abs, rel)` overriding the default (`outs`, `vouts`). -/
  tols : List (Tm × Rat × Rat) := []
  vtols : List ((Nat × Nat) × Rat × Rat) := []
  /-- Inputs the two sides read differently (`(a, b, δ)`: `|a − b| ≤ δ`, e.g. a function's
      argument and a perturbed one, the left reading `a`, the right `b`); used without a loop
      (`tolLip`). -/
  prox : List (Tm × Tm × Rat) := []

/-- A memory output's tolerance. -/
def AOut.tolM (S : AOut) (A : Tm) : Tol :=
  match S.tols.find? (·.1 == A) with
  | some q => ⟨q.2.1, q.2.2⟩
  | none => ⟨S.eps, S.rel⟩

/-- A register output's tolerance. -/
def AOut.tolV (S : AOut) (q : Nat × Nat) : Tol :=
  match S.vtols.find? (·.1 == q) with
  | some p => ⟨p.2.1, p.2.2⟩
  | none => ⟨S.eps, S.rel⟩

/-- An output's width in bytes. -/
def AOut.w (S : AOut) : Nat := if S.dbl then 8 else 4

/-- An output lane's size in bits. -/
def AOut.e (S : AOut) : Nat := if S.dbl then 64 else 32

/-- The checker's form: the specification (`ASpec`) with the loop's hints (`AHint`) filled in
    (`combine`). -/
structure AFull extends AOut where
  loop : Option ALoop := none
  /-- An output array (map loops): its base and its number of elements, over the entry
      registers; each element finite and within `eps` of the other side's. -/
  aout : Option (Tm × Tm) := none

/-- An output's width in bytes. -/
abbrev AFull.w (S : AFull) : Nat := S.toAOut.w

/-- An output lane's size in bits. -/
abbrev AFull.e (S : AFull) : Nat := S.toAOut.e

/-- A loop's precondition, on the entry valuation: the trip count at most `N` and a multiple of
    `u`, each array's elements finite and bounded (in the entry memory, `m 0`). -/
def ALoop.PreE (L : ALoop) (dbl : Bool) (w : Nat) (ρ0 : Env) : Prop :=
  (L.n.W ρ0).toNat ≤ L.N ∧ (L.rem = false → (L.n.W ρ0).toNat % L.u = 0) ∧
    ∀ q ∈ L.arrs, ∀ i, i < (L.n.W ρ0).toNat →
      finAt dbl w (ρ0.m 0) (q.1.W ρ0 + BitVec.ofNat 64 (w * i)) q.2.1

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
        Gen.inZone Lanes.isa z p.1 p.2 || S.outs.any (fun A => inside A S.w p.1 p.2) ||
          wordEq eq ML MR p.1 p.2 ||
          (List.range p.2).all fun i => eq (byteAt ML p.1 i) (byteAt MR p.1 i))

theorem memEqX_sound (ρ : Env) {eq : Tm → Tm → Bool} (heq : ∀ a b, eq a b = true → a.W ρ = b.W ρ)
    {z : Nat} {S : AFull} {ML MR : Tm} (h : memEqX eq z S ML MR = true) (x : Word)
    (hz : ¬ (zoneRegion (ρ.w Lanes.isa.sp) z).mem x) (ho : ∀ A ∈ S.outs, S.w ≤ (x - A.W ρ).toNat) :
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
      · exact absurd (Gen.inZone_sound Lanes.isa ρ hzn hlt) hz
      · have hw8 : S.w ≤ 8 := by unfold AFull.w AOut.w; split <;> omega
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
    reads (`Lanes.half`; AArch64: `rdL`'s `cutT`). -/
def accT (q : Nat × Nat) : Tm := if q.2 = 0 then .var q.1 else Lanes.half (.var q.1) (q.2 - 1)

/-- An accumulator lane's term with its variable's word `t` (`accT` under the binding). -/
def accTOf (q : Nat × Nat) (t : Tm) : Tm := if q.2 = 0 then t else Lanes.half t (q.2 - 1)

/-- A binary32 term with each operand `var v` (`v ∈ vs`, a word of lanes) read as its low lane
    (`half (var v) 0`, the same binary32 value: `lane0_view`), as the accumulator's leaf. -/
def lane0 (vs : List Nat) : Tm → Tm
  | .var v => if vs.contains v then Lanes.half (.var v) 0 else .var v
  | .uf k a b c => if sp32 k then .uf k (lane0 vs a) (lane0 vs b) (lane0 vs c) else .uf k a b c
  | t => t

theorem lane0_view {ρ : Env} (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (vs : List Nat) (t : Tm) :
    view false ((lane0 vs t).W ρ) = view false (t.W ρ) := by
  fun_induction lane0 vs t with
  | case1 v hv =>
    show ((Lanes.half (.var v) 0).W ρ).truncate 32 = ((Tm.var v).W ρ).truncate 32
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
    rw [Lanes.half_bit _ _ _ _ (by omega)]
    simp [hb]
  | case2 v hv => rfl
  | case3 k a b c hk ea eb ec =>
    show view false (ρ.u k ((lane0 vs a).W ρ) ((lane0 vs b).W ρ) ((lane0 vs c).W ρ)) =
      view false (ρ.u k (a.W ρ) (b.W ρ) (c.W ρ))
    simp only [sp32, Bool.or_eq_true] at hk
    rcases hk with ((((hop | hn) | ha) | hd) | hs) | hm
    · split at hop
      · rename_i d op hk'
        have hd : d = false := by simpa using hop
        subst hd
        rw [hu hk', hu hk', ea, eb, ec]
      · cases hop
    · rw [(hu1 false _ _ _).1 hn, (hu1 false _ _ _).1 hn, ea]
    · rw [(hu1 false _ _ _).2.1 ha, (hu1 false _ _ _).2.1 ha, ea]
    · rw [(hu1 false _ _ _).2.2.1 hd, (hu1 false _ _ _).2.2.1 hd, ea, eb]
    · rw [(hu1 false _ _ _).2.2.2.1 hs, (hu1 false _ _ _).2.2.2.1 hs, ea]
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hm
      rw [(hu1 false _ _ _).2.2.2.2.2 p hp, (hu1 false _ _ _).2.2.2.2.2 p hp, ea, eb]
  | case4 k a b c hk => rfl
  | case5 t h1 h2 => rfl

/-- The accumulators' words read as their low lanes (binary32 lanes, `lane0`). -/
def ALoop.l0 (L : ALoop) (dbl : Bool) (t : Tm) : Tm :=
  if dbl then t else lane0 ((L.as ++ L.bs).filterMap fun q => if q.2 = 1 then some q.1 else none) t

theorem ALoop.l0_valW {ρ : Env} (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (L : ALoop) (dbl : Bool) (t : Tm) :
    valW dbl ((L.l0 dbl t).W ρ) = valW dbl (t.W ρ) := by
  unfold ALoop.l0
  cases dbl
  · show fpVal _ (view false ((lane0 _ t).W ρ)) = fpVal _ (view false _)
    rw [lane0_view hu hu1]
  · rfl

/-- A binary32 operation's result (zero-extended, `Zext32`). -/
def small32 : Tm → Bool
  | .uf k _ _ _ => (k / 16) % 2 == 0 && (k % 16 == 1 || k % 16 == 2 || k % 16 == 3)
  | _ => false

/-- A lane of one binary32 result (zero-extended), or of `0`. -/
def wordLane (q : Nat × Nat) (t : Tm) : Option Tm :=
  if small32 t then (if q.2 = 1 then some t else if q.2 = 2 then some (.lit 0) else none)
  else if t == .lit 0 then some (.lit 0) else none

/-- An accumulator's next value, from what the cut binds its variable to: the word, or a lane of
    a half `atCut` put together from two binary32 lanes (`joinHalf`). -/
def newT (dbl : Bool) (θ : Nat → Option Tm) (q : Nat × Nat) : Option Tm :=
  if q.2 = 0 then θ q.1 else
  if dbl then none else
  match θ q.1 with
  | some (.rop .or x (.sh .slli y 32)) =>
    if q.2 = 1 then some x else if q.2 = 2 && small32 x then some y else none
  -- one binary32 result (zero-extended: a merge, `faddp`, or a scalar remainder's update)
  | some t => wordLane q t
  | none => none

/-- The constant parts, nonnegative. -/
def ALoop.M0 (L : ALoop) : Rat := maxR 0 L.m0
def ALoop.D0 (L : ALoop) : Rat := maxR 0 L.d0
def ALoop.MX (L : ALoop) : Rat := maxR 0 L.mX
def ALoop.DX (L : ALoop) : Rat := maxR 0 L.dX

/-- The merge's extra bound with `c` elements left. -/
def ALoop.ext (L : ALoop) (c : Nat) (x : Rat) : Rat := if c < L.uX then x else 0

/-- Each side's lanes but the first (`+0` after the merge). -/
def ALoop.zl (L : ALoop) : List (Nat × Nat) := L.as.drop 1 ++ L.bs.drop 1

theorem ALoop.M0_nonneg (L : ALoop) : 0 ≤ L.M0 := le_maxR_l _ _
theorem ALoop.D0_nonneg (L : ALoop) : 0 ≤ L.D0 := le_maxR_l _ _
theorem ALoop.MX_nonneg (L : ALoop) : 0 ≤ L.MX := le_maxR_l _ _
theorem ALoop.DX_nonneg (L : ALoop) : 0 ≤ L.DX := le_maxR_l _ _

theorem ALoop.ext_nonneg (L : ALoop) (c : Nat) {x : Rat} (hx : 0 ≤ x) : 0 ≤ L.ext c x := by
  unfold ALoop.ext; split
  · exact hx
  · exact Rat.le_refl

theorem ALoop.ext_le (L : ALoop) (c : Nat) {x : Rat} (hx : 0 ≤ x) : L.ext c x ≤ x := by
  unfold ALoop.ext; split
  · exact Rat.le_refl
  · exact hx

theorem add_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by grind

/-- The leaves of a segment from the loop's cut, with their bounds: the accumulators (at most
    `M0 + N · m`), an iteration's elements, the inputs (kept by the cut, `cutFixed`). -/
def loopRng (S : AFull) (L : ALoop) (C : Cut) : List (Tm × Range) :=
  L.as.map (fun a => (accT a, .sym (L.M0 + L.MX + (L.N : Rat) * L.m))) ++
    L.bs.map (fun b => (accT b, .sym (L.M0 + L.MX + (L.N : Rat) * L.m))) ++
    L.arrs.flatMap (fun q => (List.range L.u).flatMap fun i =>
      [(elemAt S C q.2.2.1 i, q.2.1), (elemAt S C q.2.2.2 i, q.2.1)]) ++ S.rng

/-- The counter is not 0 (an iteration is left). -/
def ALoop.live (L : ALoop) : Tm := .br .bne (.var L.c) (.lit 0)

/-- The remainder `n mod u` (`u` a power of two), as `n - (n & ~(u - 1))`: the code computes the
    vector loop's elements as `n & ~(u - 1)`, so the counters' relations stay linear. -/
def ALoop.remT (L : ALoop) : Tm :=
  .rop .sub L.n (.rop .and L.n (.lit (BitVec.ofNat 64 (2 ^ 64 - L.u))))

/-- The loop one element at a time (a scalar remainder's segments). -/
def ALoop.one (L : ALoop) : ALoop := { L with u := 1, rem := false }

/-- An iteration of `u` elements is left: the counter is not the remainder (without a remainder,
    not 0: `live`). -/
def remLive (dec : Path → Tm → Option Bool) (L : ALoop) (P : Path) : Bool :=
  !L.rem || (decide (L.u < 2 ^ 64) && proves dec P (.br .bgeu (.var L.c) (.lit (BitVec.ofNat 64 L.u))))

/-- Each accumulator's leaf with its next value. -/
def lanesOf (dbl : Bool) (θ : Nat → Option Tm) (as : List (Nat × Nat)) : Option (List (Tm × Tm)) :=
  as.mapM fun q => (newT dbl θ q).map fun t => (accT q, t)

/-- The `j`-th element's address from a pointer. -/
def addrAt (S : AFull) (p : Tm) (j : Nat) : Tm :=
  if j = 0 then p else .rop .add p (.lit (BitVec.ofNat 64 (S.w * j)))

/-- One side's stores in an iteration of a map loop, in program order: `j` stores of `S.w`
    bytes over `.mvar m0`, each with the memory before it. -/
def chain (S : AFull) (m0 : Nat) : Nat → Tm → Option (List (Tm × Tm × Tm))
  | 0, .mvar m => if m = m0 then some [] else none
  | j + 1, .st w M a v => if w = S.w then (chain S m0 j M).map (· ++ [(M, a, v)]) else none
  | _, _ => none

/-- A load inside a stored value, read from the memory before the `l`-th store of its side's
    chain, of an array's element `i ≥ l` (`ptr` the side's pointer): that element of the left
    memory at the cut (`elemAt`; the stores before it are of output elements before `i`, the
    right memory equal to the left there by `MInv`). -/
def fixLd (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (ptr : (Tm × Range × Tm × Tm) → Tm) (ch : List (Tm × Tm × Tm)) (op : LdOp) (m x : Tm) :
    Option Tm :=
  if op == ldOfWidth S.w then
    match (List.range ch.length).find? (fun l => ch[l]?.map (·.1) == some m) with
    | some l =>
      match L.arrs.findSome? (fun q =>
          ((List.range' l (L.u - l)).find? fun i => eqUnder dec 4 P x (addrAt S (ptr q) i)).map
            (q, ·)) with
      | some (q, i) => some (elemAt S C q.2.2.1 i)
      | none => none
    | none => none
  else none

/-- An iteration's stores in a map loop: `u` elements on each side, the `j`-th at the output
    pointer plus `j` elements; the stored values with their loads of the iteration's elements
    read as the left memory's at the cut (`fixLd`: through the side's own earlier stores, and on
    the right through `MInv`), each pair within `ε` (`approxOk`). -/
def storeOk (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (mR : Nat)
    (po : Tm × Tm) (P : Path) (ML MR : Tm) : Bool :=
  match chain S C.mem L.u ML, chain S mR L.u MR with
  | some cl, some cr =>
    (List.range L.u).all fun j =>
      match cl[j]?, cr[j]? with
      | some (_, aL, vL), some (_, aR, vR) =>
        eqUnder dec 4 P aL (addrAt S po.1 j) && eqUnder dec 4 P aR (addrAt S po.2 j) &&
          approxOk (loopRng S L C) S.dbl S.eps (ldRw (fixLd dec S L C P (·.2.2.1) cl) vL)
            (ldRw (fixLd dec S L C P (·.2.2.2) cr) vR)
      | _, _ => false
  | _, _ => false

/-- A map loop's first arrival: the right memory the entry's, the output pointers its base. -/
def memInitOk (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut)
    (θ μ : Nat → Option Tm) (P : Path) : Bool :=
  match S.aout, L.po, C.memRight with
  | none, _, _ => true
  | some p, some po, some mR =>
    μ mR == some (.mvar 0) && eqUnder dec 4 P (substUsing θ μ po.1) p.1 &&
      eqUnder dec 4 P (substUsing θ μ po.2) p.1
  | _, _, _ => false

/-- An iteration's memories: unchanged (a reduction), or `u` elements stored on each side
    (`storeOk`) and the output pointers up by `u` elements (a map loop). -/
def memStepOk (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut)
    (θ μ : Nat → Option Tm) (base : Tm) (P : Path) : Bool :=
  match S.aout, L.po, C.memRight with
  | none, _, _ => base == .mvar C.mem
  | some _, some po, some mR =>
    eqUnder dec 4 P (substUsing θ μ po.1) (.rop .add po.1 (.lit (BitVec.ofNat 64 (S.w * L.u)))) &&
      eqUnder dec 4 P (substUsing θ μ po.2) (.rop .add po.2 (.lit (BitVec.ofNat 64 (S.w * L.u)))) &&
      match μ C.mem, μ mR with
      | some ML, some MR => storeOk dec S L C mR po P ML MR
      | _, _ => false
  | _, _, _ => false

/-- The loop's first arrival at its cut: the counter is the trip count, the pointers the arrays'
    bases, the memory the entry's, the accumulators `+0`. -/
def initOk (dec : Path → Tm → Option Bool) (rng : List (Tm × Range)) (L : ALoop)
    (θ μ : Nat → Option Tm) (base : Tm) (P : Path) : Bool :=
  match θ L.c with
  | some tc =>
    eqUnder dec 4 P tc L.n && base == .mvar 0 &&
      -- each accumulator lane `+0`, or a term an input range says is 0 (`±0` from a constant
      -- pool, `[0, 0]`)
      (L.as ++ L.bs).all (fun a => match θ a.1 with
        | some t => t == .lit 0 || rng.any (fun r => r.1 == accTOf a t && r.2 == ⟨0, 0⟩)
        | none => false) &&
      L.arrs.all fun q =>
        eqUnder dec 4 P (substUsing θ μ q.2.2.1) q.1 && eqUnder dec 4 P (substUsing θ μ q.2.2.2) q.1
  | none => false

/-- The merge's extra bound before an iteration: none when the path proves at least `uX` left. -/
def ALoop.xOld (dec : Path → Tm → Option Bool) (L : ALoop) (P : Path) (x : Rat) : Rat :=
  if L.uX != 0 && decide (L.uX < 2 ^ 64) &&
      proves dec P (.br .bgeu (.var L.c) (.lit (BitVec.ofNat 64 L.uX)))
  then 0 else x

/-- … and after it: when the arrival cut's facts prove fewer than `uX` left. -/
def ALoop.xNew (dec : Path → Tm → Option Bool) (L : ALoop) (C : Cut) (x : Rat) : Rat :=
  if L.uX != 0 && decide (L.uX < 2 ^ 64) &&
      proves dec (factsPath C.facts) (.br .bltu (.var L.c) (.lit (BitVec.ofNat 64 L.uX)))
  then x else 0

/-- After an iteration the lanes `zl` are `+0`, or at least `uX` are left (the arrival cut's
    facts). -/
def ALoop.zlNew (dec : Path → Tm → Option Bool) (L : ALoop) (C : Cut) (dbl : Bool)
    (θ : Nat → Option Tm) : Bool :=
  L.uX == 0 ||
    (decide (L.uX < 2 ^ 64) &&
      proves dec (factsPath C.facts) (.br .bgeu (.var L.c) (.lit (BitVec.ofNat 64 L.uX)))) ||
    L.zl.all (fun q => newT dbl θ q == some (.lit 0))

/-- The lanes `+0` before an iteration: `zl` when the path proves fewer than `uX` left. -/
def ALoop.zOld (dec : Path → Tm → Option Bool) (L : ALoop) (P : Path) : List (Nat × Nat) :=
  if L.uX != 0 && decide (L.uX < 2 ^ 64) &&
      proves dec P (.br .bltu (.var L.c) (.lit (BitVec.ofNat 64 L.uX)))
  then L.zl else []

/-- One side's lanes with all but the first next `+0` (a merge, or a scalar remainder after
    it): the old lanes but those `zs` (`+0`) and the first's next value. -/
def soleOf (dbl : Bool) (θ : Nat → Option Tm) (zs : List (Nat × Nat)) :
    List (Nat × Nat) → Option (List (Nat × Nat) × Tm)
  | a :: rest =>
    match newT dbl θ a with
    | some t =>
      if rest.all (fun q => newT dbl θ q == some (.lit 0)) then
        some ((a :: rest).filter (fun q => !zs.contains q), t)
      else none
    | none => none
  | [] => none

/-- The rest of `t` over the old lanes `os`, its bound, and `t`'s error. -/
def soleB (rng : List (Tm × Range)) (dbl : Bool) (os : List (Nat × Nat)) (t : Tm) :
    Option (List Mono × Rat × Rat) :=
  match restOfL dbl (os.map accT) t, infer rng dbl t with
  | some r, some i =>
    match polyB rng r with
    | some x => some (r, x, i.2)
    | none => none
  | _, _ => none

/-- An iteration whose next lanes are each side's first only (`soleOf`): the first's magnitude
    at most the old lanes' sum's plus the rest's bound and its error, the two sides' rests the
    same. -/
def soleStep (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut)
    (θ : Nat → Option Tm) (P : Path) : Bool :=
  let R := loopRng S L C
  let zs := L.zOld dec P
  let xoM := L.xOld dec P L.MX
  let xnM := L.xNew dec C L.MX
  let mag := fun (K : Nat) (x e : Rat) =>
    decide ((K : Rat) * (L.M0 + xoM) + ((K - 1 : Nat) : Rat) * ((L.N : Rat) * L.m) + (x + e) ≤
      L.M0 + xnM + (L.u : Rat) * L.m)
  match soleOf S.dbl θ zs L.as, soleOf S.dbl θ zs L.bs with
  | some (oA, tA), some (oB, tB) =>
    match soleB R S.dbl oA (L.l0 S.dbl tA), soleB R S.dbl oB (L.l0 S.dbl tB) with
    | some (rA, xA, eA), some (rB, xB, eB) =>
      rA.isPerm rB && mag oA.length xA eA && mag oB.length xB eB &&
        decide (L.D0 + L.xOld dec P L.DX + (eA + eB) ≤ L.D0 + L.xNew dec C L.DX + (L.u : Rat) * L.d)
    | _, _ => false
  | _, _ => false

/-- The lanes' next values as binary32 operands are read (`prep32`: a word of lanes `a | 2^32·b`
    as its low lane `a`, as `mov s2, v1.s[1]` and a scalar `fadd` of `s1` after a `.2s` `fmul`
    leave them). -/
def p32 (dbl : Bool) (l : List (Tm × Tm)) : List (Tm × Tm) := l.map fun p => (p.1, prep32 dbl p.2)

/-- `lanesStep`, or of the lanes' values read as binary32 operands (`p32`; tried second: it also
    drops the low-32-bit mask of an accumulator's lane, `cutT 32 (var a) 0`, that `restOf` matches). -/
def lanesStep32 (rng : List (Tm × Range)) (dbl : Bool) (lA lB : List (Tm × Tm)) :
    Option (Rat × Rat × Rat × Rat) :=
  match lanesStep rng dbl lA lB with
  | some r => some r
  | none => lanesStep rng dbl (p32 dbl lA) (p32 dbl lB)

theorem prep32_valW {ρ : Env} (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (dbl : Bool) (t : Tm) :
    valW dbl ((prep32 dbl t).W ρ) = valW dbl (t.W ρ) := by
  cases dbl
  · show fpVal _ (view false ((strip32 (lanes32 t)).W ρ)) = fpVal _ (view false _)
    rw [strip32_view hu hu1, lanes32_W]
  · rfl

theorem p32_sum {ρ : Env} (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) (dbl : Bool) (l : List (Tm × Tm)) :
    sumV ρ dbl ((p32 dbl l).map (·.2)) = sumV ρ dbl (l.map (·.2)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [p32, List.map_cons, List.map_map] at ih ⊢
    simp only [sumV, List.foldr] at ih ⊢
    rw [ih]; simp only [Function.comp, leafV, prep32_valW hu hu1]

theorem lanesStep32_sound {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} (hr : RangesOk ρ dbl rng)
    (hu : UfOk ρ.u) (hu1 : UfOk1 ρ.u) {lA lB : List (Tm × Tm)} {A gA gB e : Rat}
    (h : lanesStep32 rng dbl lA lB = some (A, gA, gB, e)) :
    0 ≤ A ∧ A ≤ 1 ∧
    (∀ p ∈ lA, ∃ v, valW dbl (p.2.W ρ) = some v ∧ v.abs ≤ A * (leafV ρ dbl p.1).abs + gA) ∧
    (∀ p ∈ lB, ∃ v, valW dbl (p.2.W ρ) = some v ∧ v.abs ≤ A * (leafV ρ dbl p.1).abs + gB) ∧
    (sumV ρ dbl (lA.map (·.2)) - sumV ρ dbl (lB.map (·.2))).abs ≤
      A * (sumV ρ dbl (lA.map (·.1)) - sumV ρ dbl (lB.map (·.1))).abs + e := by
  unfold lanesStep32 at h
  split at h
  · cases h; exact lanesStep_sound hr hu (by assumption)
  obtain ⟨h0, h1, sA, sB, sAB⟩ := lanesStep_sound hr hu h
  have h1s : ∀ l : List (Tm × Tm), (p32 dbl l).map (·.1) = l.map (·.1) := fun l => by
    simp [p32, List.map_map, Function.comp_def]
  refine ⟨h0, h1, fun p hp => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨v, hv, hb⟩ := sA (p.1, prep32 dbl p.2) (List.mem_map.2 ⟨p, hp, rfl⟩)
    rw [prep32_valW hu hu1] at hv; exact ⟨v, hv, hb⟩
  · obtain ⟨v, hv, hb⟩ := sB (p.1, prep32 dbl p.2) (List.mem_map.2 ⟨p, hp, rfl⟩)
    rw [prep32_valW hu hu1] at hv; exact ⟨v, hv, hb⟩
  · rw [← p32_sum hu hu1 dbl lA, ← p32_sum hu hu1 dbl lB, ← h1s lA, ← h1s lB]; exact sAB

/-- One iteration from the cut back to it: the counter down by `u` (from a nonzero value), the
    pointers up by `u` elements, the memory unchanged, each accumulator's magnitude up by at most
    `u · m` and the sums' difference by at most `u · d`: an additive update or one with a factor of
    magnitude at most 1 (`lanesStep_sound`), or the lanes merged (`soleStep`); with a merge's
    extra bounds before and after (`xOld`, `xNew`). -/
def stepOk (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut)
    (θ μ : Nat → Option Tm) (base : Tm) (P : Path) : Bool :=
  let R := loopRng S L C
  match θ L.c with
  | some tc =>
    (proves dec P L.live && remLive dec L P) &&
      eqUnder dec 4 P (.rop .add tc (.lit (BitVec.ofNat 64 L.u))) (.var L.c) &&
      memStepOk dec S L C θ μ base P &&
      (L.arrs.all fun q =>
        eqUnder dec 4 P (substUsing θ μ q.2.2.1)
            (.rop .add q.2.2.1 (.lit (BitVec.ofNat 64 (S.w * L.u)))) &&
          eqUnder dec 4 P (substUsing θ μ q.2.2.2)
            (.rop .add q.2.2.2 (.lit (BitVec.ofNat 64 (S.w * L.u))))) &&
      L.zlNew dec C S.dbl θ &&
      ((match lanesOf S.dbl θ L.as, lanesOf S.dbl θ L.bs with
        | some lA, some lB =>
          match lanesStep32 R S.dbl lA lB with
          | some (A, gA, gB, e) =>
            decide (A * (L.M0 + L.xOld dec P L.MX) + gA ≤ L.M0 + L.xNew dec C L.MX + (L.u : Rat) * L.m) &&
              decide (A * (L.M0 + L.xOld dec P L.MX) + gB ≤ L.M0 + L.xNew dec C L.MX + (L.u : Rat) * L.m) &&
              decide (A * (L.D0 + L.xOld dec P L.DX) + e ≤ L.D0 + L.xNew dec C L.DX + (L.u : Rat) * L.d)
          | none => false
        | _, _ => false) ||
        soleStep dec S L C θ P)
  | none => false

/-- The approximate cut check. -/
def approxCut (dec : Path → Tm → Option Bool) (S : AFull) (C : Cut) (cr : List (Nat × Tm))
    (σL σR : Side) (P : Path) : Bool :=
  match S.loop with
  | some L =>
    (initOk dec S.rng L (pin C cr σL σR) (C.memories σL σR) (C.base σL σR) P &&
        memInitOk dec S L C (pin C cr σL σR) (C.memories σL σR) P) ||
      stepOk dec S L C (pin C cr σL σR) (C.memories σL σR) (C.base σL σR) P ||
      -- with a remainder, a segment of one element (the scalar loop's)
      (L.rem && stepOk dec S L.one C (pin C cr σL σR) (C.memories σL σR) (C.base σL σR) P)
  | none => false

/-- The last iteration's output of a one-lane loop whose update has a factor (`lanesStep`):
    the accumulators' difference (at most `N · d`) and the step's errors within `ε`. -/
def pairFNeed (S : AFull) (L : ALoop) (C : Cut) (tL tR : Tm) : Option Rat :=
  match L.as, L.bs with
  | [a], [b] =>
    match lanesStep (loopRng S L C) S.dbl [(accT a, tL)] [(accT b, tR)] with
    | some (_, _, _, e) => some (L.D0 + L.DX + (L.N : Rat) * L.d + e)
    | none => none
  | _, _ => none

def pairF (S : AFull) (L : ALoop) (C : Cut) (tL tR : Tm) : Bool :=
  match pairFNeed S L C tL tR with
  | some x => decide (x ≤ S.eps)
  | none => false

/-- An output after the loop: the accumulators' sums' difference (at most `N · d`, with a merge's
    `DX`) and the two inferred errors within `ε` (or `pairF`); the lanes `+0` (`zOld`) left out. -/
def pairOut1 (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (tL tR : Tm) : Bool :=
  let R := loopRng S L C
  let zs := L.zOld dec P
  (proves dec P L.live && remLive dec L P) &&
    match restOfL S.dbl ((L.as.filter (fun q => !zs.contains q)).map accT) (L.l0 S.dbl tL),
        restOfL S.dbl ((L.bs.filter (fun q => !zs.contains q)).map accT) (L.l0 S.dbl tR),
        infer R S.dbl (L.l0 S.dbl tL), infer R S.dbl (L.l0 S.dbl tR) with
    | some rL, some rR, some iL, some iR =>
      rL.isPerm rR && decide (L.D0 + L.DX + (L.N : Rat) * L.d + (iL.2 + iR.2) ≤ S.eps)
    | _, _, _, _ => pairF S L C tL tR

/-- An output after the loop as a function of one accumulator lane on each side (the sum divided
    by the count, CMSIS's `arm_mean_f32`): the two lanes within the sums' difference bound of
    each other (`prox`), compared in lockstep (`lipDivDiff`); the lanes `+0` (`zOld`) left out. -/
def pairOutL (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (tL tR : Tm) : Bool :=
  let zs := L.zOld dec P
  (proves dec P L.live && remLive dec L P) &&
    match L.as.filter (fun q => !zs.contains q), L.bs.filter (fun q => !zs.contains q) with
    | [a], [b] =>
      match lipDivDiff (loopRng S L C) [(accT a, accT b, L.D0 + L.DX + (L.N : Rat) * L.d)] S.dbl
          (L.l0 S.dbl tL) (L.l0 S.dbl tR) with
      | some x => decide (x ≤ S.eps)
      | none => false
    | _, _ => false

/-- What `pairOut1` compares with `ε` (a report, not trusted: `outNeed`). -/
def pairNeed1 (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (tL tR : Tm) : Option Rat :=
  let R := loopRng S L C
  let zs := L.zOld dec P
  if proves dec P L.live && remLive dec L P then
    match restOfL S.dbl ((L.as.filter (fun q => !zs.contains q)).map accT) (L.l0 S.dbl tL),
        restOfL S.dbl ((L.bs.filter (fun q => !zs.contains q)).map accT) (L.l0 S.dbl tR),
        infer R S.dbl (L.l0 S.dbl tL), infer R S.dbl (L.l0 S.dbl tR) with
    | some rL, some rR, some iL, some iR =>
      if rL.isPerm rR then some (L.D0 + L.DX + (L.N : Rat) * L.d + (iL.2 + iR.2)) else none
    | _, _, _, _ => pairFNeed S L C tL tR
  else none


/-- An output after the loop dividing a function of the accumulators by a term the same on both
    sides (the sum divided by the count, the lanes merged before the division: CMSIS's
    `arm_mean_f32` vectorized): the numerators within `e` of each other (`pairOut1` with
    `ε := e`, `e` the report's `pairNeed1`), then the division in lockstep (`lipDivDiff`, the
    numerators compared as a whole). -/
def pairOutD (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (tL tR : Tm) : Bool :=
  match divArgs S.dbl (L.l0 S.dbl tL), divArgs S.dbl (L.l0 S.dbl tR) with
  | some (_, nL, _, _), some (_, nR, _, _) =>
    match pairNeed1 dec S L C P nL nR with
    | some e =>
      pairOut1 dec { S with eps := e } L C P nL nR &&
        match lipDivDiff (loopRng S L C) [(nL, nR, e)] S.dbl (L.l0 S.dbl tL) (L.l0 S.dbl tR) true with
        | some x => decide (x ≤ S.eps)
        | none => false
    | none => false
  | _, _ => false

/-- `pairOut1`, `pairOutL` or `pairOutD`, of the outputs or of them read as binary32 operands
    (`prep32`). -/
def pairOutW (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (tL tR : Tm) : Bool :=
  (pairOut1 dec S L C P tL tR || pairOutL dec S L C P tL tR || pairOutD dec S L C P tL tR) ||
    (pairOut1 dec S L C P (prep32 S.dbl tL) (prep32 S.dbl tR) ||
      pairOutL dec S L C P (prep32 S.dbl tL) (prep32 S.dbl tR) ||
      pairOutD dec S L C P (prep32 S.dbl tL) (prep32 S.dbl tR))

/-- `pairOutW`, or with a remainder, its last element alone. -/
def pairOut (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (tL tR : Tm) : Bool :=
  pairOutW dec S L C P tL tR || (L.rem && pairOutW dec S L.one C P tL tR)

/-- What `pairOutL` compares with `ε` (a report). -/
def pairNeedL (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (tL tR : Tm) : Option Rat :=
  let zs := L.zOld dec P
  if proves dec P L.live && remLive dec L P then
    match L.as.filter (fun q => !zs.contains q), L.bs.filter (fun q => !zs.contains q) with
    | [a], [b] =>
      lipDivDiff (loopRng S L C) [(accT a, accT b, L.D0 + L.DX + (L.N : Rat) * L.d)] S.dbl
        (L.l0 S.dbl tL) (L.l0 S.dbl tR)
    | _, _ => none
  else none

/-- What `pairOutD` compares with `ε` (a report). -/
def pairNeedD (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (tL tR : Tm) : Option Rat :=
  match divArgs S.dbl (L.l0 S.dbl tL), divArgs S.dbl (L.l0 S.dbl tR) with
  | some (_, nL, _, _), some (_, nR, _, _) =>
    (pairNeed1 dec S L C P nL nR).bind fun e =>
      lipDivDiff (loopRng S L C) [(nL, nR, e)] S.dbl (L.l0 S.dbl tL) (L.l0 S.dbl tR) true
  | _, _ => none

/-- What `pairOut` compares with `ε`. -/
def pairNeed (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (tL tR : Tm) : Option Rat :=
  let one := fun (L : ALoop) (a b : Tm) =>
    minO (minO (pairNeed1 dec S L C P a b) (pairNeedL dec S L C P a b)) (pairNeedD dec S L C P a b)
  let w := fun (L : ALoop) => minO (one L tL tR) (one L (prep32 S.dbl tL) (prep32 S.dbl tR))
  minO (w L) (if L.rem then w L.one else none)

/-- The least `ε` `outOk` accepts for an output (a report, not trusted). -/
def outNeed (dec : Path → Tm → Option Bool) (X : Cert) (S : AFull) (P : Path) (tL tR : Tm) :
    Option Rat :=
  minO (minO (inferDiff S.rng S.dbl tL tR) (if X.cuts.isEmpty then lipDiff S.rng S.prox S.dbl tL tR else none))
    (match S.loop, X.cuts with
     | some L, C :: _ => pairNeed dec S L C P tL tR
     | _, _ => none)

/-- An output: within its tolerance from the inputs' ranges, or after the loop (within `ε`, at
    most the tolerance's absolute part). -/
def outOk (dec : Path → Tm → Option Bool) (X : Cert) (S : AFull) (P : Path) (t : Tol) (tL tR : Tm) :
    Bool :=
  tolOk S.rng S.dbl t tL tR || (X.cuts.isEmpty && tolLip S.rng S.prox S.dbl t tL tR) ||
    (decide (0 ≤ t.rel) && decide (S.eps ≤ t.abs)) &&
      match S.loop, X.cuts with
      | some L, C :: _ => pairOut dec S L C P tL tR
      | _, _ => false

/-- A map loop's last iteration: `u` elements left, stored on each side (`storeOk`). -/
def lastOk (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (ML MR : Tm) : Bool :=
  match S.aout, L.po, C.memRight with
  | some _, some po, some mR =>
    proves dec P L.live &&
      (List.range' 1 L.u).any fun k =>
        (decide (k < 2 ^ 64) && proves dec P (.br .beq (.var L.c) (.lit (BitVec.ofNat 64 k)))) &&
          storeOk dec S { L with u := k } C mR po P ML MR
  | _, _, _ => false

/-- The final memories: equal but for the stack zone and the outputs (with an output array, on a
    path where it has no element), or a map loop's last iteration. -/
def memOk (dec : Path → Tm → Option Bool) (X : Cert) (S : AFull) (P : Path) (ML MR : Tm) : Bool :=
  (memEqX (eqUnder dec 4 P) X.zone S ML MR &&
      match S.aout with
      | none => true
      | some p => proves dec P (.br .beq p.2 (.lit 0))) ||
    match S.loop, X.cuts with
    | some L, C :: _ => lastOk dec S L C P ML MR
    | _, _ => false

/-- The inputs in the checker's canonical form (the terms the symbolic states hold). -/
def AFull.normed (S : AFull) : AFull :=
  { S with rng := S.rng.map fun p => (norm p.1, p.2),
           prox := S.prox.map fun p => (norm p.1, norm p.2.1, p.2.2) }

theorem AFull.normed_prox {ρ : Env} {S : AFull} (h : ProxOk ρ S.dbl S.prox) :
    ProxOk ρ S.dbl S.normed.prox := by
  intro p hp
  simp only [AFull.normed, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨v, w, hv, hw, hb⟩ := h q hq
  exact ⟨v, w, by rw [norm_W]; exact hv, by rw [norm_W]; exact hw, hb⟩

theorem AFull.normed_ok {ρ : Env} {S : AFull} (h : RangesOk ρ S.dbl S.rng) : RangesOk ρ S.dbl S.normed.rng := by
  intro p hp
  simp only [AFull.normed, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨v, hv, hb⟩ := h q hq
  exact ⟨v, by rw [norm_W]; exact hv, hb⟩

/-- A reduction has one memory at the cut; a map loop one per side (the right one replaced at
    each arrival), as many elements as the trip count, one per iteration. -/
def mapStatic (S : AFull) (L : ALoop) (C : Cut) : Bool :=
  match S.aout with
  | none => C.memRight.isNone
  | some p =>
    match L.po, C.memRight with
    | some po, some mR =>
      p.2 == L.n && regOnly p.1 && mR != C.mem && mR != 0 && !C.keepMemR &&
        noHv po.1 && noHv po.2 && decide (S.w * L.N < 2 ^ 64)
    | _, _ => false

/-- What the loop's invariant needs of its cut: the loop's variables below 64 (so they are 0 at
    the entry, where the invariant holds with no iteration counted), one memory other than the
    entry's, replaced at each arrival (`mapStatic`). -/
def loopStatic (S : AFull) (L : ALoop) (C : Cut) : Bool :=
  C.wf && C.mem != 0 && mapStatic S L C && !C.keepMemL &&
    ((L.c, 0) :: (L.as ++ L.bs)).all (fun v => decide (32 ≤ v.1 ∧ v.1 < 64 ∧ v.2 ≤ 2 ∧
      (v.2 = 0 ∨ S.dbl = false))) && decide (0 ≤ L.m) &&
    decide (0 ≤ L.d) && decide (0 < L.u) && regOnly L.n && L.arrs.all (fun q => regOnly q.1) &&
    L.arrs.all (fun q => noHv q.2.2.1 && noHv q.2.2.2)

theorem loopStatic_normed (S : AFull) (L : ALoop) (C : Cut) :
    loopStatic S.normed L C = loopStatic S L C := by
  obtain ⟨⟨dbl, rng, outs, eps, vouts, rel, tols, vtols⟩, loop, aout⟩ := S
  cases rng <;> rfl

/-- Straight-line code (no cuts), or one loop (`ALoop`) with its cuts: one, or more with the same
    memories (a vector loop and its scalar remainder), whose invariants are then the same. -/
def cutsOk (X : Cert) (S : AFull) : Bool :=
  match S.loop, X.cuts with
  | none, [] => true
  | some L, C0 :: Cs => (C0 :: Cs).all fun C =>
    loopStatic S L C && C.mem == C0.mem && C.memRight == C0.memRight &&
      S.normed.rng.all (fun p => cutFixed C.vars p.1)
  | _, _ => false

/-! ## Soundness -/

theorem ld_out_W (ρ : Env) (S : AFull) (Mt A : Tm) :
    (nf (.ld (ldOfWidth S.w) Mt A)).W ρ = BitVec.ofNat 64 (readLE (Mt.M ρ) (A.W ρ) S.w) := by
  rw [nf_W]
  exact ld_width_W ρ Mt A (by unfold AFull.w AOut.w; split <;> rfl)

/-! ### The loop's invariant -/

/-- The counter against the remainder `r = n mod u`: while elements are left, `r ≤ c` and
    `u ∣ c - r`; without a remainder, `r = 0`. -/
def ALoop.ModR (L : ALoop) (env : Env) : Prop :=
  L.rem = false → ((env.w L.c).toNat ≠ 0 → (L.n.W env).toNat % L.u ≤ (env.w L.c).toNat ∧
      ((env.w L.c).toNat - (L.n.W env).toNat % L.u) % L.u = 0) ∧
    (L.n.W env).toNat % L.u = 0

/-- At the loop's cut, with `c` elements left (`k = N - c` counted): each accumulator finite
    with magnitude at most `k · m`, the sums' difference at most `k · d`; the `c` elements left of
    each array finite and bounded. -/
def LInv (S : AFull) (L : ALoop) (C : Cut) (env : Env) : Prop :=
  (env.w L.c).toNat ≤ L.N ∧ L.ModR env ∧
    (∀ a ∈ L.as ++ L.bs, ∃ A, valW S.dbl ((accT a).W env) = some A ∧
      A.abs ≤ L.M0 + L.ext (env.w L.c).toNat L.MX + ((L.N - (env.w L.c).toNat : Nat) : Rat) * L.m ∧
      ((env.w L.c).toNat < L.uX → a ∈ L.zl → A = 0)) ∧
    (sumV env S.dbl (L.as.map accT) - sumV env S.dbl (L.bs.map accT)).abs ≤
      L.D0 + L.ext (env.w L.c).toNat L.DX + ((L.N - (env.w L.c).toNat : Nat) : Rat) * L.d ∧
    ∀ q ∈ L.arrs, ∀ i, i < (env.w L.c).toNat →
      finAt S.dbl S.w (env.m C.mem) (q.2.2.1.W env + BitVec.ofNat 64 (S.w * i)) q.2.1 ∧
      finAt S.dbl S.w (env.m C.mem) (q.2.2.2.W env + BitVec.ofNat 64 (S.w * i)) q.2.1

/-- The elements counted at the cut. -/
def ALoop.done (L : ALoop) (env : Env) : Nat := (L.n.W env).toNat - (env.w L.c).toNat

/-- At the loop's cut, while an element is left: the counter at most the trip count, each
    pointer at element `K = n - c`; a map loop's two memories equal but for the first `K` output
    elements, each of those within `ε` (`ElemOk`). -/
def MInv (S : AFull) (L : ALoop) (C : Cut) (env : Env) : Prop :=
  0 < (env.w L.c).toNat →
    (env.w L.c).toNat ≤ (L.n.W env).toNat ∧
    (∀ q ∈ L.arrs, q.2.2.1.W env = q.1.W env + BitVec.ofNat 64 (S.w * L.done env) ∧
      q.2.2.2.W env = q.1.W env + BitVec.ofNat 64 (S.w * L.done env)) ∧
    ∀ p po mR, S.aout = some p → L.po = some po → C.memRight = some mR →
      po.1.W env = p.1.W env + BitVec.ofNat 64 (S.w * L.done env) ∧
      po.2.W env = p.1.W env + BitVec.ofNat 64 (S.w * L.done env) ∧
      (∀ x, ¬ inArr S.w (L.done env) (p.1.W env) x → env.m C.mem x = env.m mR x) ∧
      ∀ i, i < L.done env →
        ElemOk S.dbl S.w S.eps (env.m C.mem) (env.m mR) (p.1.W env + BitVec.ofNat 64 (S.w * i))

theorem valW_zero (dbl : Bool) : valW dbl 0 = some 0 := by cases dbl <;> rfl

theorem nat_sub_le_rat (N c : Nat) {m : Rat} (hm : 0 ≤ m) : ((N - c : Nat) : Rat) * m ≤ (N : Rat) * m :=
  mul_le_mul_r (by exact_mod_cast Nat.sub_le N c) hm

theorem nat_mul_nonneg (k : Nat) {m : Rat} (hm : 0 ≤ m) : 0 ≤ (k : Rat) * m :=
  Rat.mul_nonneg (by exact_mod_cast Nat.zero_le k) hm

theorem loopStatic_parts {S : AFull} {L : ALoop} {C : Cut} (h : loopStatic S L C = true) :
    C.wf = true ∧ C.mem ≠ 0 ∧ mapStatic S L C = true ∧ C.keepMemL = false ∧
      (32 ≤ L.c ∧ L.c < 64 ∧ 0 ≤ 2 ∧ (True ∨ S.dbl = false)) ∧
      (∀ a ∈ L.as ++ L.bs, 32 ≤ a.1 ∧ a.1 < 64 ∧ a.2 ≤ 2 ∧ (a.2 = 0 ∨ S.dbl = false)) ∧ 0 ≤ L.m ∧
      0 ≤ L.d ∧ 0 < L.u ∧ regOnly L.n = true ∧ (∀ q ∈ L.arrs, regOnly q.1 = true) ∧
      ∀ q ∈ L.arrs, noHv q.2.2.1 = true ∧ noHv q.2.2.2 = true := by
  simp only [loopStatic, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', List.isEmpty_iff, List.all_cons, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hm⟩, hr⟩, hk⟩, ⟨hc, hab⟩⟩, hm0⟩, hd0⟩, hu⟩, hn⟩, harr⟩, hnh⟩ := h
  exact ⟨hwf, hm, hr, hk, hc, hab, hm0, hd0, hu, hn, harr, hnh⟩

theorem mapStatic_parts {S : AFull} {L : ALoop} {C : Cut} (h : mapStatic S L C = true)
    {p : Tm × Tm} (hp : S.aout = some p) :
    ∃ po mR, L.po = some po ∧ C.memRight = some mR ∧ p.2 = L.n ∧ regOnly p.1 = true ∧
      mR ≠ C.mem ∧ mR ≠ 0 ∧ C.keepMemR = false ∧ noHv po.1 = true ∧ noHv po.2 = true ∧
      S.w * L.N < 2 ^ 64 := by
  unfold mapStatic at h
  rw [hp] at h
  rcases hpo : L.po with _ | po <;> rcases hmr : C.memRight with _ | mR <;>
    simp only [hpo, hmr, Bool.false_eq_true] at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨po, mR, rfl, rfl, h1, h2, h4, h5, h6, h7, h8, h9⟩

theorem mapStatic_ne {S : AFull} {L : ALoop} {C : Cut} (h : mapStatic S L C = true) :
    C.memRight ≠ some C.mem ∧ C.memRight ≠ some 0 := by
  cases hp : S.aout with
  | none =>
    unfold mapStatic at h; rw [hp] at h
    have : C.memRight = none := by simpa using h
    rw [this]; simp
  | some p =>
    obtain ⟨po, mR, -, hmr, -, -, h1, h2, -⟩ := mapStatic_parts h hp
    rw [hmr]; simp [h1, h2]

theorem leafV_var (ρ : Env) (dbl : Bool) (v : Nat) : leafV ρ dbl (.var v) = (valW dbl (ρ.w v)).getD 0 := rfl

theorem accTOf_W {ρ ρ' : Env} (q : Nat × Nat) (t : Tm) (h : ρ'.w q.1 = t.W ρ) :
    (accTOf q t).W ρ = (accT q).W ρ' := by
  unfold accTOf accT
  split
  · exact h.symm
  · apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [Lanes.half_bit _ _ _ _ hb, Lanes.half_bit _ _ _ _ hb,
      show (Tm.var q.1).W ρ' = ρ'.w q.1 from rfl, h]

/-- An accumulator's leaf reads only its variable. -/
theorem accT_dep {ρ ρ' : Env} (q : Nat × Nat) (h : ρ'.w q.1 = ρ.w q.1) :
    (accT q).W ρ' = (accT q).W ρ := by
  unfold accT
  split
  · exact h
  · apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [Lanes.half_bit _ _ _ _ hb, Lanes.half_bit _ _ _ _ hb,
      show (Tm.var q.1).W ρ' = ρ'.w q.1 from rfl, show (Tm.var q.1).W ρ = ρ.w q.1 from rfl, h]

theorem accT_zero {ρ : Env} (q : Nat × Nat) (h : ρ.w q.1 = 0) : (accT q).W ρ = 0 := by
  unfold accT
  split
  · exact h
  · apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [Lanes.half_bit _ _ _ _ hb, show (Tm.var q.1).W ρ = ρ.w q.1 from rfl, h]; simp

theorem small32_lt {ρ : Env} {t : Tm} (hz : Zext32 ρ.u) (h : small32 t = true) :
    (t.W ρ).toNat < 2 ^ 32 := by
  cases t with
  | uf k a b c =>
    simp only [small32, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨hd, hk⟩ := h
    exact hz k _ _ _ hd (by rcases hk with (hk | hk) | hk <;> simp [hk])
  | _ => simp [small32] at h

theorem wordLane_spec {ρ ρ' : Env} (hz : Zext32 ρ.u) {q : Nat × Nat} {t t' : Tm}
    (hw : ρ'.w q.1 = t.W ρ) (h0 : ¬ q.2 = 0) (h : wordLane q t = some t') :
    valW false ((accT q).W ρ') = valW false (t'.W ρ) := by
  unfold accT; rw [if_neg h0]
  apply valW_low
  intro b hb
  rw [Lanes.half_bit _ _ _ _ (by omega), show (Tm.var q.1).W ρ' = ρ'.w q.1 from rfl, hw]
  unfold wordLane at h
  split at h
  · rename_i hs
    have hx := small32_lt hz hs
    split at h
    · rename_i h1; cases h; rw [h1]; simp [hb]
    · split at h
      · rename_i h2; cases h
        have : (t.W ρ).getLsbD (b + 32 * (q.2 - 1)) = false := by
          rw [h2, BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
            (Nat.pow_le_pow_right (by decide) (by omega)))]
        rw [this]; simp
      · cases h
  · split at h
    · rename_i h1; cases h
      have : t = .lit 0 := by simpa using h1
      subst this; simp
    · cases h

/-- A next value is the accumulator's leaf at the arrival. -/
theorem newT_spec {θ : Nat → Option Tm} {ρ ρ' : Env} {dbl : Bool} (hu : UfSpec ρ.u)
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
        rw [Lanes.half_bit _ _ _ _ (by omega), show (Tm.var q.1).W ρ' = ρ'.w q.1 from rfl, hw]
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
            have hx := small32_lt hu.2.1 h2.2
            have hz : (x.W ρ).getLsbD (b + 32) = false := by
              rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
                (Nat.pow_le_pow_right (by decide) (by omega)))]
            rw [h2.1]
            simp [hb, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hz]
            try omega
          · cases h
      · exact wordLane_spec hu.2.1 (hθ _ _ (by assumption)) h0 h
      · cases h

theorem sumV_zero' (env : Env) (dbl : Bool) (l : List (Nat × Nat))
    (h : ∀ a ∈ l, valW dbl ((accT a).W env) = some 0) : sumV env dbl (l.map accT) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, sumV, List.foldr] at ih' ⊢
    rw [ih']
    show (valW dbl ((accT a).W env)).getD 0 + 0 = 0
    rw [h a List.mem_cons_self]
    show (0 : Rat) + 0 = 0
    grind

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

theorem LInv_entry {S : AFull} {L : ALoop} {C : Cut} (h : loopStatic S L C = true) {ρ0 : Env}
    (hpre : L.PreE S.dbl S.w ρ0) (hz : ∀ v, 32 ≤ v → v < 64 → ρ0.w v = 0) : LInv S L C ρ0 := by
  obtain ⟨-, -, -, -, hc, hab, hm, hd, -⟩ := loopStatic_parts h
  have z : ∀ v, 32 ≤ v ∧ v < 64 → ρ0.w v = 0 := fun v hv => hz v hv.1 hv.2
  refine ⟨by rw [z _ ⟨hc.1, hc.2.1⟩]; simp, fun hr => ⟨fun h0 => by rw [z _ ⟨hc.1, hc.2.1⟩] at h0; simp at h0, hpre.2.1 hr⟩,
    fun a ha => ⟨0, by rw [accT_zero a (z _ ⟨(hab a ha).1, (hab a ha).2.1⟩)]; exact valW_zero _,
      Rat.le_trans (by decide) (add_nn (add_nn L.M0_nonneg (L.ext_nonneg _ L.MX_nonneg))
        (nat_mul_nonneg _ hm)), fun _ _ => rfl⟩,
    ?_, fun q _ i hi => by rw [z _ ⟨hc.1, hc.2.1⟩] at hi; simp at hi⟩
  rw [sumV_zero _ _ _ (fun a ha => z _ ⟨(hab a (List.mem_append_left _ ha)).1, (hab a (List.mem_append_left _ ha)).2.1⟩),
    sumV_zero _ _ _ (fun a ha => z _ ⟨(hab a (List.mem_append_right _ ha)).1, (hab a (List.mem_append_right _ ha)).2.1⟩)]
  exact Rat.le_trans (show ((0:Rat) - 0).abs ≤ 0 by rw [Rat.sub_self]; decide) (add_nn (add_nn L.D0_nonneg (L.ext_nonneg _ L.DX_nonneg)) (nat_mul_nonneg _ hd))

/-- Two cuts with the same memories have the same invariants. -/
theorem LInv_mem {S : AFull} {L : ALoop} {C C' : Cut} {ρ : Env} (h : C'.mem = C.mem)
    (hI : LInv S L C ρ) : LInv S L C' ρ := by
  unfold LInv at *; rw [h]; exact hI

theorem MInv_mem {S : AFull} {L : ALoop} {C C' : Cut} {ρ : Env} (h : C'.mem = C.mem)
    (h' : C'.memRight = C.memRight) (hJ : MInv S L C ρ) : MInv S L C' ρ := by
  unfold MInv at *; rw [h, h']; exact hJ

/-- The invariant does not read the start registers (`hv`). -/
theorem LInv_h {S : AFull} {L : ALoop} {C : Cut} {ρ : Env} (h' : Bool → Nat → Word)
    (hnr : regOnly L.n = true)
    (hn : ∀ q ∈ L.arrs, noHv q.2.2.1 = true ∧ noHv q.2.2.2 = true) (hI : LInv S L C ρ) :
    LInv S L C { ρ with h := h' } := by
  obtain ⟨h1, h0, h2, h3, h4⟩ := hI
  have en : L.n.W { ρ with h := h' } = L.n.W ρ :=
    regOnly_W (ρ := { ρ with h := h' }) (ρ' := ρ) (fun _ _ => rfl) _ hnr
  refine ⟨h1, by unfold ALoop.ModR; rw [en]; exact h0, fun a ha => by rw [accT_dep (ρ' := { ρ with h := h' }) (ρ := ρ) a rfl]; exact h2 a ha, ?_, fun q hq i hi => ?_⟩
  · rw [sumV_vars ρ { ρ with h := h' } S.dbl L.as (fun _ _ => rfl),
      sumV_vars ρ { ρ with h := h' } S.dbl L.bs (fun _ _ => rfl)]; exact h3
  have e1 : q.2.2.1.W { ρ with h := h' } = q.2.2.1.W ρ := by
    unfold Tm.W; rw [noHv_eval _ _ (hn q hq).1]
  have e2 : q.2.2.2.W { ρ with h := h' } = q.2.2.2.W ρ := by
    unfold Tm.W; rw [noHv_eval _ _ (hn q hq).2]
  rw [e1, e2]; exact h4 q hq i hi

theorem MInv_entry {S : AFull} {L : ALoop} {C : Cut} (h : loopStatic S L C = true) {ρ0 : Env}
    (hz : ∀ v, 32 ≤ v → v < 64 → ρ0.w v = 0) : MInv S L C ρ0 := by
  obtain ⟨-, -, -, -, hc, -⟩ := loopStatic_parts h
  intro h0
  have : ρ0.w L.c = 0 := hz _ hc.1 hc.2.1
  rw [this] at h0; simp at h0

/-- The map invariant does not read the start registers (`hv`). -/
theorem MInv_h {S : AFull} {L : ALoop} {C : Cut} {ρ : Env} (h' : Bool → Nat → Word)
    (hs : loopStatic S L C = true) (hI : MInv S L C ρ) : MInv S L C { ρ with h := h' } := by
  obtain ⟨-, -, hms, -, -, -, -, -, -, hn, harr, hnh⟩ := loopStatic_parts hs
  have eN : ∀ t, noHv t = true → t.W { ρ with h := h' } = t.W ρ := fun t ht => by
    unfold Tm.W; rw [noHv_eval _ _ ht]
  have eR : ∀ t, regOnly t = true → t.W { ρ with h := h' } = t.W ρ := fun t ht =>
    regOnly_W (ρ := { ρ with h := h' }) (ρ' := ρ) (fun _ _ => rfl) t ht
  have hd : L.done { ρ with h := h' } = L.done ρ := by unfold ALoop.done; rw [eR _ hn]
  intro h0
  obtain ⟨h1, h2, h3⟩ := hI h0
  refine ⟨by rw [eR _ hn]; exact h1, fun q hq => ?_, fun p po mR hp hpo hmr => ?_⟩
  · rw [hd, eN _ (hnh q hq).1, eN _ (hnh q hq).2, eR _ (harr q hq)]; exact h2 q hq
  · obtain ⟨po', mR', hpo', -, -, hp1, -, -, -, hn1, hn2, -⟩ := mapStatic_parts hms hp
    rw [hpo] at hpo'; cases hpo'
    rw [hd, eN _ hn1, eN _ hn2, eR _ hp1]
    exact h3 p po mR hp hpo hmr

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

/-- An iteration of `u` elements left: `r + u ≤ c`. -/
theorem left_ge {L : ALoop} {ρ : Env} (hmod : L.ModR ρ) (hr : L.rem = false) (hu : 0 < L.u)
    (hc : ρ.w L.c ≠ 0) (hne : (ρ.w L.c).toNat ≠ (L.n.W ρ).toNat % L.u) :
    (L.n.W ρ).toNat % L.u + L.u ≤ (ρ.w L.c).toNat := by
  have h0 : (ρ.w L.c).toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by simpa using h0))
  obtain ⟨h1, h2⟩ := (hmod hr).1 h0
  have : 0 < (ρ.w L.c).toNat - (L.n.W ρ).toNat % L.u := by omega
  have := Nat.le_of_dvd this (Nat.dvd_of_mod_eq_zero h2)
  omega

theorem rem_mask (n : Word) {u : Nat} (hu : u = 2 ∨ u = 4 ∨ u = 8) :
    (n - (n &&& BitVec.ofNat 64 (2 ^ 64 - u))).toNat = n.toNat % u := by
  rcases hu with rfl | rfl | rfl
  · exact (NLemma.maskW n _ 1 (by decide) (by decide)).2.1
  · exact (NLemma.maskW n _ 2 (by decide) (by decide)).2.1
  · exact (NLemma.maskW n _ 3 (by decide) (by decide)).2.1

/-- Without a remainder, the counter is not the remainder (0). -/
theorem remLive_sound {L : ALoop} {ρ : Env} (hr : L.rem = false) (hmod : L.ModR ρ)
    (hc : ρ.w L.c ≠ 0) : (ρ.w L.c).toNat ≠ (L.n.W ρ).toNat % L.u := by
  rw [(hmod hr).2]; intro h0; exact hc (BitVec.eq_of_toNat_eq (by simpa using h0))

/-- `remLive` with a remainder: `u` elements are left. -/
theorem remLive_le {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {L : ALoop} {P : Path}
    {ρ : Env} (h : remLive dec L P = true) (hP : P.Holds ρ) (hr : L.rem = true) :
    L.u ≤ (ρ.w L.c).toNat := by
  unfold remLive at h
  simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hu, h⟩ := h
  have := proves_sound hdec h hP
  rw [show Tm.br .bgeu (.var L.c) (.lit (BitVec.ofNat 64 L.u)) =
    NLemma.leT (.lit (BitVec.ofNat 64 L.u)) (.var L.c) from rfl, NLemma.leT_B,
    decide_eq_true_eq] at this
  have e : ((Tm.lit (BitVec.ofNat 64 L.u)).W ρ).toNat = L.u := by
    show (BitVec.ofNat 64 L.u).toNat = L.u
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]
  rw [e] at this
  exact this

theorem geLit_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    {v k : Nat} (hk : k < 2 ^ 64) (h : proves dec P (.br .bgeu (.var v) (.lit (BitVec.ofNat 64 k))) = true)
    (hP : P.Holds ρ) : k ≤ (ρ.w v).toNat := by
  have := proves_sound hdec h hP
  rw [show Tm.br .bgeu (.var v) (.lit (BitVec.ofNat 64 k)) =
    NLemma.leT (.lit (BitVec.ofNat 64 k)) (.var v) from rfl, NLemma.leT_B, decide_eq_true_eq] at this
  have e : ((Tm.lit (BitVec.ofNat 64 k)).W ρ).toNat = k := by
    show (BitVec.ofNat 64 k).toNat = k
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  rw [e] at this
  exact this

theorem ltLit_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    {v k : Nat} (hk : k < 2 ^ 64) (h : proves dec P (.br .bltu (.var v) (.lit (BitVec.ofNat 64 k))) = true)
    (hP : P.Holds ρ) : (ρ.w v).toNat < k := by
  have := proves_sound hdec h hP
  rw [show Tm.br .bltu (.var v) (.lit (BitVec.ofNat 64 k)) =
    NLemma.ltT (.var v) (.lit (BitVec.ofNat 64 k)) from rfl, NLemma.ltT_B, decide_eq_true_eq] at this
  have e : ((Tm.lit (BitVec.ofNat 64 k)).W ρ).toNat = k := by
    show (BitVec.ofNat 64 k).toNat = k
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  rw [e] at this
  exact this

theorem xOld_ge {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {L : ALoop} {P : Path}
    {ρ : Env} (hP : P.Holds ρ) {x : Rat} (hx : 0 ≤ x) :
    L.ext (ρ.w L.c).toNat x ≤ L.xOld dec P x := by
  unfold ALoop.xOld
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := geLit_sound hdec h.1.2 h.2 hP
    unfold ALoop.ext; rw [if_neg (by omega)]; exact Rat.le_refl
  · exact L.ext_le _ hx

theorem xNew_le {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {L : ALoop} {C : Cut}
    {ρ' : Env} (hF : (factsPath C.facts).Holds ρ') {x : Rat} (hx : 0 ≤ x) :
    L.xNew dec C x ≤ L.ext (ρ'.w L.c).toNat x := by
  unfold ALoop.xNew
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := ltLit_sound hdec h.1.2 h.2 hF
    unfold ALoop.ext; rw [if_pos this]; exact Rat.le_refl
  · exact L.ext_nonneg _ hx

theorem zlNew_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {L : ALoop} {C : Cut}
    {dbl : Bool} {θ : Nat → Option Tm} {ρ ρ' : Env} (hu : UfSpec ρ.u)
    (hθ : ∀ v t, θ v = some t → ρ'.w v = t.W ρ) (hF : (factsPath C.facts).Holds ρ')
    (h : L.zlNew dec C dbl θ = true) :
    (ρ'.w L.c).toNat < L.uX → ∀ q ∈ L.zl, valW dbl ((accT q).W ρ') = some 0 := by
  intro hlt q hq
  unfold ALoop.zlNew at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  rcases h with (h0 | ⟨hk, hp⟩) | hall
  · omega
  · have := geLit_sound hdec hk hp hF
    omega
  · rw [newT_spec hu hθ (by simpa using hall q hq)]
    exact valW_zero _

/-- The lanes `zOld` are `+0` before the iteration. -/
theorem zOld_zero {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull} {L : ALoop}
    {C : Cut} {P : Path} {ρ : Env} (hP : P.Holds ρ) (hI : LInv S L C ρ) :
    ∀ q ∈ L.as ++ L.bs, q ∈ L.zOld dec P → valW S.dbl ((accT q).W ρ) = some 0 := by
  intro q hq hz
  unfold ALoop.zOld at hz
  split at hz
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hlt := ltLit_sound hdec h.1.2 h.2 hP
    obtain ⟨A, hA, -, h0⟩ := hI.2.2.1 q hq
    rw [hA, h0 hlt hz]
  · cases hz

theorem soleOf_spec {dbl : Bool} {θ : Nat → Option Tm} {zs : List (Nat × Nat)} :
    ∀ {l : List (Nat × Nat)} {os : List (Nat × Nat)} {t : Tm}, soleOf dbl θ zs l = some (os, t) →
      ∃ a rest, l = a :: rest ∧ newT dbl θ a = some t ∧
        (∀ q ∈ rest, newT dbl θ q = some (.lit 0)) ∧ os = l.filter (fun q => !zs.contains q)
  | [], _, _, h => by simp [soleOf] at h
  | a :: rest, os, t, h => by
    unfold soleOf at h
    dsimp only at h
    cases ha : newT dbl θ a with
    | none => rw [ha] at h; cases h
    | some t' =>
      rw [ha] at h
      dsimp only at h
      split at h
      · rename_i hall
        cases h
        simp only [List.all_eq_true, beq_iff_eq] at hall
        exact ⟨a, rest, rfl, ha, hall, rfl⟩
      · cases h

theorem sumV_filter (ρ : Env) (dbl : Bool) (p : Nat × Nat → Bool) :
    ∀ (l : List (Nat × Nat)), (∀ q ∈ l, p q = false → leafV ρ dbl (accT q) = 0) →
      sumV ρ dbl (l.map accT) = sumV ρ dbl ((l.filter p).map accT)
  | [], _ => rfl
  | a :: l, h => by
    have ih := sumV_filter ρ dbl p l (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, sumV, List.foldr, List.filter_cons] at ih ⊢
    split
    · simp only [List.map_cons, List.foldr]; rw [ih]
    · rename_i hp
      rw [h a List.mem_cons_self (by simpa using hp), ih]
      show 0 + sumV ρ dbl _ = sumV ρ dbl _
      grind

theorem sumV_abs_le (ρ : Env) (dbl : Bool) {B : Rat} (hB : 0 ≤ B) :
    ∀ (l : List (Nat × Nat)), (∀ q ∈ l, (leafV ρ dbl (accT q)).abs ≤ B) →
      (sumV ρ dbl (l.map accT)).abs ≤ (l.length : Rat) * B
  | [], _ => by show (0 : Rat).abs ≤ ((0 : Nat) : Rat) * B; simp
  | a :: l, h => by
    have ih := sumV_abs_le ρ dbl hB l (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have ha := h a List.mem_cons_self
    show (leafV ρ dbl (accT a) + sumV ρ dbl (l.map accT)).abs ≤ ((l.length + 1 : Nat) : Rat) * B
    have := abs_add_le (leafV ρ dbl (accT a)) (sumV ρ dbl (l.map accT))
    rw [show ((l.length + 1 : Nat) : Rat) * B = (l.length : Rat) * B + B by push_cast; grind]
    grind

theorem sumV_new {θ : Nat → Option Tm} {ρ ρ' : Env} {dbl : Bool} (hu : UfSpec ρ.u)
    (hθ : ∀ v t, θ v = some t → ρ'.w v = t.W ρ) {a : Nat × Nat} {rest : List (Nat × Nat)} {t : Tm}
    (ha : newT dbl θ a = some t) (hr : ∀ q ∈ rest, newT dbl θ q = some (.lit 0)) :
    sumV ρ' dbl ((a :: rest).map accT) = leafV ρ dbl t := by
  have z : ∀ (l : List (Nat × Nat)), (∀ q ∈ l, newT dbl θ q = some (.lit 0)) →
      sumV ρ' dbl (l.map accT) = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b l ih =>
      intro hl
      simp only [List.map_cons, sumV, List.foldr] at ih ⊢
      rw [ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
      show (valW dbl ((accT b).W ρ')).getD 0 + 0 = 0
      rw [newT_spec hu hθ (hl b List.mem_cons_self)]
      show (valW dbl 0).getD 0 + 0 = 0
      rw [valW_zero]; show (0 : Rat) + 0 = 0; grind
  simp only [List.map_cons, sumV, List.foldr]
  have := z rest hr
  simp only [sumV] at this
  rw [this]
  show (valW dbl ((accT a).W ρ')).getD 0 + 0 = (valW dbl (t.W ρ)).getD 0
  rw [newT_spec hu hθ ha]; grind

theorem soleB_spec {ρ : Env} {dbl : Bool} {rng : List (Tm × Range)} (hr : RangesOk ρ dbl rng)
    (hu : UfOk ρ.u) {os : List (Nat × Nat)} {t : Tm} {r : List Mono} {x e : Rat}
    (h : soleB rng dbl os t = some (r, x, e)) :
    ∃ v, valW dbl (t.W ρ) = some v ∧
      (v - (sumV ρ dbl (os.map accT) + polyV ρ dbl r)).abs ≤ e ∧ (polyV ρ dbl r).abs ≤ x := by
  unfold soleB at h
  split at h
  · rename_i r' i hr' hi
    split at h
    · rename_i x' hx'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨v, hv, -, he, -⟩ := infer_sound hr hu t hi
      rw [restOfL_sound hr'] at he
      exact ⟨v, hv, he, polyB_sound hr _ hx'⟩
    · cases h
  · cases h

/-- One side of `soleStep`: its lanes' next sum is the old one's plus the rest, within the
    error; each next lane at most the old lanes' count times their bound, plus the rest's bound
    and the error. -/
theorem sole_side {θ : Nat → Option Tm} {ρ ρ' : Env} {dbl : Bool} {rng : List (Tm × Range)}
    (hu : UfSpec ρ.u) (hθ : ∀ v t, θ v = some t → ρ'.w v = t.W ρ) (hr : RangesOk ρ dbl rng)
    {zs l os : List (Nat × Nat)} {t : Tm} {r : List Mono} {x e B : Rat} {f : Tm → Tm}
    (hf : ∀ t, valW dbl ((f t).W ρ) = valW dbl (t.W ρ))
    (hl : soleOf dbl θ zs l = some (os, t)) (hb : soleB rng dbl os (f t) = some (r, x, e))
    (hz : ∀ q ∈ l, zs.contains q = true → leafV ρ dbl (accT q) = 0)
    (hB0 : 0 ≤ B) (hB : ∀ q ∈ l, (leafV ρ dbl (accT q)).abs ≤ B) :
    (sumV ρ' dbl (l.map accT) - (sumV ρ dbl (l.map accT) + polyV ρ dbl r)).abs ≤ e ∧
      ∀ q ∈ l, ∃ V, valW dbl ((accT q).W ρ') = some V ∧ V.abs ≤ (os.length : Rat) * B + (x + e) := by
  obtain ⟨a, rest, hl', ha, hrest, hos⟩ := soleOf_spec hl
  obtain ⟨v, hv, he, hx⟩ := soleB_spec hr hu.1 hb
  rw [hf] at hv
  have hsum : sumV ρ dbl (l.map accT) = sumV ρ dbl (os.map accT) := by
    rw [hos]; exact sumV_filter ρ dbl _ l (fun q hq hp => hz q hq (by simpa using hp))
  have hnew : sumV ρ' dbl (l.map accT) = v := by
    rw [hl', sumV_new hu hθ ha hrest, leafV_of hv]
  have hos' : ∀ q ∈ os, q ∈ l := by
    rw [hos]; intro q hq; exact (List.mem_filter.1 hq).1
  have habs := sumV_abs_le ρ dbl hB0 os (fun q hq => hB q (hos' q hq))
  have hv' : v.abs ≤ (os.length : Rat) * B + (x + e) := by
    have t1 := abs_add_le (v - (sumV ρ dbl (os.map accT) + polyV ρ dbl r))
      (sumV ρ dbl (os.map accT) + polyV ρ dbl r)
    rw [show v - (sumV ρ dbl (os.map accT) + polyV ρ dbl r) +
      (sumV ρ dbl (os.map accT) + polyV ρ dbl r) = v by grind] at t1
    have t2 := abs_add_le (sumV ρ dbl (os.map accT)) (polyV ρ dbl r)
    grind
  have he0 : 0 ≤ e := Rat.le_trans (abs_nonneg' _) he
  have hx0 : 0 ≤ x := Rat.le_trans (abs_nonneg' _) hx
  refine ⟨by rw [hnew, hsum]; exact he, fun q hq => ?_⟩
  rw [hl'] at hq
  by_cases hqa : q = a
  · subst hqa; exact ⟨v, by rw [newT_spec hu hθ ha]; exact hv, hv'⟩
  · have hq' : q ∈ rest := by
      rcases List.mem_cons.1 hq with h | h
      · exact absurd h hqa
      · exact h
    refine ⟨0, by rw [newT_spec hu hθ (hrest q hq')]; exact valW_zero _, ?_⟩
    have hlB : 0 ≤ (os.length : Rat) * B := nat_mul_nonneg _ hB0
    exact Rat.le_trans (by decide : (0 : Rat).abs ≤ 0) (by grind)

theorem len_mul_le (n k N : Nat) (hk : k ≤ N) {m : Rat} (hm : 0 ≤ m) :
    (n : Rat) * ((k : Rat) * m) ≤ (k : Rat) * m + ((n - 1 : Nat) : Rat) * ((N : Rat) * m) := by
  cases n with
  | zero =>
    have := nat_mul_nonneg k hm
    show ((0 : Nat) : Rat) * ((k : Rat) * m) ≤ _
    rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
    have := nat_mul_nonneg (0 - 1) (nat_mul_nonneg N hm)
    grind
  | succ n =>
    rw [show n + 1 - 1 = n by omega]
    have h1 : (k : Rat) * m ≤ (N : Rat) * m :=
      Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hm
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (show (0 : Rat) ≤ n by exact_mod_cast Nat.zero_le n)
    rw [show ((n + 1 : Nat) : Rat) = (n : Rat) + 1 by push_cast; rfl, Rat.add_mul, Rat.one_mul]
    grind

theorem sole_mag {n k N : Nat} (hk : k ≤ N) {M0 eo xo xn en m u V x e : Rat} (hm : 0 ≤ m)
    (heo : eo ≤ xo) (hxn : xn ≤ en)
    (hV : V.abs ≤ (n : Rat) * (M0 + eo + (k : Rat) * m) + (x + e))
    (hc : (n : Rat) * (M0 + xo) + ((n - 1 : Nat) : Rat) * ((N : Rat) * m) + (x + e) ≤
      M0 + xn + u * m) :
    V.abs ≤ M0 + en + ((k : Rat) + u) * m := by
  have l1 := len_mul_le n k N hk hm
  have l2 : (n : Rat) * eo ≤ (n : Rat) * xo :=
    Rat.mul_le_mul_of_nonneg_left heo (show (0 : Rat) ≤ n by exact_mod_cast Nat.zero_le n)
  rw [Rat.mul_add, Rat.mul_add] at hV
  rw [Rat.mul_add] at hc
  rw [Rat.add_mul]
  grind

/-- The leaves' ranges hold at the cut while an iteration is left. -/
theorem loopRng_ok {S : AFull} {L : ALoop} {C : Cut} {ρ : Env} (hI : LInv S L C ρ) (hm : 0 ≤ L.m)
    {k : Nat} (hc0 : k ≤ (ρ.w L.c).toNat) (h0 : RangesOk ρ S.dbl S.rng) :
    RangesOk ρ S.dbl (loopRng S { L with u := k } C) := by
  obtain ⟨-, -, hacc, -, harr⟩ := hI
  intro p hp
  unfold loopRng at hp
  rw [List.mem_append] at hp
  rcases hp with hp | hp
  case inr => exact h0 p hp
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨q, hq, i, hi, rfl | rfl⟩
  · obtain ⟨A, hA, hA', -⟩ := hacc a (List.mem_append_left _ ha)
    exact ⟨A, hA, Range.sym_mem (by
      have := nat_sub_le_rat L.N (ρ.w L.c).toNat hm
      have := L.ext_le (ρ.w L.c).toNat L.MX_nonneg
      show A.abs ≤ L.M0 + L.MX + (L.N : Rat) * L.m; grind)⟩
  · obtain ⟨A, hA, hA', -⟩ := hacc b (List.mem_append_right _ hb)
    exact ⟨A, hA, Range.sym_mem (by
      have := nat_sub_le_rat L.N (ρ.w L.c).toNat hm
      have := L.ext_le (ρ.w L.c).toNat L.MX_nonneg
      show A.abs ≤ L.M0 + L.MX + (L.N : Rat) * L.m; grind)⟩
  · obtain ⟨v, hv, hb⟩ := (harr q hq i (by omega)).1
    exact ⟨v, by show valW S.dbl ((elemAt S C q.2.2.1 i).W ρ) = some v; rw [elemAt_W]; exact hv,
      hb⟩
  · obtain ⟨v, hv, hb⟩ := (harr q hq i (by omega)).2
    exact ⟨v, by show valW S.dbl ((elemAt S C q.2.2.2 i).W ρ) = some v; rw [elemAt_W]; exact hv,
      hb⟩

theorem memories_mem {C : Cut} {σL σR : Side} (hr : C.memRight ≠ some C.mem) (hk : C.keepMemL = false) :
    C.memories σL σR C.mem = some (C.base σL σR) := by
  simp [Cut.memories, hr, hk]

theorem memories_zero {C : Cut} {σL σR : Side} (hr : C.memRight ≠ some 0) (hm : C.mem ≠ 0) :
    C.memories σL σR 0 = none := by
  simp [Cut.memories, hr, Ne.symm hm]

theorem AFull.w_cases (S : AFull) : (S.w = 8 ∧ S.dbl = true) ∨ (S.w = 4 ∧ S.dbl = false) := by
  unfold AFull.w AOut.w; cases S.toAOut.dbl <;> simp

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
theorem lanesOf_spec {θ : Nat → Option Tm} {ρ ρ' : Env} {dbl : Bool} (hu : UfSpec ρ.u)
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

/-- An iteration's stores (`storeOk`): each side's memory with element `K` written, the two values
    finite and within `ε`. -/
theorem chain_len {S : AFull} {m0 : Nat} :
    ∀ (j : Nat) (M : Tm) {ch : List (Tm × Tm × Tm)}, chain S m0 j M = some ch → ch.length = j
  | 0, M, ch, h => by
    cases M <;> simp only [chain, reduceCtorEq] at h
    split at h
    · cases h; rfl
    · cases h
  | j + 1, M, ch, h => by
    cases M <;> simp only [chain, reduceCtorEq] at h
    rename_i w M a v
    split at h
    · cases hc : chain S m0 j M with
      | none => rw [hc] at h; cases h
      | some ch' =>
        rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        simp [chain_len j M hc]
    · cases h

theorem chain_sound {S : AFull} {m0 : Nat} {ρ : Env} {B : Word} {K : Nat} :
    ∀ (j : Nat) (M : Tm) {ch : List (Tm × Tm × Tm)}, chain S m0 j M = some ch →
    (∀ l e, ch[l]? = some e → e.2.1.W ρ = B + BitVec.ofNat 64 (S.w * (K + l))) →
    ch.length = j ∧ M.M ρ = writeN (ρ.m m0) B S.w K (ch.map (·.2.2.W ρ)) ∧
      ∀ l e, ch[l]? = some e → e.1.M ρ = writeN (ρ.m m0) B S.w K ((ch.take l).map (·.2.2.W ρ))
  | 0, M, ch, h, _ => by
    cases M <;> simp only [chain, reduceCtorEq] at h
    split at h
    · rename_i hm; subst hm; cases h
      exact ⟨rfl, rfl, fun l e he => by simp at he⟩
    · cases h
  | j + 1, M, ch, h, ha => by
    cases M <;> simp only [chain, reduceCtorEq] at h
    rename_i w M a v
    split at h
    · rename_i hw; subst hw
      cases hc : chain S m0 j M with
      | none => rw [hc] at h; cases h
      | some ch' =>
        rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        have ha' : ∀ l e, ch'[l]? = some e → e.2.1.W ρ = B + BitVec.ofNat 64 (S.w * (K + l)) :=
          fun l e he => ha l e (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]; exact he)
        obtain ⟨hl, hM, hpre⟩ := chain_sound j M hc ha'
        have hlast := ha ch'.length (M, a, v) (by simp)
        refine ⟨by simp [hl], ?_, ?_⟩
        · show writeLE (M.M ρ) (a.W ρ) (v.W ρ).toNat S.w = _
          rw [List.map_append, List.map_singleton, writeN_snoc, hM, List.length_map, ← hlast]
        · intro l e he
          by_cases hlt : l < ch'.length
          · rw [List.getElem?_append_left hlt] at he
            rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]; exact hpre l e he
          · have hle : ch'.length ≤ l := Nat.le_of_not_lt hlt
            rw [List.getElem?_append_right hle] at he
            have h0 : l - ch'.length = 0 := by
              rcases Nat.lt_or_ge (l - ch'.length) 1 with h | h
              · omega
              · simp [List.getElem?_eq_none (show [(M, a, v)].length ≤ l - ch'.length by simp; omega)] at he
            rw [h0] at he; simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he
            have : l = ch'.length := by omega
            subst this
            rw [List.take_left]; exact hM
    · cases h

theorem elemAt_eval (ρ : Env) (S : AFull) (C : Cut) (p : Tm) (i : Nat) :
    (elemAt S C p i).eval ρ = .w ((elemAt S C p i).W ρ) := by
  unfold elemAt ldAt
  split <;> rw [nf_eval] <;> rfl

theorem addrAt_W (ρ : Env) (S : AFull) (p : Tm) (i : Nat) :
    (addrAt S p i).W ρ = p.W ρ + BitVec.ofNat 64 (S.w * i) := by
  unfold addrAt; split
  · rename_i h; subst h; simp
  · rfl

/-- A load `fixLd` replaces reads what its replacement reads. -/
theorem fixLd_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull} {L : ALoop}
    {C : Cut} {P : Path} {ρ : Env} {ptr : (Tm × Range × Tm × Tm) → Tm} {ch : List (Tm × Tm × Tm)}
    {m0 : Nat} {B : Word} {K n : Nat} (hP : P.Holds ρ) (hw0 : 0 < S.w) (hn : S.w * n ≤ 2 ^ 64)
    (hKn : K + L.u ≤ n) (hlen : ch.length = L.u)
    (hpre : ∀ l e, ch[l]? = some e → e.1.M ρ = writeN (ρ.m m0) B S.w K ((ch.take l).map (·.2.2.W ρ)))
    (hptr : ∀ q ∈ L.arrs, (ptr q).W ρ = q.1.W ρ + BitVec.ofNat 64 (S.w * K) ∧
      q.2.2.1.W ρ = q.1.W ρ + BitVec.ofNat 64 (S.w * K))
    (hdis : ∀ q ∈ L.arrs, disjOk S.w n B (q.1.W ρ))
    (hbase : ∀ q ∈ L.arrs, ∀ i, i < L.u →
      readLE (ρ.m m0) (q.1.W ρ + BitVec.ofNat 64 (S.w * (K + i))) S.w =
        readLE (ρ.m C.mem) (q.1.W ρ + BitVec.ofNat 64 (S.w * (K + i))) S.w) :
    ∀ op m x t, fixLd dec S L C P ptr ch op m x = some t → t.eval ρ = (Tm.ld op m x).eval ρ := by
  intro op m x t h
  unfold fixLd at h
  split at h
  · rename_i hop
    simp only [beq_iff_eq] at hop; subst hop
    split at h
    · rename_i l hl
      have hl' := List.find?_some hl
      have hlr := List.mem_range.1 (List.mem_of_find?_eq_some hl)
      split at h
      · rename_i q i hqi
        cases h
        obtain ⟨q', hq', hfs⟩ := List.exists_of_findSome?_eq_some hqi
        cases hf : (List.range' l (L.u - l)).find? (fun i => eqUnder dec 4 P x (addrAt S (ptr q') i)) with
        | none => rw [hf] at hfs; cases hfs
        | some i' =>
          rw [hf] at hfs; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfs
          obtain ⟨hq1, hi1⟩ := hfs
          subst hq1 hi1
          have hx0 := List.find?_some hf
          have hx := eqUnder_sound hdec 4 P _ _ hx0 hP
          have hir := List.mem_range'_1.1 (List.mem_of_find?_eq_some hf)
          cases he : ch[l]? with
          | none => rw [he] at hl'; cases hl'
          | some e =>
            rw [he] at hl'; simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at hl'
            subst hl'
            rw [elemAt_eval, elemAt_W]
            show V.w _ = V.w (loadVal (ldOfWidth S.w) (e.1.M ρ) (x.W ρ))
            have hwv : (S.w == 2 || S.w == 4 || S.w == 8) = true := by
              unfold AFull.w AOut.w; split <;> rfl
            rw [show loadVal (ldOfWidth S.w) (e.1.M ρ) (x.W ρ) = (Tm.ld (ldOfWidth S.w) e.1 x).W ρ from rfl,
              ld_width_W ρ _ x hwv, hpre l e he, hx, addrAt_W, (hptr q' hq').1, (hptr q' hq').2,
              BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
            have hlt : (ch.take l).length ≤ i' := by simp; omega
            rw [readN hw0 hn (by omega) (hdis q' hq') _ _ K (by simp at hlt ⊢; omega),
              hbase q' hq' i' (by omega)]
      · cases h
    · cases h
  · cases h

/-- The stores of an iteration of a map loop (`storeOk`): `u` elements on each side from the
    `done`-th, each pair within `ε`. -/
theorem storeOk_core {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull}
    {L : ALoop} {C : Cut} {mR : Nat} {po : Tm × Tm} {P : Path} {ρ : Env} {ML MR : Tm}
    {p : Tm × Tm} (hs : loopStatic S L C = true) (hr : RangesOk ρ S.dbl (loopRng S L C))
    (hJ : MInv S L C ρ) (hcu : L.u ≤ (ρ.w L.c).toNat)
    (hu : UfSpec ρ.u) (hP : P.Holds ρ) (hc : ρ.w L.c ≠ 0)
    (hp : S.aout = some p) (hpo : L.po = some po) (hmr : C.memRight = some mR)
    (hdis : ∀ q ∈ L.arrs, disjOk S.w (L.n.W ρ).toNat (p.1.W ρ) (q.1.W ρ))
    (hnN : (L.n.W ρ).toNat ≤ L.N) (h : storeOk dec S L C mR po P ML MR = true) :
    ∃ ps : List (Word × Word), ps.length = L.u ∧
      ML.M ρ = writeN (ρ.m C.mem) (p.1.W ρ) S.w (L.done ρ) (ps.map (·.1)) ∧
      MR.M ρ = writeN (ρ.m mR) (p.1.W ρ) S.w (L.done ρ) (ps.map (·.2)) ∧
      ∀ q ∈ ps, ∃ a b, valW S.dbl q.1 = some a ∧ valW S.dbl q.2 = some b ∧ (a - b).abs ≤ S.eps := by
  obtain ⟨-, -, hms, -, -, -, hm, -, hu0, -⟩ := loopStatic_parts hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwN⟩ := mapStatic_parts hms hp
  have hcpos : 0 < (ρ.w L.c).toNat := by
    have : (ρ.w L.c).toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by simpa using h0))
    omega
  obtain ⟨hcn, hq, hmap⟩ := hJ hcpos
  obtain ⟨hpo1, hpo2, hmeq, -⟩ := hmap p po mR hp hpo hmr
  have eqs (x y : Tm) (h : eqUnder dec 4 P x y = true) := eqUnder_sound hdec 4 P x y h hP
  have hwn : S.w * (L.n.W ρ).toNat ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hnN) hwN)
  have hKu : L.done ρ + L.u ≤ (L.n.W ρ).toNat := by unfold ALoop.done; omega
  have hw0 : 0 < S.w := by unfold AFull.w AOut.w; split <;> decide
  unfold storeOk at h
  split at h
  · rename_i cl cr hcl hcr
    simp only [List.all_eq_true, List.mem_range] at h
    -- the addresses
    have haddr : ∀ (side : Bool) (ch : List (Tm × Tm × Tm)) (ptr : Tm),
        ptr.W ρ = p.1.W ρ + BitVec.ofNat 64 (S.w * L.done ρ) →
        (∀ j, j < L.u → ∀ e, ch[j]? = some e → eqUnder dec 4 P e.2.1 (addrAt S ptr j) = true) →
        ∀ l e, ch[l]? = some e → l < L.u →
          e.2.1.W ρ = p.1.W ρ + BitVec.ofNat 64 (S.w * (L.done ρ + l)) := by
      intro _ ch ptr hptr hch l e he hl
      rw [eqs _ _ (hch l hl e he), addrAt_W, hptr, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    have hlL := chain_len _ _ hcl
    have hlR := chain_len _ _ hcr
    -- the checks at each element
    have hj : ∀ j eL eR, cl[j]? = some eL → cr[j]? = some eR →
        eqUnder dec 4 P eL.2.1 (addrAt S po.1 j) = true ∧ eqUnder dec 4 P eR.2.1 (addrAt S po.2 j) = true ∧
        approxOk (loopRng S L C) S.dbl S.eps (ldRw (fixLd dec S L C P (·.2.2.1) cl) eL.2.2)
          (ldRw (fixLd dec S L C P (·.2.2.2) cr) eR.2.2) = true := by
      intro j eL eR hL hR
      have hjl : j < L.u := by rw [← hlL]; exact (List.getElem?_eq_some_iff.1 hL).1
      have := h j hjl
      rw [hL, hR] at this
      obtain ⟨_, aL, vL⟩ := eL; obtain ⟨_, aR, vR⟩ := eR
      simp only [Bool.and_eq_true] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    have hAL : ∀ l e, cl[l]? = some e → e.2.1.W ρ = p.1.W ρ + BitVec.ofNat 64 (S.w * (L.done ρ + l)) := by
      intro l e he
      have hl : l < L.u := by rw [← hlL]; exact (List.getElem?_eq_some_iff.1 he).1
      obtain ⟨eR, heR⟩ : ∃ eR, cr[l]? = some eR :=
        ⟨_, List.getElem?_eq_getElem (by rw [hlR]; exact hl)⟩
      exact haddr true cl po.1 hpo1 (fun j _ e' he' => by
        have hjl : j < L.u := by rw [← hlL]; exact (List.getElem?_eq_some_iff.1 he').1
        obtain ⟨eR', heR'⟩ : ∃ eR, cr[j]? = some eR :=
          ⟨_, List.getElem?_eq_getElem (by rw [hlR]; exact hjl)⟩
        exact (hj j e' eR' he' heR').1) l e he hl
    have hAR : ∀ l e, cr[l]? = some e → e.2.1.W ρ = p.1.W ρ + BitVec.ofNat 64 (S.w * (L.done ρ + l)) := by
      intro l e he
      have hl : l < L.u := by rw [← hlR]; exact (List.getElem?_eq_some_iff.1 he).1
      exact haddr false cr po.2 hpo2 (fun j _ e' he' => by
        have hjl : j < L.u := by rw [← hlR]; exact (List.getElem?_eq_some_iff.1 he').1
        obtain ⟨eL', heL'⟩ : ∃ eL, cl[j]? = some eL :=
          ⟨_, List.getElem?_eq_getElem (by rw [hlL]; exact hjl)⟩
        exact (hj j eL' e' heL' he').2.1) l e he hl
    obtain ⟨-, hML, hpreL⟩ := chain_sound _ _ hcl hAL
    obtain ⟨-, hMR, hpreR⟩ := chain_sound _ _ hcr hAR
    -- the loads' rewriting keeps the values
    have hfL := fixLd_sound (ptr := (·.2.2.1)) hdec hP hw0 hwn hKu hlL hpreL
      (fun q hqm => ⟨(hq q hqm).1, (hq q hqm).1⟩) hdis (fun _ _ _ _ => rfl)
    have hfR := fixLd_sound (ptr := (·.2.2.2)) hdec hP hw0 hwn hKu hlR hpreR
      (fun q hqm => ⟨(hq q hqm).2, (hq q hqm).1⟩) hdis (fun q hqm i hi =>
        NoCompiler.Machine.readLE_congr fun b hb => (hmeq _ (by
          unfold inArr
          have := disj_off (hdis q hqm) (j := L.done ρ + i) (by omega) hb hwn
          have := Nat.mul_le_mul_left S.w (Nat.le_add_right (L.done ρ) i)
          omega)).symm)
    refine ⟨(cl.zip cr).map (fun e => (e.1.2.2.W ρ, e.2.2.2.W ρ)), by simp [hlL, hlR], ?_, ?_, ?_⟩
    · rw [hML, List.map_map]
      congr 1
      rw [show ((fun x : Word × Word => x.1) ∘ fun e : (Tm × Tm × Tm) × (Tm × Tm × Tm) =>
          (e.1.2.2.W ρ, e.2.2.2.W ρ)) = (fun e => e.2.2.W ρ) ∘ Prod.fst from rfl, ← List.map_map,
        List.map_fst_zip (by omega)]
    · rw [hMR, List.map_map]
      congr 1
      rw [show ((fun x : Word × Word => x.2) ∘ fun e : (Tm × Tm × Tm) × (Tm × Tm × Tm) =>
          (e.1.2.2.W ρ, e.2.2.2.W ρ)) = (fun e => e.2.2.W ρ) ∘ Prod.snd from rfl, ← List.map_map,
        List.map_snd_zip (by omega)]
    · intro q hqm
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hqm
      obtain ⟨j, hjz⟩ := List.mem_iff_getElem?.1 he
      rw [List.getElem?_zip_eq_some] at hjz
      obtain ⟨heL, heR⟩ := hjz
      obtain ⟨-, -, hap⟩ := hj j e.1 e.2 heL heR
      obtain ⟨a, b, ha, hb, hab⟩ := approxOk_sound hr (hu.1) hu.2.2 hap
      rw [ldRw_W ρ _ hfL] at ha
      rw [ldRw_W ρ _ hfR] at hb
      exact ⟨a, b, ha, hb, hab⟩
  · cases h

theorem loopStatic_u {S : AFull} {L : ALoop} {C : Cut} (h : loopStatic S L C = true) {k : Nat}
    (hk : 0 < k) : loopStatic S { L with u := k } C = true := by
  simp only [loopStatic, mapStatic, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, -⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hk⟩, h9⟩, h10⟩, h11⟩

/-- `k ≤ c` elements stored on each side (`storeOk` of `k` elements). -/
theorem storeOk_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull}
    {L : ALoop} {C : Cut} {mR : Nat} {po : Tm × Tm} {P : Path} {ρ : Env} {ML MR : Tm}
    {p : Tm × Tm} (hs : loopStatic S L C = true) (hI : LInv S L C ρ) (hJ : MInv S L C ρ)
    (hu : UfSpec ρ.u) (h0 : RangesOk ρ S.dbl S.rng) (hP : P.Holds ρ) (hc : ρ.w L.c ≠ 0)
    {k : Nat} (hk : 0 < k) (hck : k ≤ (ρ.w L.c).toNat)
    (hp : S.aout = some p) (hpo : L.po = some po) (hmr : C.memRight = some mR)
    (hdis : ∀ q ∈ L.arrs, disjOk S.w (L.n.W ρ).toNat (p.1.W ρ) (q.1.W ρ))
    (hnN : (L.n.W ρ).toNat ≤ L.N) (h : storeOk dec S { L with u := k } C mR po P ML MR = true) :
    ∃ ps : List (Word × Word), ps.length = k ∧
      ML.M ρ = writeN (ρ.m C.mem) (p.1.W ρ) S.w (L.done ρ) (ps.map (·.1)) ∧
      MR.M ρ = writeN (ρ.m mR) (p.1.W ρ) S.w (L.done ρ) (ps.map (·.2)) ∧
      ∀ q ∈ ps, ∃ a b, valW S.dbl q.1 = some a ∧ valW S.dbl q.2 = some b ∧ (a - b).abs ≤ S.eps :=
  storeOk_core (L := { L with u := k }) hdec (loopStatic_u hs hk)
    (loopRng_ok hI (loopStatic_parts hs).2.2.2.2.2.2.1 hck h0) hJ hck hu hP hc hp hpo hmr hdis hnN h

/-- A map loop's last iteration (`lastOk`): the memories equal but for the output array, each of
    its elements within `ε`. -/
theorem lastOk_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull}
    {L : ALoop} {C : Cut} {P : Path} {ρ : Env} {ML MR : Tm} {p : Tm × Tm}
    (hs : loopStatic S L C = true) (hI : LInv S L C ρ) (hJ : MInv S L C ρ) (hu : UfSpec ρ.u)
    (h0 : RangesOk ρ S.dbl S.rng) (hP : P.Holds ρ) (hp : S.aout = some p)
    (hdis : ∀ q ∈ L.arrs, disjOk S.w (L.n.W ρ).toNat (p.1.W ρ) (q.1.W ρ))
    (hnN : (L.n.W ρ).toNat ≤ L.N) (h : lastOk dec S L C P ML MR = true) :
    (∀ x, ¬ inArr S.w (p.2.W ρ).toNat (p.1.W ρ) x → ML.M ρ x = MR.M ρ x) ∧
      ∀ i, i < (p.2.W ρ).toNat →
        ElemOk S.dbl S.w S.eps (ML.M ρ) (MR.M ρ) (p.1.W ρ + BitVec.ofNat 64 (S.w * i)) := by
  obtain ⟨-, -, hms, -⟩ := loopStatic_parts hs
  obtain ⟨po, mR, hpo, hmr, hp2, -, -, -, -, -, -, hwN⟩ := mapStatic_parts hms hp
  simp only [lastOk, hp, hpo, hmr, Bool.and_eq_true, List.any_eq_true, List.mem_range'_1,
    decide_eq_true_eq] at h
  obtain ⟨hlive, k, ⟨hk1, -⟩, ⟨hk64, h1⟩, hst⟩ := h
  have hc := live_ne hdec hlive hP
  have hcu : (ρ.w L.c).toNat = k := by
    have := proves_sound hdec h1 hP
    have e : ρ.w L.c = BitVec.ofNat 64 k := by simpa [Tm.B, Tm.eval, evalBr] using this
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have hcpos : 0 < (ρ.w L.c).toNat := by omega
  obtain ⟨hcn, -, hmap⟩ := hJ hcpos
  obtain ⟨-, -, hmeq, hpre⟩ := hmap p po mR hp hpo hmr
  obtain ⟨ps, hlen, eL, eR, hv⟩ :=
    storeOk_sound hdec hs hI hJ hu h0 hP hc (by omega) (by omega) hp hpo hmr hdis hnN hst
  have hdn : L.done ρ + ps.length = (p.2.W ρ).toNat := by
    rw [hp2, hlen]; unfold ALoop.done; omega
  have hK : S.w * (L.done ρ + ps.length) ≤ 2 ^ 64 := by
    rw [hdn, hp2]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hnN) hwN)
  obtain ⟨m1, m2⟩ := prefix_storeN S.w_cases ps hv hK hmeq hpre
  rw [eL, eR, ← hdn]
  exact ⟨m1, m2⟩

set_option maxHeartbeats 1000000 in
/-- The invariant at an arrival at the loop's cut. -/
theorem loop_preserve {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull}
    {L : ALoop} {C : Cut} {cr : List (Nat × Tm)} {σL σR : Side} {P : Path} {ρ : Env}
    {ρ0 : Env} (hs : loopStatic S L C = true) (hI : LInv S L C ρ) (hJ : MInv S L C ρ)
    (hu : UfSpec ρ.u) (h0 : RangesOk ρ S.dbl S.rng) (hw : ∀ i, i < 32 → ρ.w i = ρ0.w i)
    (hm0 : ρ.m 0 = ρ0.m 0) (hpre : L.PreE S.dbl S.w ρ0)
    (hdis : ∀ p, S.aout = some p → ∀ q ∈ L.arrs, disjOk S.w (p.2.W ρ0).toNat (p.1.W ρ0) (q.1.W ρ0))
    (hP : P.Holds ρ)
    (hθ : ∀ i t, pin C cr σL σR i = some t → isWT t = true)
    (hμ : ∀ j t, C.memories σL σR j = some t → t.isM = true)
    (hF : ∀ f ∈ C.facts, f.B (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)) = true)
    (h : ((initOk dec S.rng L (pin C cr σL σR) (C.memories σL σR) (C.base σL σR) P &&
        memInitOk dec S L C (pin C cr σL σR) (C.memories σL σR) P) ||
      stepOk dec S L C (pin C cr σL σR) (C.memories σL σR) (C.base σL σR) P) = true) :
    LInv S L C (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)) ∧
      MInv S L C (ρ.cutUsing (pin C cr σL σR) (C.memories σL σR)) := by
  obtain ⟨hwf, hmem, hms, hk, -, -, hm, hd, hu0, hn, harr, -⟩ := loopStatic_parts hs
  have hμC : C.memories σL σR C.mem = some (C.base σL σR) := memories_mem (mapStatic_ne hms).1 hk
  have hθ32 : ∀ i, i < 32 → pin C cr σL σR i = none := fun i hi => pin_none fun hm' => by
    simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    have := hwf.1.1.1.1.1.1.1 i hm'; omega
  generalize C.base σL σR = base at hμC h
  generalize pin C cr σL σR = θ at hθ hθ32 h hF ⊢
  generalize C.memories σL σR = μ at hμ hμC h hF ⊢
  have hE : ∀ t, regOnly t = true → t.W ρ = t.W ρ0 := fun t ht =>
    regOnly_W (fun i hi => hw i hi) t ht
  have hreg : ∀ i, i < 32 → (ρ.cutUsing θ μ).w i = ρ.w i := fun i hi => by
    simp only [Env.cutUsing, hθ32 i hi]
  have hE' : ∀ t, regOnly t = true → t.W (ρ.cutUsing θ μ) = t.W ρ0 :=
    fun t ht => regOnly_W (fun i hi => by rw [hreg i hi, hw i hi]) t ht
  have hsub : ∀ e, (substUsing θ μ e).W ρ = e.W (ρ.cutUsing θ μ) := subst_W hθ hμ
  have hwv : ∀ v t, θ v = some t → (ρ.cutUsing θ μ).w v = t.W ρ := fun v t h => cutUsing_w_some h
  have hmv : ∀ j t, μ j = some t → (ρ.cutUsing θ μ).m j = t.M ρ := fun j t h => cutUsing_m_some h
  have eqs (x y : Tm) (h : eqUnder dec 4 P x y = true) := eqUnder_sound hdec 4 P x y h hP
  have hnE := hE _ hn
  generalize ρ.cutUsing θ μ = ρ' at hreg hE' hsub hwv hmv hF ⊢
  have hnE' := hE' _ hn
  have hwc : 0 < S.w := by unfold AFull.w AOut.w; split <;> decide
  rcases Bool.or_eq_true _ _ ▸ h with hi | hst
  · -- the first arrival
    simp only [Bool.and_eq_true] at hi
    obtain ⟨hi, hmi⟩ := hi
    unfold initOk at hi
    split at hi
    · rename_i tc htc
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hi
      obtain ⟨⟨⟨hcn, hb0⟩, hz⟩, hptr⟩ := hi
      have wc : ρ'.w L.c = L.n.W ρ0 := by rw [hwv _ _ htc, eqs _ _ hcn, hnE]
      have m0 : ρ'.m C.mem = ρ0.m 0 := by rw [hmv _ _ hμC, hb0]; exact hm0
      have z : ∀ a ∈ L.as ++ L.bs, valW S.dbl ((accT a).W ρ') = some 0 := fun a ha => by
        have hza := hz a ha
        split at hza
        · rename_i t ht
          rcases Bool.or_eq_true _ _ ▸ hza with h1 | h1
          · simp only [beq_iff_eq] at h1
            subst h1
            rw [accT_zero a (by rw [hwv _ _ ht]; rfl)]; exact valW_zero _
          · obtain ⟨r, hr, hr'⟩ := List.any_eq_true.1 h1
            simp only [Bool.and_eq_true, beq_iff_eq] at hr'
            obtain ⟨v, hv, hm⟩ := h0 r hr
            rw [hr'.1, accTOf_W a t (hwv _ _ ht)] at hv
            rw [hr'.2] at hm
            obtain ⟨hm1, hm2⟩ := hm
            have : v = 0 := Rat.le_antisymm hm2 hm1
            rw [hv, this]
        · cases hza
      have hdone : L.done ρ' = 0 := by unfold ALoop.done; rw [wc, hnE']; simp
      have z0 : ∀ x : Word, x + BitVec.ofNat 64 (S.w * L.done ρ') = x := fun x => by
        rw [hdone, Nat.mul_zero]; exact BitVec.add_zero x
      refine ⟨⟨by rw [wc]; exact hpre.1, fun hr => ⟨fun _ => by
          rw [wc, hnE']
          exact ⟨Nat.mod_le _ _, Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm⟩,
        by rw [hnE']; exact hpre.2.1 hr⟩,
        fun a ha => ⟨0, z a ha,
          Rat.le_trans (by decide) (add_nn (add_nn L.M0_nonneg (L.ext_nonneg _ L.MX_nonneg))
            (nat_mul_nonneg _ hm)), fun _ _ => rfl⟩, ?_, ?_⟩, fun _ => ⟨by rw [wc, hnE']; exact Nat.le_refl _, ?_, ?_⟩⟩
      · rw [sumV_zero' _ _ _ (fun a ha => z a (List.mem_append_left _ ha)),
          sumV_zero' _ _ _ (fun a ha => z a (List.mem_append_right _ ha))]
        exact Rat.le_trans (show ((0:Rat) - 0).abs ≤ 0 by rw [Rat.sub_self]; decide) (add_nn (add_nn L.D0_nonneg (L.ext_nonneg _ L.DX_nonneg)) (nat_mul_nonneg _ hd))
      · intro q hq i hi'
        rw [wc] at hi'
        have hq' := hptr q hq
        rw [m0, ← hsub, ← hsub, eqs _ _ hq'.1, eqs _ _ hq'.2, hE _ (harr q hq)]
        exact ⟨hpre.2.2 q hq i hi', hpre.2.2 q hq i hi'⟩
      · intro q hq
        have hq' := hptr q hq
        rw [z0, ← hsub q.2.2.1, ← hsub q.2.2.2, eqs _ _ hq'.1, eqs _ _ hq'.2, hE _ (harr q hq),
          hE' _ (harr q hq)]
        exact ⟨rfl, rfl⟩
      · intro p po mR hp hpo hmr
        obtain ⟨-, -, -, -, -, hp1, -⟩ := mapStatic_parts hms hp
        simp only [memInitOk, hp, hpo, hmr, Bool.and_eq_true, beq_iff_eq] at hmi
        obtain ⟨⟨hmR0, h1⟩, h2⟩ := hmi
        have mR0 : ρ'.m mR = ρ0.m 0 := by rw [hmv _ _ hmR0]; exact hm0
        refine ⟨?_, ?_, fun x _ => by rw [m0, mR0], fun i hi => by rw [hdone] at hi; omega⟩
        · rw [z0, ← hsub, eqs _ _ h1, hE _ hp1, hE' _ hp1]
        · rw [z0, ← hsub, eqs _ _ h2, hE _ hp1, hE' _ hp1]
    · cases hi
  · -- one more iteration
    unfold stepOk at hst
    split at hst
    · rename_i tc htc
      simp only [Bool.and_eq_true, List.all_eq_true] at hst
      obtain ⟨⟨⟨⟨⟨⟨hlive, hrl⟩, hcdec⟩, hmst⟩, hptr⟩, hzl⟩, hacc⟩ := hst
      have hc := live_ne hdec hlive hP
      have hcpos : 0 < (ρ.w L.c).toNat := by
        have : (ρ.w L.c).toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by simpa using h0))
        omega
      have hI0 := hI
      obtain ⟨hcn, hqK, -⟩ := hJ hcpos
      obtain ⟨hcN, hmod, hacc0, hdiff, harrI⟩ := hI
      have hcu : L.u ≤ (ρ.w L.c).toNat := by
        cases hr : L.rem
        · have := left_ge hmod hr hu0 hc (remLive_sound hr hmod hc); omega
        · exact remLive_le hdec hrl hP hr
      have hcW : (tc.W ρ).toNat + L.u = (ρ.w L.c).toNat := by
        have e : tc.W ρ + BitVec.ofNat 64 L.u = ρ.w L.c := eqs _ _ hcdec
        have e' := congrArg BitVec.toNat e
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at e'
        have := (tc.W ρ).isLt
        have := (ρ.w L.c).isLt
        omega
      have htc' : (tc.W ρ).toNat = (ρ.w L.c).toNat - L.u := by omega
      have wc : ρ'.w L.c = tc.W ρ := hwv _ _ htc
      have hk1 : L.N - (tc.W ρ).toNat = (L.N - (ρ.w L.c).toNat) + L.u := by omega
      have hcast : ((L.N - (tc.W ρ).toNat : Nat) : Rat) = ((L.N - (ρ.w L.c).toNat : Nat) : Rat) + L.u := by
        rw [hk1]; push_cast; rfl
      have hdone' : L.done ρ' = L.done ρ + L.u := by
        unfold ALoop.done; rw [wc, hnE', ← hnE, htc']; omega
      have hR := loopRng_ok hI0 hm (k := L.u) hcu h0
      -- with an output array: the facts at the cut in the old valuation
      have hdisρ : ∀ p, S.aout = some p → ∀ q ∈ L.arrs,
          disjOk S.w (L.n.W ρ).toNat (p.1.W ρ) (q.1.W ρ) := by
        intro p hp q hq
        obtain ⟨-, -, -, -, hp2, hp1, -⟩ := mapStatic_parts hms hp
        have := hdis p hp q hq
        rw [hp2] at this
        rwa [hnE, hE _ hp1, hE _ (harr q hq)]
      have hnN : (L.n.W ρ).toNat ≤ L.N := by rw [hnE]; exact hpre.1
      -- the left memory keeps the elements still to be read
      have hfin : ∀ q ∈ L.arrs, ∀ j, L.u ≤ j → j < (ρ.w L.c).toNat → ∀ (y : Word) (X : Range),
          y = q.1.W ρ + BitVec.ofNat 64 (S.w * L.done ρ) + BitVec.ofNat 64 (S.w * j) →
          finAt S.dbl S.w (ρ.m C.mem) y X → finAt S.dbl S.w (ρ'.m C.mem) y X := by
        intro q hq j hj hjc y X hy hf
        cases hpa : S.aout with
        | none =>
          simp only [memStepOk, hpa, beq_iff_eq] at hmst
          rw [hmv _ _ hμC, hmst]; exact hf
        | some p =>
          obtain ⟨po, mR, hpo, hmr, -, -, -, -, -, -, -, hwN⟩ := mapStatic_parts hms hpa
          simp only [memStepOk, hpa, hpo, hmr, Bool.and_eq_true] at hmst
          obtain ⟨-, hst'⟩ := hmst
          split at hst'
          · rename_i ML MR hML hMR
            obtain ⟨ps, hlen, eL, -, -⟩ :=
              storeOk_core hdec hs hR hJ hcu hu hP hc hpa hpo hmr (hdisρ p hpa) hnN hst'
            rw [hmv _ _ hML, eL, hy, addr_step]
            rw [hy, addr_step] at hf
            have hwn : S.w * (L.n.W ρ).toNat ≤ 2 ^ 64 :=
              Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hnN) hwN)
            obtain ⟨x, hx, hb⟩ := hf
            refine ⟨x, ?_, hb⟩
            rw [readN hwc hwn (by unfold ALoop.done; omega) (hdisρ p hpa q hq) _ _ _
              (by simp only [List.length_map, hlen]; omega)]
            exact hx
          · cases hst'
      have hc0' : (ρ.w L.c).toNat ≠ 0 := by omega
      refine ⟨⟨by rw [wc]; omega, fun hr => ⟨fun _ => by
          have hcu' := left_ge hmod hr hu0 hc (remLive_sound hr hmod hc)
          rw [wc, hnE', ← hnE, htc']
          refine ⟨by omega, ?_⟩
          rw [show (ρ.w L.c).toNat - L.u - (L.n.W ρ).toNat % L.u =
            ((ρ.w L.c).toNat - (L.n.W ρ).toNat % L.u) - L.u by omega]
          exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [((hmod hr).1 hc0').2, Nat.mod_self]),
        by rw [hnE', ← hnE]; exact (hmod hr).2⟩, ?_⟩,
        fun _ => ⟨by rw [wc, hnE', ← hnE]; omega, fun q hq => ?_, fun p po mR hp hpo hmr => ?_⟩⟩
      · have hF' : (factsPath C.facts).Holds ρ' := factsPath_holds hF
        have hzN := zlNew_sound hdec hu hwv hF' hzl
        have hxnM := xNew_le (L := L) hdec hF' L.MX_nonneg
        have hxnD := xNew_le (L := L) hdec hF' L.DX_nonneg
        have hxoM := xOld_ge (L := L) hdec hP L.MX_nonneg
        have hxoD := xOld_ge (L := L) hdec hP L.DX_nonneg
        rw [wc] at hzN hxnM hxnD
        have hk0 := nat_mul_nonneg (L.N - (ρ.w L.c).toNat) hm
        have hkd := nat_mul_nonneg (L.N - (ρ.w L.c).toNat) hd
        -- the accumulators' magnitudes and their sums' difference after the iteration
        have hAD : (∀ a ∈ L.as ++ L.bs, ∃ A, valW S.dbl ((accT a).W ρ') = some A ∧
              A.abs ≤ L.M0 + L.ext (tc.W ρ).toNat L.MX +
                (((L.N - (ρ.w L.c).toNat : Nat) : Rat) + L.u) * L.m) ∧
            (sumV ρ' S.dbl (L.as.map accT) - sumV ρ' S.dbl (L.bs.map accT)).abs ≤
              L.D0 + L.ext (tc.W ρ).toNat L.DX +
                (((L.N - (ρ.w L.c).toNat : Nat) : Rat) + L.u) * L.d := by
          rcases Bool.or_eq_true _ _ ▸ hacc with hacc | hsole
          · split at hacc
            · rename_i lA lB hlA hlB
              split at hacc
              · rename_i Af gA gB e hS
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
                obtain ⟨⟨h1, h2⟩, h3⟩ := hacc
                obtain ⟨hA0, hA1, sA1, sB1, sAB⟩ := lanesStep32_sound hR (hu.1) hu.2.2 hS
                obtain ⟨lA1, lA2, lA3⟩ := lanesOf_spec (dbl := S.dbl) hu hwv L.as hlA
                obtain ⟨lB1, lB2, lB3⟩ := lanesOf_spec (dbl := S.dbl) hu hwv L.bs hlB
                refine ⟨fun a ha => ?_, ?_⟩
                · obtain ⟨A, hA0', hA', -⟩ := hacc0 a ha
                  have key : ∃ (t : Tm) (g : Rat), valW S.dbl ((accT a).W ρ') =
                        valW S.dbl (t.W ρ) ∧
                        Af * (L.M0 + L.xOld dec P L.MX) + g ≤ L.M0 + L.xNew dec C L.MX + (L.u : Rat) * L.m ∧
                      ∃ v, valW S.dbl (t.W ρ) = some v ∧ v.abs ≤ Af * (leafV ρ S.dbl (accT a)).abs + g := by
                    rcases List.mem_append.1 ha with ha' | ha'
                    · obtain ⟨t, ht, hmemt⟩ := lA3 a ha'
                      obtain ⟨v, hv, hb⟩ := sA1 _ hmemt
                      exact ⟨t, gA, ht, h1, v, hv, hb⟩
                    · obtain ⟨t, ht, hmemt⟩ := lB3 a ha'
                      obtain ⟨v, hv, hb⟩ := sB1 _ hmemt
                      exact ⟨t, gB, ht, h2, v, hv, hb⟩
                  obtain ⟨t, g, ht, hg, v, hv, hb⟩ := key
                  refine ⟨v, by rw [ht]; exact hv, ?_⟩
                  rw [leafV_of hA0'] at hb
                  have m1 := Rat.mul_le_mul_of_nonneg_left hA' hA0
                  have m2 := Rat.mul_le_mul_of_nonneg_right hA1 hk0
                  have m3 := Rat.mul_le_mul_of_nonneg_left hxoM hA0
                  rw [Rat.mul_add, Rat.mul_add] at m1
                  rw [Rat.mul_add] at hg
                  rw [Rat.one_mul] at m2
                  rw [Rat.add_mul]
                  grind
                · rw [lA2, lB2]
                  rw [lA1, lB1] at sAB
                  have m1 := Rat.mul_le_mul_of_nonneg_left hdiff hA0
                  have m2 := Rat.mul_le_mul_of_nonneg_right hA1 hkd
                  have m3 := Rat.mul_le_mul_of_nonneg_left hxoD hA0
                  rw [Rat.mul_add, Rat.mul_add] at m1
                  rw [Rat.mul_add] at h3
                  rw [Rat.one_mul] at m2
                  rw [Rat.add_mul]
                  grind
              · cases hacc
            · cases hacc
          · -- the lanes merged, or a remainder after the merge (`soleStep`)
            unfold soleStep at hsole
            dsimp only at hsole
            split at hsole
            · rename_i oA tA oB tB hoA hoB
              split at hsole
              · rename_i rA xA eA rB xB eB hbA hbB
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hsole
                obtain ⟨⟨⟨hperm, hmA⟩, hmB⟩, hdd⟩ := hsole
                have hzo := zOld_zero hdec hP hI0
                have hBnd : ∀ q ∈ L.as ++ L.bs, (leafV ρ S.dbl (accT q)).abs ≤
                    L.M0 + L.ext (ρ.w L.c).toNat L.MX + ((L.N - (ρ.w L.c).toNat : Nat) : Rat) * L.m := by
                  intro q hq
                  obtain ⟨A, hA, hb, -⟩ := hacc0 q hq
                  rw [leafV_of hA]; exact hb
                have hzl' : ∀ q ∈ L.as ++ L.bs, (L.zOld dec P).contains q = true →
                    leafV ρ S.dbl (accT q) = 0 := by
                  intro q hq hc
                  rw [leafV_of (hzo q hq (by simpa using hc))]
                have hB0 : 0 ≤ L.M0 + L.ext (ρ.w L.c).toNat L.MX +
                    ((L.N - (ρ.w L.c).toNat : Nat) : Rat) * L.m :=
                  add_nn (add_nn L.M0_nonneg (L.ext_nonneg _ L.MX_nonneg)) hk0
                obtain ⟨dA, vA⟩ := sole_side hu hwv hR (L.l0_valW hu.1 hu.2.2 S.dbl) hoA hbA
                  (fun q hq => hzl' q (List.mem_append_left _ hq)) hB0
                  (fun q hq => hBnd q (List.mem_append_left _ hq))
                obtain ⟨dB, vB⟩ := sole_side hu hwv hR (L.l0_valW hu.1 hu.2.2 S.dbl) hoB hbB
                  (fun q hq => hzl' q (List.mem_append_right _ hq)) hB0
                  (fun q hq => hBnd q (List.mem_append_right _ hq))
                have hpe : polyV ρ S.dbl rA = polyV ρ S.dbl rB :=
                  polyV_perm ρ S.dbl (List.isPerm_iff.1 hperm)
                refine ⟨fun a ha => ?_, ?_⟩
                · rcases List.mem_append.1 ha with ha' | ha'
                  · obtain ⟨V, hV, hb⟩ := vA a ha'
                    exact ⟨V, hV, sole_mag (Nat.sub_le _ _) hm hxoM hxnM hb hmA⟩
                  · obtain ⟨V, hV, hb⟩ := vB a ha'
                    exact ⟨V, hV, sole_mag (Nat.sub_le _ _) hm hxoM hxnM hb hmB⟩
                · rw [hpe] at dA
                  have t := abs_diff3 (sumV ρ' S.dbl (L.as.map accT)) (sumV ρ' S.dbl (L.bs.map accT))
                    (sumV ρ S.dbl (L.as.map accT)) (sumV ρ S.dbl (L.bs.map accT)) (polyV ρ S.dbl rB)
                  rw [Rat.add_mul]
                  grind
              · cases hsole
            · cases hsole
        refine ⟨fun a ha => ?_, ?_, ?_⟩
        · obtain ⟨A, hA, hb⟩ := hAD.1 a ha
          refine ⟨A, hA, by rw [wc, hcast]; exact hb, fun hlt hz => ?_⟩
          rw [wc] at hlt
          rw [hzN hlt a hz] at hA
          exact (Option.some.inj hA).symm
        · rw [wc, hcast]; exact hAD.2
        · intro q hq i hi'
          rw [wc] at hi'
          have hq' := hptr q hq
          rw [← hsub, ← hsub, eqs _ _ hq'.1, eqs _ _ hq'.2]
          have := harrI q hq (L.u + i) (by omega)
          rw [show (Tm.rop .add q.2.2.1 (.lit (BitVec.ofNat 64 (S.w * L.u)))).W ρ =
              q.2.2.1.W ρ + BitVec.ofNat 64 (S.w * L.u) from rfl, addr_step,
            show (Tm.rop .add q.2.2.2 (.lit (BitVec.ofNat 64 (S.w * L.u)))).W ρ =
              q.2.2.2.W ρ + BitVec.ofNat 64 (S.w * L.u) from rfl, addr_step]
          exact ⟨hfin q hq (L.u + i) (by omega) (by omega) _ _ (by rw [(hqK q hq).1]) this.1,
            hfin q hq (L.u + i) (by omega) (by omega) _ _ (by rw [(hqK q hq).2]) this.2⟩
      · have hq' := hptr q hq
        rw [← hsub q.2.2.1, ← hsub q.2.2.2, eqs _ _ hq'.1, eqs _ _ hq'.2, hdone', hE' _ (harr q hq),
          ← hE _ (harr q hq),
          show (Tm.rop .add q.2.2.1 (.lit (BitVec.ofNat 64 (S.w * L.u)))).W ρ =
            q.2.2.1.W ρ + BitVec.ofNat 64 (S.w * L.u) from rfl,
          show (Tm.rop .add q.2.2.2 (.lit (BitVec.ofNat 64 (S.w * L.u)))).W ρ =
            q.2.2.2.W ρ + BitVec.ofNat 64 (S.w * L.u) from rfl, (hqK q hq).1, (hqK q hq).2, addr_step]
        exact ⟨rfl, rfl⟩
      · obtain ⟨po', mR', hpo', hmr', -, hp1, -, -, -, -, -, hwN⟩ := mapStatic_parts hms hp
        rw [hpo] at hpo'; cases hpo'
        rw [hmr] at hmr'; cases hmr'
        simp only [memStepOk, hp, hpo, hmr, Bool.and_eq_true] at hmst
        obtain ⟨⟨h1, h2⟩, hst'⟩ := hmst
        split at hst'
        · rename_i ML MR hML hMR
          obtain ⟨ps, hlen, eL, eR, hv⟩ :=
            storeOk_core hdec hs hR hJ hcu hu hP hc hp hpo hmr (hdisρ p hp) hnN hst'
          obtain ⟨-, -, hmap⟩ := hJ hcpos
          obtain ⟨hpo1, hpo2, hmeq, hpre'⟩ := hmap p po mR hp hpo hmr
          have hp1' : p.1.W ρ' = p.1.W ρ := by rw [hE' _ hp1, hE _ hp1]
          have hK : S.w * (L.done ρ + ps.length) ≤ 2 ^ 64 := by
            have : L.done ρ + ps.length ≤ (L.n.W ρ).toNat := by rw [hlen]; unfold ALoop.done; omega
            exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_trans this hnN)) hwN)
          obtain ⟨m1, m2⟩ := prefix_storeN S.w_cases ps hv hK hmeq hpre'
          rw [hdone', ← hlen, hp1', hmv _ _ hML, hmv _ _ hMR, eL, eR]
          refine ⟨?_, ?_, m1, m2⟩
          · rw [← hsub, eqs _ _ h1, show (Tm.rop .add po.1 (.lit (BitVec.ofNat 64 (S.w * L.u)))).W ρ =
              po.1.W ρ + BitVec.ofNat 64 (S.w * L.u) from rfl, hpo1, BitVec.add_assoc, ← BitVec.ofNat_add,
              ← Nat.mul_add, hlen]
          · rw [← hsub, eqs _ _ h2, show (Tm.rop .add po.2 (.lit (BitVec.ofNat 64 (S.w * L.u)))).W ρ =
              po.2.W ρ + BitVec.ofNat 64 (S.w * L.u) from rfl, hpo2, BitVec.add_assoc, ← BitVec.ofNat_add,
              ← Nat.mul_add, hlen]
        · cases hst'
    · cases hst

/-- The loop one element at a time has the same static checks. -/
theorem loopStatic_one {S : AFull} {L : ALoop} {C : Cut} (h : loopStatic S L C = true) :
    loopStatic S L.one C = true :=
  show loopStatic S { L with u := 1 } C = true from loopStatic_u h Nat.one_pos

theorem LInv_one {S : AFull} {L : ALoop} {C : Cut} {ρ : Env} (h : LInv S L C ρ) :
    LInv S L.one C ρ := by
  obtain ⟨h1, -, h3⟩ := h
  exact ⟨h1, fun _ => ⟨fun _ => ⟨by show _ % 1 ≤ _; rw [Nat.mod_one]; exact Nat.zero_le _,
    by show (_ - _ % 1) % 1 = 0; exact Nat.mod_one _⟩, by show _ % 1 = 0; exact Nat.mod_one _⟩, h3⟩

theorem LInv_of_one {S : AFull} {L : ALoop} {C : Cut} {ρ : Env} (hr : L.rem = true)
    (h : LInv S L.one C ρ) : LInv S L C ρ := by
  obtain ⟨h1, -, h3⟩ := h
  have hm : L.ModR ρ := fun h0 => absurd (h0.symm.trans hr) (by decide)
  exact ⟨h1, hm, h3⟩

theorem MInv_one {S : AFull} {L : ALoop} {C : Cut} {ρ : Env} :
    MInv S L.one C ρ ↔ MInv S L C ρ := Iff.rfl

theorem PreE_one {L : ALoop} {dbl : Bool} {w : Nat} {ρ0 : Env} (h : L.PreE dbl w ρ0) :
    L.one.PreE dbl w ρ0 :=
  ⟨h.1, fun _ => Nat.mod_one _, h.2.2⟩

/-- An output after the loop is within `ε`. -/
theorem pairOut1_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull}
    {L : ALoop} {C : Cut} {P : Path} {ρ : Env} {tL tR : Tm} (hs : loopStatic S L C = true)
    (hI : LInv S L C ρ) (hu : UfSpec ρ.u) (h0 : RangesOk ρ S.dbl S.rng) (hP : P.Holds ρ)
    (h : pairOut1 dec S L C P tL tR = true) :
    ∃ vL vR, valW S.dbl (tL.W ρ) = some vL ∧ valW S.dbl (tR.W ρ) = some vR ∧
      (vL - vR).abs ≤ S.eps := by
  obtain ⟨-, -, -, -, -, -, hm, hd, hu0, -⟩ := loopStatic_parts hs
  unfold pairOut1 at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hlive, hrl⟩, h⟩ := h
  have hc := live_ne hdec hlive hP
  have hcu : L.u ≤ (ρ.w L.c).toNat := by
    cases hr : L.rem
    · have := left_ge hI.2.1 hr hu0 hc (remLive_sound hr hI.2.1 hc); omega
    · exact remLive_le hdec hrl hP hr
  have hr := loopRng_ok hI hm (k := L.u) hcu h0
  have hzo := zOld_zero hdec hP hI
  have hext := L.ext_le (ρ.w L.c).toNat L.DX_nonneg
  have hext0 := L.ext_nonneg (ρ.w L.c).toNat L.DX_nonneg
  have hkd := nat_sub_le_rat L.N (ρ.w L.c).toNat hd
  have hkd0 := nat_mul_nonneg (L.N - (ρ.w L.c).toNat) hd
  obtain ⟨-, -, -, hAB, -⟩ := hI
  split at h
  · rename_i rL rR iL iR hrL hrR hiL hiR
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hperm, hle⟩ := h
    obtain ⟨vL, vR, hvL, hvR, g⟩ := pairL_sound hr (hu.1) hrL hrR hperm hiL hiR
    rw [L.l0_valW hu.1 hu.2.2] at hvL hvR
    have fA := sumV_filter ρ S.dbl (fun q => !(L.zOld dec P).contains q) L.as (fun q hq hp => by
      rw [leafV_of (hzo q (List.mem_append_left _ hq) (by simpa using hp))])
    have fB := sumV_filter ρ S.dbl (fun q => !(L.zOld dec P).contains q) L.bs (fun q hq hp => by
      rw [leafV_of (hzo q (List.mem_append_right _ hq) (by simpa using hp))])
    rw [← fA, ← fB] at g
    exact ⟨vL, vR, hvL, hvR, by grind⟩
  · unfold pairF at h
    split at h
    · rename_i x hx
      simp only [decide_eq_true_eq] at h
      unfold pairFNeed at hx
      split at hx
      · rename_i a b hA hB
        split at hx
        · rename_i Af gA gB e hS
          cases hx
          obtain ⟨hA0, hA1, sA, sB, sAB⟩ := lanesStep_sound hr (hu.1) hS
          obtain ⟨vL, hvL, -⟩ := sA _ (List.mem_singleton_self _)
          obtain ⟨vR, hvR, -⟩ := sB _ (List.mem_singleton_self _)
          rw [hA, hB] at hAB
          simp only [List.map_cons, List.map_nil, sumV, List.foldr_cons, List.foldr_nil] at sAB hAB
          have e1 : leafV ρ S.dbl tL = vL := by simp [leafV, hvL]
          have e2 : leafV ρ S.dbl tR = vR := by simp [leafV, hvR]
          rw [e1, e2] at sAB
          have m1 := Rat.mul_le_mul_of_nonneg_left hAB hA0
          have m2 := Rat.mul_le_mul_of_nonneg_right hA1
            (add_nn (add_nn L.D0_nonneg hext0) hkd0)
          rw [Rat.one_mul] at m2
          exact ⟨vL, vR, hvL, hvR, by grind⟩
        · cases hx
      · cases hx
    · cases h

theorem pairOutL_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull}
    {L : ALoop} {C : Cut} {P : Path} {ρ : Env} {tL tR : Tm} (hs : loopStatic S L C = true)
    (hI : LInv S L C ρ) (hu : UfSpec ρ.u) (h0 : RangesOk ρ S.dbl S.rng) (hP : P.Holds ρ)
    (h : pairOutL dec S L C P tL tR = true) :
    ∃ vL vR, valW S.dbl (tL.W ρ) = some vL ∧ valW S.dbl (tR.W ρ) = some vR ∧
      (vL - vR).abs ≤ S.eps := by
  obtain ⟨-, -, -, -, -, -, hm, hd, hu0, -⟩ := loopStatic_parts hs
  unfold pairOutL at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hlive, hrl⟩, h⟩ := h
  have hc := live_ne hdec hlive hP
  have hcu : L.u ≤ (ρ.w L.c).toNat := by
    cases hr : L.rem
    · have := left_ge hI.2.1 hr hu0 hc (remLive_sound hr hI.2.1 hc); omega
    · exact remLive_le hdec hrl hP hr
  have hr := loopRng_ok hI hm (k := L.u) hcu h0
  have hzo := zOld_zero hdec hP hI
  have hext := L.ext_le (ρ.w L.c).toNat L.DX_nonneg
  have hkd := nat_sub_le_rat L.N (ρ.w L.c).toNat hd
  obtain ⟨-, -, hacc, hAB, -⟩ := hI
  split at h
  · rename_i a b hfa hfb
    split at h
    · rename_i x hx
      simp only [decide_eq_true_eq] at h
      have fA := sumV_filter ρ S.dbl (fun q => !(L.zOld dec P).contains q) L.as (fun q hq hp => by
        rw [leafV_of (hzo q (List.mem_append_left _ hq) (by simpa using hp))])
      have fB := sumV_filter ρ S.dbl (fun q => !(L.zOld dec P).contains q) L.bs (fun q hq hp => by
        rw [leafV_of (hzo q (List.mem_append_right _ hq) (by simpa using hp))])
      rw [hfa] at fA; rw [hfb] at fB
      have ha : a ∈ L.as := (List.mem_filter.1 (hfa ▸ List.mem_singleton_self a)).1
      have hb : b ∈ L.bs := (List.mem_filter.1 (hfb ▸ List.mem_singleton_self b)).1
      obtain ⟨A, hA, -⟩ := hacc a (List.mem_append_left _ ha)
      obtain ⟨B, hB, -⟩ := hacc b (List.mem_append_right _ hb)
      have sA : sumV ρ S.dbl ([a].map accT) = A := by
        simp only [List.map_cons, List.map_nil, sumV, List.foldr, leafV_of hA]; grind
      have sB : sumV ρ S.dbl ([b].map accT) = B := by
        simp only [List.map_cons, List.map_nil, sumV, List.foldr, leafV_of hB]; grind
      have hp : ProxOk ρ S.dbl [(accT a, accT b, L.D0 + L.DX + (L.N : Rat) * L.d)] := by
        intro p hp
        rw [List.mem_singleton] at hp; subst hp
        refine ⟨A, B, hA, hB, ?_⟩
        rw [fA, fB, sA, sB] at hAB
        grind
      obtain ⟨vL, vR, hvL, hvR, g⟩ := lipDivDiff_sound hr hp hu.1 hu.2.2 hx
      rw [L.l0_valW hu.1 hu.2.2] at hvL hvR
      exact ⟨vL, vR, hvL, hvR, Rat.le_trans g h⟩
    · cases h
  · cases h

theorem pairOutD_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull}
    {L : ALoop} {C : Cut} {P : Path} {ρ : Env} {tL tR : Tm} (hs : loopStatic S L C = true)
    (hI : LInv S L C ρ) (hu : UfSpec ρ.u) (h0 : RangesOk ρ S.dbl S.rng) (hP : P.Holds ρ)
    (h : pairOutD dec S L C P tL tR = true) :
    ∃ vL vR, valW S.dbl (tL.W ρ) = some vL ∧ valW S.dbl (tR.W ρ) = some vR ∧
      (vL - vR).abs ≤ S.eps := by
  unfold pairOutD at h
  split at h
  · rename_i nL _ _ _ nR _ _ hnL hnR
    split at h
    · rename_i e he
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨-, -, -, -, -, -, hm, -, hu0, -⟩ := loopStatic_parts hs
      have hp : ProxOk ρ S.dbl [(nL, nR, e)] := by
        intro p hp
        rw [List.mem_singleton] at hp; subst hp
        exact pairOut1_sound (S := { S with eps := e }) hdec hs hI hu h0 hP h1
      split at h2
      · rename_i x hx
        simp only [decide_eq_true_eq] at h2
        have hc : ρ.w L.c ≠ 0 := by
          unfold pairOut1 at h1
          simp only [Bool.and_eq_true] at h1
          exact live_ne hdec h1.1.1 hP
        have hcu : L.u ≤ (ρ.w L.c).toNat := by
          unfold pairOut1 at h1
          simp only [Bool.and_eq_true] at h1
          cases hr : L.rem
          · have := left_ge hI.2.1 hr hu0 hc (remLive_sound hr hI.2.1 hc); omega
          · exact remLive_le hdec h1.1.2 hP hr
        have hr := loopRng_ok hI hm (k := L.u) hcu h0
        obtain ⟨vL, vR, hvL, hvR, g⟩ := lipDivDiff_sound hr hp hu.1 hu.2.2 hx
        rw [L.l0_valW hu.1 hu.2.2] at hvL hvR
        exact ⟨vL, vR, hvL, hvR, Rat.le_trans g h2⟩
      · cases h2
    · cases h
  · cases h

theorem pairOut_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull}
    {L : ALoop} {C : Cut} {P : Path} {ρ : Env} {tL tR : Tm} (hs : loopStatic S L C = true)
    (hI : LInv S L C ρ) (hu : UfSpec ρ.u) (h0 : RangesOk ρ S.dbl S.rng) (hP : P.Holds ρ)
    (h : pairOut dec S L C P tL tR = true) :
    ∃ vL vR, valW S.dbl (tL.W ρ) = some vL ∧ valW S.dbl (tR.W ρ) = some vR ∧
      (vL - vR).abs ≤ S.eps := by
  have W : ∀ {L : ALoop}, loopStatic S L C = true → LInv S L C ρ →
      pairOutW dec S L C P tL tR = true →
      ∃ vL vR, valW S.dbl (tL.W ρ) = some vL ∧ valW S.dbl (tR.W ρ) = some vR ∧
        (vL - vR).abs ≤ S.eps := by
    intro L hs hI h
    unfold pairOutW at h
    have V : ∀ {a b : Tm}, (pairOut1 dec S L C P a b || pairOutL dec S L C P a b ||
          pairOutD dec S L C P a b) = true →
        ∃ vL vR, valW S.dbl (a.W ρ) = some vL ∧ valW S.dbl (b.W ρ) = some vR ∧
          (vL - vR).abs ≤ S.eps := by
      intro a b h
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · rcases Bool.or_eq_true _ _ ▸ h with h | h
        · exact pairOut1_sound hdec hs hI hu h0 hP h
        · exact pairOutL_sound hdec hs hI hu h0 hP h
      · exact pairOutD_sound hdec hs hI hu h0 hP h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact V h
    · obtain ⟨vL, vR, h1, h2, h3⟩ := V h
      rw [prep32_valW hu.1 hu.2.2] at h1 h2
      exact ⟨vL, vR, h1, h2, h3⟩
  unfold pairOut at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact W hs hI h
  · simp only [Bool.and_eq_true] at h
    exact W (loopStatic_one hs) (LInv_one hI) h.2

end

end NoCompiler.Rel.Approx
