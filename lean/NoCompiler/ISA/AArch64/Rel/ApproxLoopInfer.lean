import NoCompiler.ISA.AArch64.Rel.Approx
import NoCompiler.ISA.AArch64.Rel.Infer

/-!
# Filling in a reduction loop's hints (not trusted)

`approxLoop` turns the exact inference's loop cut into the one `checkA`'s loop check needs
(`ALoop`): the counter and the pointers are the cut variables of the trip-count and base
registers, the accumulator (a vector register's low lane) gets a fresh variable per side, the cut
learns that an iteration is left (`counter ≠ 0`), and the per-iteration growths `m`, `d` come from
the segments from the cut back to it (a fixpoint: the rounding error depends on the accumulators'
bound `N · m`). The checker decides; nothing here is trusted.
-/
namespace NoCompiler.ISA.AArch64.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.FP

/-- What is declared of a reduction loop. -/
structure LoopReq where
  /-- The bound on the trip count. -/
  N : Nat
  /-- The trip-count register (`var r`). -/
  n : Tm
  /-- The arrays: base register (`var r`) and element bound. -/
  arrs : List (Tm × Rat) := []
  /-- The vector register holding the accumulator. -/
  acc : Nat := 0
  /-- The accumulator's 64-bit lanes on each side (`1`: the low lane; `2`: a `.2d` register,
      one element per lane per iteration, the other side's loop run twice per iteration). -/
  lanesL : Nat := 1
  lanesR : Nat := 1

def ratLean (q : Rat) : String := s!"(({q.num} : Rat) / {q.den})"

def aloopLean (L : ALoop) : String :=
  s!"\{ N := {L.N}, n := {tmLean L.n}, arrs := " ++
  listLean (fun (q : Tm × Rat × Tm × Tm) =>
    s!"({tmLean q.1}, {ratLean q.2.1}, {tmLean q.2.2.1}, {tmLean q.2.2.2})") L.arrs ++
  s!", c := {L.c}, as := {L.as}, bs := {L.bs}, u := {L.u}, m := {ratLean L.m}, d := {ratLean L.d} }"

def ASpec.toLean (S : ASpec) : String :=
  s!"\{ dbl := {S.dbl}, rng := " ++
  listLean (fun (p : Tm × Rat) => s!"({tmLean p.1}, {ratLean p.2})") S.rng ++
  s!", outs := {listLean tmLean S.outs}, eps := {ratLean S.eps}" ++
  (match S.loop with | some L => s!", loop := some {aloopLean L}" | none => "") ++ " }"

/-- The variable a cut binds a register to. -/
def regVar (regs : List (Reg × Tm)) (r : Nat) : Option Nat :=
  match regs.find? (fun q => q.1.val == r) with
  | some (_, .var v) => some v
  | _ => none

/-- The term a cut binds a register to. -/
def regTm (regs : List (Reg × Tm)) (r : Nat) : Option Tm :=
  (regs.find? (fun q => q.1.val == r)).map (·.2)

/-- A variable below 64 the cut does not use. -/
def freshVar (used : List Nat) : Nat :=
  ((List.range 32).map (32 + ·) |>.find? (· ∉ used)).getD 63

/-- The pins at each end of a segment from the cut back to it. -/
def stepPins (X : Cert) (C : Cut) (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) :
    List (Nat → Option Tm) :=
  match segEnds X cL DL cR DR (cutSide false C.pcLo C.regsL C.slotsL C.mem C.xregsL)
      (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory C.xregsR) (factsPath C.facts)
      C.stepL C.stepR with
  | some es =>
    (es.filter fun e => e.1.pc == some C.pcL && e.2.1.pc == some C.pcR).map
      fun e => pin C C.carry e.1 e.2.1
  | none => []

/-- One iteration's growths at one end, per element: each side's accumulators', the sums'
    difference's. -/
def growth (S : ASpec) (L : ALoop) (C : Cut) (θ : Nat → Option Tm) : Option (Rat × Rat × Rat) := do
  let R := loopRng S L C
  let lA ← lanesOf θ L.as
  let lB ← lanesOf θ L.bs
  let (_, gA, eA) ← lanesB R S.dbl lA
  let (_, gB, eB) ← lanesB R S.dbl lB
  let u : Rat := L.u
  pure (gA / u, gB / u, (eA + eB) / u)

def growths (S : ASpec) (L : ALoop) (C : Cut) (ps : List (Nat → Option Tm)) : Option (Rat × Rat) := do
  let gs ← ps.mapM (growth S L C)
  pure (gs.foldl (fun acc g => (max acc.1 (max g.1 g.2.1), max acc.2 g.2.2)) (0, 0))

/-- The exact inference's cut at the loop's head on each side (the back edge's target: a
    segment from it runs a whole iteration, the comparison and the branch included), with its
    registers and facts (`propose`). -/
def headCert (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (base : Cert)
    (kL kR : Nat := 1) : Cert :=
  match (loopCands cL DL).head?.bind List.head?, (loopCands cR DR).head?.bind List.head? with
  | some hL, some hR =>
    -- a side run twice per segment reaches the head from the entry after none of its iterations
    let C : Cut := { pcL := hL, pcR := hR, kL := kL, kR := kR, mem := 1,
                     k0L := if kL > 1 then 1 else 0, k0R := if kR > 1 then 1 else 0 }
    let X := { base with cuts := [C] }
    if endsAlign X cL DL eL cR DR eR then propose cL DL eL cR DR eR X else base
  | _, _ => base

/-- The loop's certificate and specification, from the exact inference's one cut; or why not. -/
def approxLoop (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (X : Cert) (S : ASpec)
    (R : LoopReq) : Except String (Cert × ASpec) := do
  let some' {α} (o : Option α) (msg : String) : Except String α :=
    match o with | some x => pure x | none => throw msg
  let C ← some' (match X.cuts with | [C] => some C | _ => none)
    s!"the loop inference found {X.cuts.length} cuts (one expected)"
  let r ← some' (match R.n with | .var r => some r | _ => none) "the trip count is not a register"
  let c ← some' ((regVar C.regsL r).orElse fun _ => regVar C.regsR r)
    s!"the cut does not bind the trip-count register x{r} to a variable"
  let arrs ← R.arrs.mapM fun q => do
    let rb ← some' (match q.1 with | .var rb => some rb | _ => none) "an array base is not a register"
    let pl ← some' (regTm C.regsL rb) s!"the cut does not bind x{rb} on the left"
    let pr ← some' (regTm C.regsR rb) s!"the cut does not bind x{rb} on the right"
    pure (q.1, q.2, pl, pr)
  let fresh := fun (used : List Nat) (k : Nat) =>
    (List.range k).foldl (fun (acc : List Nat) _ => acc ++ [freshVar (used ++ acc)]) []
  let as := fresh C.vars R.lanesL
  let bs := fresh (C.vars ++ as) R.lanesR
  let u := max R.lanesL R.lanesR
  let slot := 64 + 17 * R.acc + 1
  let xl : List (Nat × Tm) := as.zipIdx.map fun (a, i) => (slot + i, Tm.var a)
  let xr : List (Nat × Tm) := bs.zipIdx.map fun (b, i) => (slot + i, Tm.var b)
  let live : Tm := .br .bne (.var c) (.lit 0)
  let par : List Tm :=
    if u = 1 then [] else [.br .beq (.rop .and (.var c) (.lit (BitVec.ofNat 64 (u - 1)))) (.lit 0)]
  let C' : Cut := { C with
    vars := C.vars ++ as ++ bs, xregsL := xl, xregsR := xr, facts := C.facts ++ [live] ++ par }
  let X' : Cert := { X with cuts := [C'] }
  let L0 : ALoop := { N := R.N, n := R.n, arrs := arrs, c := c, as := as, bs := bs, u := u, m := 0, d := 0 }
  let ps := stepPins X' C' cL DL cR DR
  if ps.isEmpty then throw "no segment from the cut back to it"
  -- the accumulators' growth: a fixpoint from below, then a margin
  let mut m : Rat := 0
  for _ in [0:12] do
    let g ← some' (growths S { L0 with m := m } C' ps)
      "an iteration's accumulator is not the previous one plus terms over the elements"
    if g.1 ≤ m then break
    m := g.1
  let m' := m * (1 + 1 / 1024)
  let g ← some' (growths S { L0 with m := m' } C' ps) "no growth bound"
  pure (X', { S with loop := some { L0 with m := m', d := g.2 } })

/-! ## Refutation tables for the kernel, from the approximate checker's own queries -/

/-- Records the lists the kernel's own search refutes (`refutes`, as in native mode), so the
    exploration takes the branches native mode takes and every recorded list has a certificate
    (an SMT oracle refutes more, and its extra branches would need entries the search cannot
    give). -/
@[noinline] unsafe def recordSearch (r : IO.Ref (List (List (Tm × Bool)))) (L : List (Tm × Bool)) :
    Bool := unsafeBaseIO do
  let b := refutes L
  if b then r.modify (L :: ·)
  pure b

unsafe def refutationsAImpl (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (S : ASpec) : Bool × List (List (Tm × Bool)) := unsafeBaseIO do
  let r ← IO.mkRef ([] : List (List (Tm × Bool)))
  let ok := checkWithA (decArithWith (recordSearch r)) cL DL eL cR DR eR X S
  -- branch on `ok` (with different results, so the branch is not folded away) so that the check
  -- runs before the record is read
  if ok then
    let ls ← r.get
    pure (true, ls)
  else
    let ls ← r.get
    pure (false, ls)

@[implemented_by refutationsAImpl]
opaque refutationsA (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (S : ASpec) : Bool × List (List (Tm × Bool))

/-- `withTable` for `checkAV`: the refutations `checkWithA` asks for (an approximate output is
    not an exact one, so the exact checker would stop before the loop's queries). -/
def withTableA (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert)
    (S : ASpec) : Cert :=
  let ls := subsumeRefs ((refutationsA cL DL eL cR DR eR X S).2.map shrinkRef)
  let tbl := ls.filterMap proveRef
  { X with table := orderByUse tbl (fun ref => checkWithA (decArithWith ref) cL DL eL cR DR eR X S),
           search := false }

end NoCompiler.ISA.AArch64.Rel.Approx
