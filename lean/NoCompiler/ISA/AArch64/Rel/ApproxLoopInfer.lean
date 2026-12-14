import NoCompiler.ISA.AArch64.Rel.Approx
import NoCompiler.ISA.AArch64.Rel.Infer
import NoCompiler.Rel.Approx.Bound

/-!
# Filling in a reduction loop's hints (not trusted)

`approxLoop` turns the exact inference's loop cut into the one `checkA`'s loop check needs, and
gives the loop's hints (`AHint`): the counter and the pointers are the cut variables of the trip-count and base
registers, the accumulator (a vector register's low lane) gets a fresh variable per side, the cut
learns that an iteration is left (`counter ≠ 0`), and the per-iteration growths `m`, `d` come from
the segments from the cut back to it (a fixpoint: the rounding error depends on the accumulators'
bound `N · m`). The checker decides; nothing here is trusted.
-/
namespace NoCompiler.ISA.AArch64.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Approx NoCompiler.FP

/-- How the loop's accumulators are found (the rest of the loop is specified, `ALoopSpec`). -/
structure LoopReq where
  /-- The vector register holding the accumulator. -/
  acc : Nat := 0
  /-- The accumulator's lanes on each side (`1`: the low lane; `2`: a `.2d` (binary32: `.2s`)
      register, `4`: a `.4s` one, one element per lane per iteration, the other side's loop run
      as many times per iteration). -/
  lanesL : Nat := 1
  lanesR : Nat := 1

def ratLean (q : Rat) : String := s!"(({q.num} : Rat) / {q.den})"

def AHint.toLean (H : AHint) : String :=
  "{ ptrs := " ++ listLean (fun (q : Tm × Tm) => s!"({tmLean q.1}, {tmLean q.2})") H.ptrs ++
  s!", c := {H.c}, as := {H.as}, bs := {H.bs}, u := {H.u}, m := {ratLean H.m}, d := {ratLean H.d}" ++
  s!", m0 := {ratLean H.m0}, d0 := {ratLean H.d0}" ++
  (match H.po with
   | some (pl, pr) => s!", po := some ({tmLean pl}, {tmLean pr})"
   | none => "") ++ " }"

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

/-- One iteration's growths at one end: the factor's bound, the lanes' growth, the sums'
    difference's (`lanesStep`). -/
def growth (S : AFull) (L : ALoop) (C : Cut) (θ : Nat → Option Tm) : Option (Rat × Rat × Rat) := do
  let R := loopRng S L C
  let lA ← lanesOf S.dbl θ L.as
  let lB ← lanesOf S.dbl θ L.bs
  let (A, gA, gB, e) ← lanesStep R S.dbl lA lB
  pure (A, max gA gB, e)

def growths (S : AFull) (L : ALoop) (C : Cut) (ps : List (Nat → Option Tm)) : Option (Rat × Rat × Rat) := do
  let gs ← ps.mapM (growth S L C)
  pure (gs.foldl (fun acc g => (max acc.1 g.1, max acc.2.1 g.2.1, max acc.2.2 g.2.2)) (0, 0, 0))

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

/-- The loop's certificate and hints, from the exact inference's one cut; or why not. -/
def approxLoop (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (X : Cert) (S : ASpec)
    (R : LoopReq) : Except String (Cert × AHint) := do
  let some' {α} (o : Option α) (msg : String) : Except String α :=
    match o with | some x => pure x | none => throw msg
  let sp ← some' S.loop "no loop specified"
  let C ← some' (match X.cuts with | [C] => some C | _ => none)
    s!"the loop inference found {X.cuts.length} cuts (one expected)"
  let r ← some' (match sp.n with | .var r => some r | _ => none) "the trip count is not a register"
  let c ← some' ((regVar C.regsL r).orElse fun _ => regVar C.regsR r)
    s!"the cut does not bind the trip-count register x{r} to a variable"
  let ptrs ← sp.arrs.mapM fun q => do
    let rb ← some' (match q.1 with | .var rb => some rb | _ => none) "an array base is not a register"
    let pl ← some' (regTm C.regsL rb) s!"the cut does not bind x{rb} on the left"
    let pr ← some' (regTm C.regsR rb) s!"the cut does not bind x{rb} on the right"
    pure (pl, pr)
  -- a map loop (`ASpec.aout`): the output pointers, a memory per side at the cut, no accumulator
  let po ← match S.aout with
    | none => pure none
    | some A => do
      let rb ← some' (match A with | .var rb => some rb | _ => none) "the output array's base is not a register"
      let pl ← some' (regTm C.regsL rb) s!"the cut does not bind x{rb} on the left"
      let pr ← some' (regTm C.regsR rb) s!"the cut does not bind x{rb} on the right"
      pure (some (pl, pr))
  let isMap := po.isSome
  let fresh := fun (used : List Nat) (k : Nat) =>
    (List.range k).foldl (fun (acc : List Nat) _ => acc ++ [freshVar (used ++ acc)]) []
  -- a variable per 64-bit half of the accumulator; binary32 lanes two per half (`accT`)
  let halves := fun (n : Nat) => if S.dbl || n = 1 then n else (n + 1) / 2
  let items := fun (vs : List Nat) (n : Nat) =>
    if S.dbl || n = 1 then vs.map (fun v => ((v, 0) : Nat × Nat))
    else (List.range n).filterMap fun i => vs[i / 2]?.map (·, i % 2 + 1)
  let as := if isMap then [] else fresh C.vars (halves R.lanesL)
  let bs := if isMap then [] else fresh (C.vars ++ as) (halves R.lanesR)
  let u := max R.lanesL R.lanesR
  if sp.mul % u != 0 then throw s!"{u} elements per iteration: the trip count must be specified a multiple of {u} (--fp-trip-multiple {u})"
  let slot := 64 + 17 * R.acc + 1
  let xl : List (Nat × Tm) := as.zipIdx.map fun (a, i) => (slot + i, Tm.var a)
  let xr : List (Nat × Tm) := bs.zipIdx.map fun (b, i) => (slot + i, Tm.var b)
  -- a floating-point input in a vector register (`ASpec.rng`), kept through the loop: bound to its
  -- entry value on both sides (the cut's check proves it unchanged)
  -- and the low 64 bits of v8–v15 (callee-saved, observed exactly at the return)
  let cs : List Nat := (List.range' 8 8).map fun j => 64 + 17 * j + 1
  let inputs : List Nat := S.rng.filterMap fun p => match p.1 with
    | .var k => if 64 ≤ k then some k else none
    | _ => none
  let keep : List (Nat × Tm) := (inputs ++ cs.filter (· ∉ inputs)).filterMap fun k =>
    if (xl ++ xr).any (·.1 == k) then none else some (k, .var k)
  let live : Tm := .br .bne (.var c) (.lit 0)
  let par : List Tm :=
    if u = 1 then [] else [.br .beq (.rop .and (.var c) (.lit (BitVec.ofNat 64 (u - 1)))) (.lit 0)]
  let C' : Cut := if isMap then
      { C with memRight := some (C.mem + 1), keepMemR := false, xregsL := C.xregsL ++ keep,
               xregsR := C.xregsR ++ keep, facts := C.facts ++ [live] ++ par }
    else { C with
      vars := C.vars ++ as ++ bs, xregsL := xl ++ keep, xregsR := xr ++ keep,
      facts := C.facts ++ [live] ++ par }
  let X' : Cert := { X with cuts := [C'] }
  let H0 : AHint := { ptrs := ptrs, c := c, as := items as R.lanesL, bs := items bs R.lanesR, u := u,
                      m := 0, d := 0, po := po }
  let L0 := sp.withHint H0
  let F := S.toF
  let ps := stepPins X' C' cL DL cR DR
  if ps.isEmpty then throw "no segment from the cut back to it"
  let msg := "an iteration's accumulator is not the previous one plus terms over the elements (or that times a factor of at most 1)"
  let g0 ← some' (growths F L0 C' ps) msg
  let uR : Rat := u
  if g0.1 < 1 && 1 / (1 - g0.1) ≤ (sp.N : Rat) / uR then
    -- a factor below 1: constant bounds, `M0 = g / (1 - A)` (a fixpoint from below, then a
    -- margin) and `D0 = e / (1 - A)`
    let mut m0 : Rat := 0
    for _ in [0:12] do
      let g ← some' (growths F { L0 with m0 := m0 } C' ps) msg
      let m1 := g.2.1 / (1 - g.1)
      if m1 ≤ m0 then break
      m0 := m1
    let m0' := m0 * (1 + 1 / 1024)
    let g ← some' (growths F { L0 with m0 := m0' } C' ps) "no growth bound"
    pure (X', { H0 with m0 := m0', d0 := g.2.2 / (1 - g.1) })
  else
    -- the accumulators' growth per element: a fixpoint from below, then a margin
    let mut m : Rat := 0
    for _ in [0:12] do
      let g ← some' (growths F { L0 with m := m } C' ps) msg
      if g.2.1 / uR ≤ m then break
      m := g.2.1 / uR
    let m' := m * (1 + 1 / 1024)
    let g ← some' (growths F { L0 with m := m' } C' ps) "no growth bound"
    pure (X', { H0 with m := m', d := g.2.2 / uR })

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
    (X : Cert) (S : ASpec) (H : Option AHint) : Bool × List (List (Tm × Bool)) := unsafeBaseIO do
  let r ← IO.mkRef ([] : List (List (Tm × Bool)))
  let ok := checkWithA (decArithWith (recordSearch r)) cL DL eL cR DR eR X S H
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
    (X : Cert) (S : ASpec) (H : Option AHint) : Bool × List (List (Tm × Bool))

/-- `withTable` for `checkAV`: the refutations `checkWithA` asks for (an approximate output is
    not an exact one, so the exact checker would stop before the loop's queries). -/
def withTableA (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert)
    (S : ASpec) (H : Option AHint) : Cert :=
  let ls := subsumeRefs ((refutationsA cL DL eL cR DR eR X S H).2.map shrinkRef)
  let tbl := ls.filterMap proveRef
  { X with table := orderByUse tbl (fun ref => checkWithA (decArithWith ref) cL DL eL cR DR eR X S H),
           search := false }

end NoCompiler.ISA.AArch64.Rel.Approx
