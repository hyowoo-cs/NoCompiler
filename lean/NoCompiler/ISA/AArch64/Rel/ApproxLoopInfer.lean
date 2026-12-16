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
  /-- The right loop unrolled: as many of its lanes' elements per iteration, one after the other
      (a scalar accumulator added to `unroll` times, the left loop run `unroll` times). -/
  unroll : Nat := 1
  /-- With `unroll`: the right loop's counter register (its iterations). -/
  ctrR : Option Nat := none
  /-- The right's remainder loop entered also from before its vector loop. -/
  twoEntry : Bool := false
  /-- The left loop's counter when it counts down a copy of the trip count (`mov w8, w1`,
      CMSIS's `arm_mean_f32` keeping the count for the division after the loop). -/
  ctrL : Option Nat := none

def ratLean (q : Rat) : String := s!"(({q.num} : Rat) / {q.den})"

def AHint.toLean (H : AHint) : String :=
  "{ ptrs := " ++ listLean (fun (q : Tm × Tm) => s!"({tmLean q.1}, {tmLean q.2})") H.ptrs ++
  s!", c := {H.c}, as := {H.as}, bs := {H.bs}, u := {H.u}, m := {ratLean H.m}, d := {ratLean H.d}" ++
  s!", m0 := {ratLean H.m0}, d0 := {ratLean H.d0}, rem := {H.rem}" ++
  s!", uX := {H.uX}, mX := {ratLean H.mX}, dX := {ratLean H.dX}" ++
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
  let (A, gA, gB, e) ← lanesStep32 R S.dbl lA lB
  pure (A, max gA gB, e)

def growths (S : AFull) (L : ALoop) (C : Cut) (ps : List (Nat → Option Tm)) : Option (Rat × Rat × Rat) := do
  let gs ← ps.mapM (growth S L C)
  pure (gs.foldl (fun acc g => (max acc.1 g.1, max acc.2.1 g.2.1, max acc.2.2 g.2.2)) (0, 0, 0))

/-- Each arrival at a cut from a cut: the arrival's cut, pins and path. -/
def arrivals (X : Cert) (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) :
    List (Cut × (Nat → Option Tm) × Path) :=
  X.cuts.flatMap fun D =>
    match segEnds X cL DL cR DR (cutSide false D.pcLo D.regsL D.slotsL D.mem D.xregsL)
        (cutSide true (some D.pcR) D.regsR D.slotsR D.rightMemory D.xregsR) (factsPath D.facts)
        D.stepL D.stepR (st := some D) with
    | some es => es.filterMap fun e =>
        (X.cuts.find? fun C => !C.retL && e.1.pc == some C.pcL && e.2.1.pc == some C.pcR).map
          fun C => (C, pin C C.carry e.1 e.2.1, e.2.2)
    | none => []

/-- What an arrival needs of the bounds (`stepOk`'s inequalities solved for them): with the
    merge's extra bounds on both sides or on neither, the growths per element `m`, `d`
    (`.inl`); from none to them (the merge), `mX`, `dX` (`.inr`). -/
def arrivalNeed (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut)
    (θ : Nat → Option Tm) (P : Path) : Option ((Rat × Rat) ⊕ (Rat × Rat)) := do
  let R := loopRng S L C
  let tc ← θ L.c
  let u' : Nat := if eqUnder dec 4 P (.rop .add tc (.lit (BitVec.ofNat 64 L.u))) (.var L.c) then L.u else 1
  let uR : Rat := u'
  let xo := L.xOld dec P 1 == 1
  let xn := L.xNew dec C 1 == 1
  if xo && !xn then none
  let merge := !xo && xn
  let lanes : Option (Rat × Rat × Rat × Rat) := do
    let lA ← lanesOf S.dbl θ L.as
    let lB ← lanesOf S.dbl θ L.bs
    lanesStep32 R S.dbl lA lB
  match lanes with
  | some (A, gA, gB, e) =>
    let g := max gA gB
    if merge then pure (.inr (A * L.M0 + g - L.M0 - uR * L.m, A * L.D0 + e - L.D0 - uR * L.d))
    else pure (.inl ((A * L.M0 + g - L.M0) / uR, (A * L.D0 + e - L.D0) / uR))
  | none =>
    let zs := L.zOld dec P
    let (oA, tA) ← soleOf S.dbl θ zs L.as
    let (oB, tB) ← soleOf S.dbl θ zs L.bs
    let (rA, xA, eA) ← soleB R S.dbl oA (L.l0 S.dbl tA)
    let (rB, xB, eB) ← soleB R S.dbl oB (L.l0 S.dbl tB)
    if !rA.isPerm rB then none
    let cm := fun (K : Nat) (x : Rat) =>
      (K : Rat) * L.M0 + ((K - 1 : Nat) : Rat) * ((L.N : Rat) * L.m) + x - L.M0
    let cM := max (cm oA.length (xA + eA)) (cm oB.length (xB + eB))
    if merge then pure (.inr (cM - uR * L.m, eA + eB - uR * L.d))
    else if oA.length ≤ 1 && oB.length ≤ 1 then pure (.inl (cM / uR, (eA + eB) / uR))
    else none

/-- Why `arrivalNeed` has no answer for an arrival: its first failing part (the report's `why`). -/
def arrivalWhy (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut)
    (θ : Nat → Option Tm) (P : Path) : String := Id.run do
  let R := loopRng S L C
  let at_ := s!"the arrival at ({C.pcL}, {C.pcR})"
  if (θ L.c).isNone then return s!"{at_}: the counter unbound"
  if L.xOld dec P 1 == 1 && L.xNew dec C 1 != 1 then return s!"{at_}: the merge undone"
  let some lA := lanesOf S.dbl θ L.as | return s!"{at_}: the left accumulator lanes unbound"
  let some lB := lanesOf S.dbl θ L.bs | return s!"{at_}: the right accumulator lanes unbound"
  let lA := p32 S.dbl lA
  let lB := p32 S.dbl lB
  let why := match lanesB R S.dbl lA, lanesB R S.dbl lB with
    | none, _ => s!"the left's next value not the previous one plus terms (lanesB): {lA.map fun (p : Tm × Tm) => ((NoCompiler.Rel.tmLean p.2).take 600).toString}"
    | _, none => s!"the right's next value not the previous one plus terms (lanesB): {lB.map fun (p : Tm × Tm) => ((NoCompiler.Rel.tmLean p.2).take 600).toString}"
    | some (rA, _, _), some (rB, _, _) =>
      if rA.isPerm rB then "lanesStep (factor)" else
        s!"the rests differ: left {rA.length} monomials, right {rB.length}; left {lA.map fun (p : Tm × Tm) => ((NoCompiler.Rel.tmLean p.2).take 600).toString} right {lB.map fun (p : Tm × Tm) => ((NoCompiler.Rel.tmLean p.2).take 600).toString}"
  return s!"{at_}: {why}"

/-- Whether a register's term at a cut mentions variable `v`. -/
def mentions (v : Nat) : Tm → Bool
  | .var w => w == v
  | .rop _ a b => mentions v a || mentions v b
  | _ => false

/-- A mask in a register's term (`n & ~(u - 1)`: the vector loop's elements). -/
def andPart : Tm → Option (Tm × Tm)
  | .rop .and a b => some (a, b)
  | .rop _ a b => (andPart a).orElse fun _ => andPart b
  | _ => none

/-- `propose` with `rounds` sampling rounds. -/
def proposeR (rounds : Nat) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X0 : Cert) : Cert :=
  let ss := samples X0 cL DL eL cR DR eR rounds 24
  let cuts1 := X0.cuts.zipIdx.map fun (C, i) =>
    let (rL, rR, sL, sR, vars, bR, ints, rels) := invOf X0.zone (ss.filter (·.cut == i))
    { C with vars := vars, regsL := rL, regsR := rR, slotsL := sL, slotsR := sR, baseR := bR,
             facts := candFacts ints X0.pre
               (((rL ++ rR).filter fun (q : Reg × Tm) => q.2 != .var q.1.val).map (·.2) ++
                 (sL ++ sR).map (·.2.2)) ++ rels }
  houdini { X0 with cuts := cuts1 } cL DL eL cR DR eR 8

/-- A loop against a vector loop with a scalar remainder on the right (`kL` left iterations per
    vector iteration): two cuts at the left loop's head, one at each right loop's head. The
    vector counter is bound as `c - n + (n & ~(u - 1))` (linear in the mask, the checker's
    arithmetic), and at the remainder's cut each right register the inference left free is bound
    to the first of the left's terms at the vector cut (the counter, the pointers) that holds at
    every arrival there (`fits`). -/
def remCert (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (base : Cert)
    (kL : Nat) (twoEntry : Bool := false) : Option Cert := do
  let (hl, hv, hr) ← match loopCands cL DL, loopCands cR DR with
    | [hl :: _], [hv :: _, hr :: _] => some (hl, hv, hr)
    | _, _ => none
  let A : Cut := { pcL := hl, pcR := hv, kL := kL, kR := 1, k0L := 1, mem := 1 }
  -- the remainder loop entered also before the vector loop (all the elements, one per
  -- iteration)
  -- (a segment from the remainder's cut is one element on each side, `kSL`/`kSR`)
  let B : Cut := if twoEntry then
      { pcL := hl, pcR := hr, kL := kL, kR := 1, kSL := 1, kSR := 1, k0L := 1, k0R := 1, mem := 1 }
    else { pcL := hl, pcR := hr, kL := kL, kR := 1, kSL := 1, kSR := 1, k0L := 1, mem := 1 }
  let X0 := { base with cuts := [A, B] }
  -- (with a second entry the bare cuts leave the counters unrelated, so some ends pair only
  -- under the facts `propose` finds: the check decides)
  guard (twoEntry || endsAlign X0 cL DL eL cR DR eR)
  -- `propose` (Infer.lean) with fewer sampling rounds for eight elements per iteration: the
  -- samples only propose candidates (`houdini` keeps the inductive ones), and the third round's
  -- segments, from states after two wide iterations, took most of stage 1 (addrem8: 78 of 148 s)
  let X1 := if kL ≥ 8 then proposeR 2 cL DL eL cR DR eR X0 else propose cL DL eL cR DR eR X0
  let (A1, B1) ← match X1.cuts with | [a, b] => some (a, b) | _ => none
  let c ← A1.vars.head?
  let vecR := fun (q : Reg × Tm) =>
    if mentions c q.2 then
      match andPart q.2 with
      | some (n, m) => (q.1, Tm.rop .add (.rop .sub (.var c) n) (.rop .and n m))
      | none => q
    else q
  let A2 := { A1 with regsR := A1.regsR.map vecR }
  let X2 := { X1 with cuts := [A2, B1] }
  let ends := (segEnds X2 cL DL cR DR (entrySide eL) (X2.rightEntry eR) (factsPath X2.pre)
      (entry := true)).getD [] ++
    (segEnds X2 cL DL cR DR (cutSide false A2.pcLo A2.regsL A2.slotsL A2.mem A2.xregsL)
      (cutSide true (some A2.pcR) A2.regsR A2.slotsR A2.rightMemory A2.xregsR) (factsPath A2.facts)
      A2.stepL A2.stepR).getD []
  let atB := ends.filter fun e => e.1.pc == some B1.pcL && e.2.1.pc == some B1.pcR
  let fits := fun (r : Nat) (t : Tm) => !atB.isEmpty && atB.all fun e =>
    eqUnder decInfer 4 e.2.2 (substUsing (pin B1 B1.carry e.1 e.2.1) (fun _ => none) t) (get e.2.1 r)
  let cands := (A2.regsL.map (·.2)).eraseDups
  let regsR := B1.regsR.map fun q =>
    match q.2 with
    | .var v =>
      if v == c then q else
      match cands.find? (fits q.1.val) with
      | some t => (q.1, t)
      | none => q
    | _ => q
  let used := (B1.regsL ++ regsR).filterMap fun q => match q.2 with | .var v => some v | _ => none
  let B2 := { B1 with regsR := regsR, vars := B1.vars.filter fun v => v == c || used.contains v }
  pure { X1 with cuts := [A2, B2] }

/-- The exact inference's cut at the loop's head on each side (the back edge's target: a
    segment from it runs a whole iteration, the comparison and the branch included), with its
    registers and facts (`propose`); or a vector loop's and its remainder's (`remCert`). -/
def headCert (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (base : Cert)
    (kL kR : Nat := 1) (twoEntry : Bool := false) (single : Bool := true) : Cert :=
  -- a vector loop and its remainder against one loop: the two cuts at once (one cut leaves the
  -- remainder loop uncut, its paths explored to the fuel: not tried when `single` is false)
  match (if kL > 1 && (loopCands cL DL).length == 1 && (loopCands cR DR).length == 2 then
    remCert cL DL eL cR DR eR base kL twoEntry else none) with
  | some X => X
  | none =>
  if !single then base else
  match (loopCands cL DL).head?.bind List.head?, (loopCands cR DR).head?.bind List.head? with
  | some hL, some hR =>
    -- a side run twice per segment reaches the head from the entry after none of its iterations
    let C : Cut := { pcL := hL, pcR := hR, kL := kL, kR := kR, mem := 1,
                     k0L := if kL > 1 then 1 else 0, k0R := if kR > 1 then 1 else 0 }
    let X := { base with cuts := [C] }
    if endsAlign X cL DL eL cR DR eR then propose cL DL eL cR DR eR X
    else if kL > 1 then (remCert cL DL eL cR DR eR base kL).getD base
    else base
  | _, _ => base

/-- The loop's certificate and hints, from the exact inference's one cut; or why not. -/
def approxLoop (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (X : Cert) (S : ASpec)
    (R : LoopReq) (eL eR : Word := 0) : Except String (Cert × AHint) := do
  let some' {α} (o : Option α) (msg : String) : Except String α :=
    match o with | some x => pure x | none => throw msg
  let sp ← some' S.loop "no loop specified"
  let (C, Bo) ← match X.cuts with
    | [C] => pure (C, none)
    | [C, B] => pure (C, some B)
    | cs => throw s!"the loop inference found {cs.length} cuts (one, or a vector loop's and its remainder's, expected)"
  let rem := Bo.isSome
  let r ← some' (match sp.n with | .var r => some r | _ => none) "the trip count is not a register"
  -- (the trip count's register unchanged by the loop, bound to its entry value: the left's
  -- counter, a copy of it, `ctrL`)
  let c0 := (regVar C.regsL r).orElse fun _ => regVar C.regsR r
  let rc := match c0, R.ctrL with
    | some v, some k => if v < 32 then k else r
    | none, some k => k
    | _, none => r
  let c ← some' ((regVar C.regsL rc).orElse fun _ => regVar C.regsR rc)
    s!"the cut does not bind the counter x{rc} to a variable"
  -- the right's pointer: the same register, or (a copy moved instead, as before a vector loop)
  -- the register holding the left's pointer term
  let rightPtr := fun (rb : Nat) (pl : Tm) => do
    let pr ← some' (regTm C.regsR rb) s!"the cut does not bind x{rb} on the right"
    if mentions c pr then pure pr
    else pure ((C.regsR.find? fun q => q.2 == pl).map (·.2) |>.getD pr)
  let ptrs ← sp.arrs.mapM fun q => do
    let rb ← some' (match q.1 with | .var rb => some rb | _ => none) "an array base is not a register"
    let pl ← some' (regTm C.regsL rb) s!"the cut does not bind x{rb} on the left"
    let pr ← rightPtr rb pl
    pure (pl, pr)
  -- a map loop (`ASpec.aout`): the output pointers, a memory per side at the cut, no accumulator
  let po ← match S.aout with
    | none => pure none
    | some A => do
      let rb ← some' (match A with | .var rb => some rb | _ => none) "the output array's base is not a register"
      let pl ← some' (regTm C.regsL rb) s!"the cut does not bind x{rb} on the left"
      let pr ← rightPtr rb pl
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
  let u := max R.lanesL R.lanesR * R.unroll
  if rem && !(u == 2 || u == 4 || u == 8) then
    throw "a vector loop with a scalar remainder: 2, 4 or 8 elements per iteration"
  if !rem && sp.mul % u != 0 then throw s!"{u} elements per iteration: the trip count must be specified a multiple of {u} (--fp-trip-multiple {u})"
  -- the `i`-th 64-bit half of the accumulator: the registers from `acc` on, two halves each (8
  -- binary32 lanes: two .4s registers, clang -O3)
  let slot := fun (i : Nat) => 64 + 17 * (R.acc + i / 2) + 1 + i % 2
  let xl : List (Nat × Tm) := as.zipIdx.map fun (a, i) => (slot i, Tm.var a)
  let xr : List (Nat × Tm) := bs.zipIdx.map fun (b, i) => (slot i, Tm.var b)
  -- at a reduction's remainder cut the lanes are merged into the first: the halves past the
  -- first register's are bound to its high half, `+0` there (`faddp s0` and the scalar
  -- operations clear it), the second register left as it is
  let xlB : List (Nat × Tm) := as.zipIdx.map fun (a, i) => (slot (if i < 2 then i else 1), Tm.var a)
  let xrB : List (Nat × Tm) := bs.zipIdx.map fun (b, i) => (slot (if i < 2 then i else 1), Tm.var b)
  -- a floating-point input in a vector register (`ASpec.rng`), kept through the loop: bound to its
  -- entry value on both sides (the cut's check proves it unchanged)
  -- and the low 64 bits of v8–v15 (callee-saved, observed exactly at the return)
  let cs : List Nat := (List.range' 8 8).map fun j => 64 + 17 * j + 1
  let inputs : List Nat := S.rng.filterMap fun p => match p.1 with
    | .var k => if 64 ≤ k then some k else none
    | _ => none
  let keep : List (Nat × Tm) := (inputs ++ cs.filter (· ∉ inputs)).filterMap fun k =>
    if (xl ++ xr).any (·.1 == k) then none else some (k, .var k)
  -- a right vector register set from the inputs before the loop (`dup v1.2s, v0.s[0]`, a scalar
  -- input broadcast): bound at the loop's cut to its value at the entry's arrivals, a term over
  -- the inputs' entry values (the cut's check proves it kept by an iteration)
  let entR : List Side := ((segEnds X cL DL cR DR (entrySide eL) (X.rightEntry eR) (factsPath X.pre)
      (entry := true)).getD []).filterMap fun e =>
    if e.1.pc == some C.pcL && e.2.1.pc == some C.pcR then some e.2.1 else none
  let dupR : List (Nat × Tm) := ((List.range 32).flatMap fun j => [64 + 17 * j + 1, 64 + 17 * j + 2]).filterMap fun k =>
    if (keep ++ xl ++ xr).any (·.1 == k) then none else
    match entR.head? with
    | some σ =>
      let t := σ.regs k
      if t != .var k && !(tmVars t).isEmpty && (tmVars t).all inputs.contains &&
          entR.all (fun σ' => σ'.regs k == t) then some (k, t) else none
    | none => none
  let live : Tm := .br .bne (.var c) (.lit 0)
  let par : List Tm :=
    if u = 1 then []
    else if rem then
      [.bnot (.br .beq (.var c) (.rop .sub sp.n (.rop .and sp.n (.lit (BitVec.ofNat 64 (2 ^ 64 - u)))))),
       .br .beq (.rop .and (.rop .sub (.var c) sp.n) (.lit (BitVec.ofNat 64 (u - 1)))) (.lit 0),
       -- the remainder is left (with the two above, a vector iteration has its `u` elements:
       -- `remLive`)
       .br .bgeu (.var c) (.rop .sub sp.n (.rop .and sp.n (.lit (BitVec.ofNat 64 (2 ^ 64 - u)))))]
    else [.br .beq (.rop .and (.var c) (.lit (BitVec.ofNat 64 (u - 1)))) (.lit 0)]
  let mapCut := fun (C : Cut) (fs : List Tm) (xs : List (Nat × Tm)) =>
    { C with memRight := some (C.mem + 1), keepMemR := false, xregsL := C.xregsL ++ keep,
             xregsR := C.xregsR ++ keep ++ xs, facts := C.facts ++ [live] ++ fs }
  -- the counter at most the trip count's bound (an entry fact, `loopFacts`): with a 32-bit
  -- counter the step's `c - 1` is the low word's
  let cle : List Tm := if sp.N < 2 ^ 64 then [.bnot (.br .bltu (.lit (BitVec.ofNat 64 sp.N)) (.var c))] else []
  -- an unrolled right loop counting its iterations (`n >> 2`): each right register bound to a
  -- variable of its own counts `u` elements per iteration, `u · v = c`, at most `N` (the trip
  -- count a multiple of `u`, so no remainder is left)
  let leftVs : List Nat := C.regsL.filterMap fun q => match q.2 with | .var v => some v | _ => none
  let ctrsR : List Nat := if u ≤ 1 || rem then [] else
    match R.ctrR.bind (regVar C.regsR) with
    | some v => if v != c && !leftVs.contains v then [v] else []
    | none => []
  let ufs : List Tm := ctrsR.flatMap fun v =>
    [.br .beq (.rop .mul (.lit (BitVec.ofNat 64 u)) (.var v)) (.var c),
     .bnot (.br .bltu (.lit (BitVec.ofNat 64 sp.N)) (.var v))]
  -- with a second entry into the remainder loop: each left pointer `w · (n - c)` bytes on from
  -- its base (a 32-bit counter is no affine term the samples relate to the pointers)
  let wB : Tm := .lit (BitVec.ofNat 64 S.w)
  let done : Tm := .rop .mul wB (.rop .sub sp.n (.var c))
  -- a map loop whose pointers the samples did not relate to the counter (a 32-bit counter,
  -- `subs w3, w3, #1`: no affine term): the same pointer facts, and the right registers bound to
  -- fresh variables rebound below (`rebindR`)
  let unrel := isMap && ptrs.any (fun pp => !mentions c pp.1)
  let pfs : List Tm := if !(R.twoEntry || unrel) then [] else
    (sp.arrs.zip ptrs).map (fun (q, pp) => .br .beq pp.1 (.rop .add q.1 done)) ++
    (match S.aout, po with
     | some A, some (pl, _) => [.br .beq pl (.rop .add A done)]
     | _, _ => []) ++
    -- the count is not 0 (the loop is entered), a premise of `maskVec` at the remainder's cut
    (if (unrel || !isMap) && rem then [.bnot (.br .beq sp.n (.lit 0))] else [])
  let C' : Cut := if isMap then mapCut C (par ++ cle ++ ufs ++ pfs) dupR
    else { C with
      vars := C.vars ++ as ++ bs, xregsL := xl ++ keep, xregsR := xr ++ keep,
      facts := C.facts ++ [live] ++ par ++ cle ++ ufs ++ pfs }
  -- with `unrel`: each right register bound to a variable of its own (the right's element
  -- counter, a pointer copy) bound instead to the first left term at the cut equal to it at every
  -- arrival (from the entry and from the cut, under its facts); facts over the variables left
  -- unbound dropped
  let remLems : List Hint := if rem then
      [{ lem := .maskRem, args := [sp.n, .lit (BitVec.ofNat 64 (2 ^ 64 - u))] },
       { lem := .maskLow, args := [sp.n, .lit (BitVec.ofNat 64 (2 ^ 64 - u))] },
       { lem := .maskVec, args := [sp.n, .lit (BitVec.ofNat 64 (2 ^ 33 - u))] },
       { lem := .mask32Eq, args := [sp.n, .lit (BitVec.ofNat 64 (2 ^ 64 - u))] }] else []
  -- with a remainder the vector loop's element counter is `c - r`
  let rT : Tm := .rop .sub sp.n (.rop .and sp.n (.lit (BitVec.ofNat 64 (2 ^ 64 - u))))
  -- each right register of `Cx` bound to a variable of its own (an element counter, a pointer
  -- copy) bound instead to the first candidate equal to it at every arrival at `Cx` (from the
  -- entry and from each cut, `Cx` included, under their facts: an inductive check); facts over
  -- the variables left unbound dropped
  let rebind := fun (others : List Cut) (Cx : Cut) (extra : List Tm) =>
    let usedL : List Nat := Cx.regsL.filterMap fun (q : Reg × Tm) => match q.2 with
      | .var v => some v | _ => none
    let cands : List Tm := (Cx.regsL.map (fun (q : Reg × Tm) => q.2)).eraseDups ++ extra
    let keepV0 := fun (regsR : List (Reg × Tm)) (v : Nat) =>
      usedL.contains v || v < 32 || (as ++ bs).contains v ||
        regsR.any (fun (q : Reg × Tm) => q.2 == .var v)
    let fresh := fun (regsR : List (Reg × Tm)) => regsR.filterMap fun (q : Reg × Tm) =>
      match q.2 with
      | .var v => if 1000 ≤ v && !Cx.vars.contains v then some v else none
      | _ => none
    let mk := fun (regsR : List (Reg × Tm)) =>
      { Cx with regsR := regsR, vars := Cx.vars.filter (keepV0 regsR) ++ fresh regsR,
                facts := Cx.facts.filter fun t => (tmVars t).all (keepV0 regsR) }
    let holds := fun (Cy : Cut) (r : Nat) (t : Tm) =>
      let X2 : Cert := { X with cuts := Cy :: others }
      let ends : List (NoCompiler.Rel.Side × NoCompiler.Rel.Side × Path) :=
        (segEnds X2 cL DL cR DR (entrySide eL) (X2.rightEntry eR) (factsPath X2.pre) (entry := true)).getD [] ++
        X2.cuts.flatMap fun (D : Cut) =>
          (segEnds X2 cL DL cR DR (cutSide false D.pcLo D.regsL D.slotsL D.mem D.xregsL)
            (cutSide true (some D.pcR) D.regsR D.slotsR D.rightMemory D.xregsR)
            (factsPath D.facts) D.stepL D.stepR (st := some D)).getD []
      let atC := ends.filter fun (e : NoCompiler.Rel.Side × NoCompiler.Rel.Side × Path) =>
        e.1.pc == some Cy.pcL && e.2.1.pc == some Cy.pcR
      !atC.isEmpty && atC.all fun (e : NoCompiler.Rel.Side × NoCompiler.Rel.Side × Path) =>
        eqUnder (decLem remLems decInfer) 4 e.2.2
          (substUsing (pin Cy Cy.carry e.1 e.2.1) (fun _ => none) t) (get e.2.1 r)
    let regsR := Cx.regsR.foldl (fun (acc : List (Reg × Tm)) (q : Reg × Tm) =>
      let try1 := fun (t : Tm) => acc.map fun (p : Reg × Tm) => if p.1 == q.1 then (p.1, t) else p
      match q.2 with
      | .var v =>
        if v < 32 then acc else
        if usedL.contains v then
          -- a left variable: kept if it holds at every arrival, else as below
          if holds (mk acc) q.1.val (.var v) then acc else
          match cands.find? (fun t => holds (mk (try1 t)) q.1.val t) with
          | some t => try1 t
          | none =>
            let w := 1000 + q.1.val
            let acc' := try1 (.var w)
            if holds (mk acc') q.1.val (.var w) then acc' else acc
        else
        match cands.find? (fun t => holds (mk (try1 t)) q.1.val t) with
        | some t => try1 t
        | none => acc
      | t0 =>
        -- a binding over the cut's variables (from the samples) that does not hold at every
        -- arrival: the first candidate that does, else a variable of its own (a register the
        -- remaining segments do not read alike, e.g. a pointer the scalar loop leaves)
        if (tmVars t0).all (· < 32) || holds (mk acc) q.1.val t0 then acc else
        match cands.find? (fun t => holds (mk (try1 t)) q.1.val t) with
        | some t => try1 t
        | none =>
          let v := 1000 + q.1.val
          let acc' := try1 (.var v)
          if holds (mk acc') q.1.val (.var v) then acc' else acc) Cx.regsR
    mk regsR
  let remT : Tm := rT
  -- the remainder's cut: one element per segment from it (`kSL`/`kSR`, the checker's one-element
  -- step), at most the remainder left (with a second entry, at most `n`)
  let B' := Bo.map (fun B =>
    let B1 := { B with kR := 1, kSL := 1, kSR := 1 }
    let fs : List Tm := [if R.twoEntry then .br .bgeu sp.n (.var c) else .br .bgeu remT (.var c)] ++ pfs
    if isMap then mapCut B1 fs []
    -- a reduction: the accumulators as at the vector loop's cut, fewer than `u` elements left
    -- (the lanes merged before, `ALoop.uX`)
    else { B1 with
      vars := B1.vars ++ as ++ bs, xregsL := xlB ++ keep, xregsR := xrB ++ keep,
      facts := B1.facts ++ [live] ++ cle ++ [.br .bltu (.var c) (.lit (BitVec.ofNat 64 u))] ++ fs })
  -- (a reduction with a remainder likewise: its vector counter)
  -- (clang -O3 keeps a map loop's pointers 16 bytes ahead, `ldp q0, q1, [x15, #-16]`; an
  -- unrolled reduction's one element ahead, `ldur s1, [x12, #-4]; ldr s1, [x12], #8`, CMSIS's
  -- `arm_mean_f32` at -O3)
  -- (a reduction over two .4s registers likewise 16 bytes, `ldp q2, q3, [x12, #-16]`)
  let offs : List Nat := if isMap then [16] else
    if R.unroll > 1 || 8 ≤ R.lanesR then [if S.dbl then 8 else 4, 16] else []
  let ahead : List Tm := offs.flatMap fun off =>
    (ptrs.map (·.1) ++ (po.map (·.1)).toList).map (fun pl => .rop .add pl (.lit (BitVec.ofNat 64 off)))
  let C' : Cut := if !(unrel || rem && !isMap) then C' else
    rebind B'.toList C' ((if rem then [.rop .sub (.var c) rT] else []) ++ ahead)
  -- a right pointer bound to a left one bytes ahead (`offs`): the right's pointer is the left's
  let isAhead := fun (pl : Tm) => offs.any fun off =>
    C'.regsR.any (·.2 == .rop .add pl (.lit (BitVec.ofNat 64 off)))
  let ptrs := ptrs.map fun (pl, pr) => if isAhead pl then (pl, pl) else (pl, pr)
  let po := po.map fun (pl, pr) => if isAhead pl then (pl, pl) else (pl, pr)
  -- the remainder cut's right registers the inference left free (a second entry, or a 32-bit
  -- left counter), bound the same way, the counter also as `c` and `n - c`
  let B' := match B' with
    | some B1 => if R.twoEntry || unrel then
        some (rebind [C'] B1 [.var c, .rop .sub sp.n (.var c)]) else some B1
    | none => none
  let X' : Cert := { X with
    -- at the remainder's cut: the vector loop's remainder, or (a second entry: too few elements,
    -- or the arrays overlapping, `x1 - x0 < 16`) all of them, the scalar loop run alone
    cuts := [C'] ++ B'.toList,
    lemmas := X.lemmas ++ remLems }
  let H0 : AHint := { ptrs := ptrs, c := c, as := items as R.lanesL, bs := items bs R.lanesR, u := u,
                      m := 0, d := 0, po := po, rem := rem, uX := if rem && !isMap then u else 0 }
  let L0 := sp.withHint H0
  let F := S.toF
  if rem && !isMap then do
    -- the bounds from every arrival at a cut from a cut, a fixpoint from below, then a margin
    let dec := decLem remLems decInfer
    let arr := arrivals X' cL DL cR DR
    if arr.isEmpty then throw "no segment from a cut to a cut"
    let msg := "an iteration's accumulators: neither additive (lanesStep) nor one lane next (soleStep)"
    let mut b : Rat × Rat × Rat × Rat := (0, 0, 0, 0)
    for _ in [0:16] do
      let L := { L0 with m := b.1, d := b.2.1, mX := b.2.2.1, dX := b.2.2.2 }
      let ns ← arr.mapM fun (C, θ, P) =>
        some' (arrivalNeed dec F L C θ P) s!"{msg}; {arrivalWhy dec F L C θ P}"
      let m := ns.foldl (fun a n => match n with | .inl q => max a q.1 | .inr _ => a) b.1
      let d := ns.foldl (fun a n => match n with | .inl q => max a q.2 | .inr _ => a) b.2.1
      let mX := ns.foldl (fun a n => match n with | .inr q => max a q.1 | .inl _ => a) b.2.2.1
      let dX := ns.foldl (fun a n => match n with | .inr q => max a q.2 | .inl _ => a) b.2.2.2
      let b' := (m, d, mX, dX)
      if b' == b then break
      b := b'
    let k : Rat := 1 + 1 / 1024
    return (X', { H0 with m := b.1 * k, d := b.2.1 * k, mX := b.2.2.1 * k, dX := b.2.2.2 * k })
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
