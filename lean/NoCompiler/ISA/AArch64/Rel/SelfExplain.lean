import NoCompiler.ISA.AArch64.Rel.SelfCall
import NoCompiler.ISA.AArch64.Rel.Infer

/-!
# Why `checkS` rejects (Stage 1's report, no soundness role)

`explainS` follows `checkSegC` (Gen/SameCall.lean): from the entry and each cut, both sides'
paths, two ends at a listed callee continued after the call, and every other pair of ends checked
as `checkPair` does; the failing ones in words.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel

/-- A failing pair of ends, in words. -/
def whyPairS (I : NoCompiler.Rel.Gen.Isa) (dec : Path → Tm → Option Bool) (X : Cert)
    (cr : List (Nat × Tm)) (L R : Side) (P : Path) : String :=
  match L.pc, R.pc with
  | none, none =>
    let bad := (X.outs ++ preservedRegs).filter fun (r : Reg) =>
      !eqUnder dec 4 P (NoCompiler.Rel.Gen.get L r) (NoCompiler.Rel.Gen.get R r)
    let mem := NoCompiler.Rel.Gen.memEq I (eqUnder dec 4 P) (some X.zone) L.mem R.mem
    s!"both return; differing registers {bad.map (fun (r : Reg) => r.val)}; memory equal: {mem}"
  | some pL, some pR =>
    if pL == pR && NoCompiler.Rel.Gen.isCallee X pL then
      let bad := (List.range 32).filter fun r =>
        r != I.ra && NoCompiler.Rel.Gen.callIn X preservedRegs I.ra I.sp pL r && !eqUnder dec 4 P (NoCompiler.Rel.Gen.get L r) (NoCompiler.Rel.Gen.get R r)
      let mem := NoCompiler.Rel.Gen.memEq I (eqUnder dec 4 P) none L.mem R.mem
      s!"call of {showPc (some pL)}: differing registers {bad}; memory equal: {mem}; return addresses {tmLean (NoCompiler.Rel.Gen.get L I.ra)} / {tmLean (NoCompiler.Rel.Gen.get R I.ra)}"
    else
    match X.cuts.find? (fun (C : Cut) => C.pcL == pL && C.pcR == pR) with
    | none => "the two sides stop at points that are not a cut pair"
    | some C =>
      let θ := NoCompiler.Rel.Gen.pin C cr L R
      let μ := C.memories L R
      let bl := C.regsL.filter fun (q : Reg × Tm) =>
        !eqUnder dec 4 P (substUsing θ μ q.2) (NoCompiler.Rel.Gen.get L q.1)
      let br := C.regsR.filter fun (q : Reg × Tm) =>
        !eqUnder dec 4 P (substUsing θ μ q.2) (NoCompiler.Rel.Gen.get R q.1)
      let bf := C.facts.filter fun (f : Tm) => dec P (norm (substUsing θ μ f)) != some true
      s!"invariant fails: left regs {bl.map (fun (q : Reg × Tm) => q.1.val)}, right regs {br.map (fun (q : Reg × Tm) => q.1.val)}, facts {bf.length} (slots and memory not itemized)"
  | _, _ => "one side returns while the other stops at a point"

/-- `Gen.explore` (no call contracts) saying where it fails: the pc and why. -/
partial def exploreWhy (I : NoCompiler.Rel.Gen.Isa) (K : NoCompiler.Rel.Gen.Cfg Code Dom) :
    Nat → List (Word × Nat) → Side → Path → Except String (List (Side × Path))
  | 0, _, σ, _ => .error s!"out of fuel at {showPc σ.pc}"
  | fuel + 1, cnt, σ, P =>
    match σ.pc with
    | none => .ok [(σ, P)]
    | some pc =>
      if !K.inDom K.D pc then .error s!"{showPc (some pc)} outside the domain" else
      let go := NoCompiler.Rel.Gen.arriveWith K (fun s path => .ok [(s, path)]) (exploreWhy I K fuel)
      let cap (r : Except String (List (Side × Path))) : Except String (List (Side × Path)) :=
        match r with
        | .ok a => if a.length ≤ NoCompiler.Rel.Gen.pathCap then .ok a else .error s!"more than pathCap ends (at {showPc (some pc)})"
        | e => e
      match I.sym K.c (NoCompiler.Rel.Gen.ldT K (I.memFacts σ.mem) P) pc σ with
      | .stuck =>
        let t (r : Nat) := (tmLean (norm (NoCompiler.Rel.Gen.get σ r))).take 700
        .error s!"stuck at {showPc (some pc)}; x9 {t 9}; x10 {t 10}; path {P.length} facts: {(listLean (fun (q : Tm × Bool) => s!"{tmLean q.1}={q.2}") (P.take 4)).take 900}"
      | .dead => .ok []
      | .next σ' => go cnt σ' P
      | .fork cnd t f =>
        match K.dec P cnd with
        | some true => go cnt t P
        | some false => go cnt f P
        | none =>
          let l := litOf cnd
          match go cnt t ((l.1, l.2) :: P), go cnt f ((l.1, !l.2) :: P) with
          | .ok a, .ok b => cap (.ok (a ++ b))
          | .error e, _ => .error e
          | _, .error e => .error e
      | .cases bs =>
        let rs := bs.filterMap fun (c, σ') =>
          match K.dec P c with
          | some false => none
          | some true => some (go cnt σ' P)
          | none => let l := litOf c; some (go cnt σ' ((l.1, l.2) :: P))
        match rs.find? (fun r => match r with | .error _ => true | _ => false) with
        | some e => e
        | none => cap (.ok (rs.flatMap fun r => match r with | .ok a => a | _ => []))

/-- One segment's failures, continued after calls (`checkSegC`). -/
partial def explainSegS (I : NoCompiler.Rel.Gen.Isa) (dec : Path → Tm → Option Bool) (X : Cert)
    (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (nm : String) :
    Nat → Bool → Bool → List (Nat × Tm) → Side → Side → Path → List String
  | d, stL, stR, cr, σL, σR, P =>
    match NoCompiler.Rel.Gen.sideRun I (NoCompiler.Rel.Gen.cfgC (NoCompiler.Rel.Gen.cfgL I dec X cL DL false) X)
        X.fuel stL σL P with
    | none =>
      let why := match (if stL then exploreWhy I (NoCompiler.Rel.Gen.cfgC (NoCompiler.Rel.Gen.cfgL I dec X cL DL false) X)
          X.fuel [] σL P else .ok []) with
        | .error e => e
        | .ok _ => "?"
      [s!"{nm}: left exploration failed from {showPc σL.pc}: {why}"]
    | some outsL => outsL.flatMap fun oL =>
      match NoCompiler.Rel.Gen.sideRun I (NoCompiler.Rel.Gen.cfgC (NoCompiler.Rel.Gen.cfgR I dec X cR DR false) X)
          X.fuel stR σR oL.2 with
      | none => [s!"{nm}: right exploration failed from {showPc σR.pc} (left end {showPc oL.1.pc})"]
      | some outsR => outsR.flatMap fun oR =>
        match NoCompiler.Rel.Gen.callNext I dec preservedRegs X oL.1 oR.1 oR.2 with
        | some (σL', σR') =>
          match d with
          | d' + 1 => explainSegS I dec X cL DL cR DR s!"{nm} > {showPc oL.1.pc}" d' true true [] σL' σR' oR.2
          | 0 => [s!"{nm}: more calls in a row than callDepth"]
        | none =>
          if NoCompiler.Rel.Gen.checkPair I dec preservedRegs X cr oL.1 oR.1 oR.2 then []
          else [s!"{nm}: left end {showPc oL.1.pc}, right end {showPc oR.1.pc}: {whyPairS I dec X cr oL.1 oR.1 oR.2}"]

/-- Why `checkS F` rejects: the failing segments' pairs of ends (the first `limit`). -/
def explainS (F : Option Nat) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (limit : Nat := 40) : List String :=
  let I := isaS X.same X.self X.pre F
  let dec := decLem X.lemmas (decArithWith (refutesT X.table X.search))
  let entry := explainSegS I dec X cL DL cR DR "entry" NoCompiler.Rel.Gen.callDepth true true []
    (NoCompiler.Rel.Gen.leftS eL) (NoCompiler.Rel.Gen.rightS (NoCompiler.Rel.Gen.selfIn X preservedRegs 30 31) eR) (factsPath X.pre)
  let cuts := X.cuts.flatMap fun C =>
    explainSegS I dec X cL DL cR DR s!"cut {showPc (some C.pcL)}" NoCompiler.Rel.Gen.callDepth C.stepL C.stepR C.carry
      (cutSide false C.pcLo C.regsL C.slotsL C.mem C.xregsL)
      (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory C.xregsR) (factsPath C.facts)
  (entry ++ cuts).take limit

/-- Why the segment of cut `i` of `checkS F` fails (`checkSCut`), on its own. -/
def explainSCut (F : Option Nat) (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (X : Cert) (i : Nat)
    (limit : Nat := 40) : List String :=
  let I := isaS X.same X.self X.pre F
  let dec := decLem X.lemmas (decArithWith (refutesT X.table X.search))
  match X.cuts[i]? with
  | none => []
  | some C =>
    (explainSegS I dec X cL DL cR DR s!"cut {showPc (some C.pcL)}" NoCompiler.Rel.Gen.callDepth C.stepL
      C.stepR C.carry (cutSide false C.pcLo C.regsL C.slotsL C.mem C.xregsL)
      (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory C.xregsR) (factsPath C.facts)).take limit

end NoCompiler.ISA.AArch64.Rel
