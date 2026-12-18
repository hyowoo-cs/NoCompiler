import NoCompiler.ISA.RV64.Rel.Composition.Point
import NoCompiler.ISA.RV64.Rel.Certificate.Refine

open NoCompiler.Logic hiding Cert

/-
Inference with the type checker's types (untrusted): the unary facts of each cut, read off the
types at its two points, and the separation of the signatures' capabilities.

At a cut point the type says, for the registers it types, `r` is `int(e)` (`e` over index
variables), the index variables' constraints, and the capabilities held. The candidates are
what the relational checker can use: the least power-of-two bound of each typed register, the
order between typed registers and the entry registers, and for the capabilities that their
bytes do not wrap and that a writable one misses each other one. A candidate is kept when the
type entails it (`styEntails`, the check the kernel repeats in `uniOkWith`). Unneeded ones are
dropped by `minimize`.
-/
namespace NoCompiler.ISA.RV64.Rel
open NoCompiler.Rel
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed

/-- An index expression as a term: each variable by a register that holds it (a typed register
    at the point, or the entry register of a register variable). -/
def iexprAt (side : Bool) (f : Fn) (S : STy) (e : IExpr) : Option Tm := do
  let ts ← e.terms.mapM fun (k, v) => do
    let a ← match S.regs.find? (fun q => q.2 == IExpr.var v && q.1.val != 0) with
      | some q => some (Tm.hv side q.1.val)
      | none => ((f.regVar ++ f.argEnt).find? (·.2 == v)).map fun q => Tm.var q.1.val
    pure (Tm.rop .mul (.lit (BitVec.ofInt 64 k)) a)
  pure (ts.foldl (fun acc t => .rop .add acc t) (.lit (BitVec.ofInt 64 e.const)))

/-- Byte capabilities as terms. -/

def capCands (tm : IExpr → Option Tm) (cs : List Cap) : List Tm :=
  let bs := capTms tm cs
  bs.map (fun (_, b, l) => nowrapT b l) ++
    bs.zipIdx.flatMap fun ((ex, b, l), i) => bs.zipIdx.filterMap fun ((_, b', l'), j) =>
      if i != j && ex then some (disjRangeT b l b' l') else none

/-- The candidate unary facts at a point of type `S`. -/
def uniCands (side : Bool) (f : Fn) (S : STy) (cap : Bool) : List Tm :=
  let cur := ((S.regs.map (·.1.val)).filter (· != 0)).eraseDups.map (Tm.hv side)
  -- the entry registers of the register variables, and of the parameters no register holds
  -- at the point any more (`argEnt`: named by their entry registers after being overwritten)
  let gone := f.argEnt.filter fun q => !S.regs.any (·.2 == IExpr.var q.2)
  let ent := ((f.regVar ++ gone).map (·.1.val)).eraseDups.map Tm.var
  let atoms := cur ++ ent
  let bounds := cur.flatMap fun x =>
    let le := fun (j : Nat) => Tm.bnot (.br .bltu (.lit (BitVec.ofNat 64 (2 ^ j))) x)
    (((List.range 64).find? fun j => styEntails side f S (le j)).map le).toList
  let rels := cur.flatMap fun x => atoms.flatMap fun y =>
    if x == y then [] else [Tm.br .bltu x y, .bnot (.br .bltu y x)]
  let caps := if cap then capCands (iexprAt side f S) (S.caps.map (·.cap)) else []
  -- the address links of the shared view (milestone 3)
  let links := (PointFact.addrCands side (styView f S)).filter fun t =>
    match t with | .br .beq (.hv ..) _ => true | _ => false
  -- alignment: the largest power of two up to 8 dividing each typed register
  let align := cur.filterMap fun x =>
    [3, 2, 1].findSome? fun j =>
      let t := Tm.br .beq (.rop .and x (.lit (BitVec.ofNat 64 (2 ^ j - 1)))) (.lit 0)
      if styEntails side f S t then some t else none
  bounds ++ align ++ (rels ++ caps ++ links).filter (styEntails side f S)

/-- The unary facts at the cut `(pL, pR)`. -/
def uniAt (side : Bool) (f : Fn) (pc : Word) (cap : Bool) : List Tm :=
  let k := ptOf f pc
  if k < f.size && f.pcOf k == pc then
    match f.tyAt k with
    | some S => uniCands side f S cap
    | none => []
  else []

def uniFor (fL fR : Fn) (cap : Bool) : Bool → Word → List Tm :=
  fun side pc => if side then uniAt true fR pc cap else uniAt false fL pc cap

/-- A segment term over a cut's variables as a unary term at the cut: each cut variable a
    register holds (`regs`) as that register (`hv side r`); the entry registers stay. None for
    memory and the other variables. -/
def atCut (side : Bool) (regs : List (Reg × Tm)) : Tm → Option Tm
  | .var i => if i < 32 then some (.var i)
      else (regs.find? (·.2 == .var i)).map fun q => .hv side q.1.val
  | .lit w => some (.lit w)
  | .blit b => some (.blit b)
  | .rop op a b => return .rop op (← atCut side regs a) (← atCut side regs b)
  | .rwop op a b => return .rwop op (← atCut side regs a) (← atCut side regs b)
  | .uop op a => return .uop op (← atCut side regs a)
  | .sh op a n => return .sh op (← atCut side regs a) n
  | .shw op a n => return .shw op (← atCut side regs a) n
  | .br op a b => return .br op (← atCut side regs a) (← atCut side regs b)
  | .bnot c => return .bnot (← atCut side regs c)
  | _ => none

/-- The point type asked about an undecided condition `c` (query-driven unary facts): at each
    cut, `c` or its negation over the cut's registers, added to the side's unary facts when the
    side's point type entails it (`styEntails`; `uniOkWith` checks them again). -/
def uniAsk (fL fR : Fn) (X : Cert) (c : Tm) : Cert :=
  let ask := fun (side : Bool) (f : Fn) (pc : Word) (regs : List (Reg × Tm)) (known : List Tm) =>
    let k := ptOf f pc
    if k < f.size && f.pcOf k == pc then
      match f.tyAt k with
      | some S => ([c, .bnot c].filterMap (atCut side regs)).filter fun t =>
          !known.contains t && styEntails side f S t
      | none => []
    else []
  { X with cuts := X.cuts.map fun C =>
      { C with uniL := C.uniL ++ (if C.retL then [] else ask false fL C.pcL C.regsL C.uniL),
               uniR := C.uniR ++ ask true fR C.pcR C.regsR C.uniR } }

/-- The separation of a signature's byte capabilities, over the entry registers. -/
def sigCapSeps (σ : Sig) : List Tm :=
  let tm := fun (e : IExpr) => iexprTm σ e
  let bs := capTms tm σ.entryCaps
  (bs.zipIdx.flatMap fun ((ex, b, l), i) => bs.zipIdx.filterMap fun ((_, b', l'), j) =>
    if i != j && ex then some (disjRangeT b l b' l') else none).filter (sigEntails σ)

end NoCompiler.ISA.RV64.Rel

namespace NoCompiler.ISA.RV64.Rel
open NoCompiler.Rel

/-- The conditional branches of a function's region. -/
def branchCount (c : Code) (D : Dom) : Nat :=
  (domPcs D).countP fun pc => match c.instr pc with
    | some (.branch ..) => true
    | _ => false

/-- From proposed certificates (`nocompiler-rel`, untrusted): each with the entry facts `A` added
    to `pre` and to every cut, the facts that are not inductive dropped (Houdini), the first the
    checker accepts; then again with the unary facts `U` at the cuts (when `useU`). A theorem may
    be stated about the result: it is a definite certificate, and its check is what is proved. -/
def pickCert (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (A : List Tm)
    (U : Bool → Word → List Tm) (useU : Bool) (cands : List Cert) (base : Cert) : Cert × Bool :=
  let prep := fun (u : Bool) (X0 : Cert) =>
    houdini { X0 with pre := X0.pre ++ A, cuts := X0.cuts.map fun (C : Cut) =>
      { C with facts := A ++ C.facts, uniL := if u then U false C.pcL else [],
               uniR := if u then U true C.pcR else [] } } cL DL eL cR DR eR 8
  -- with many branches a segment has exponentially many paths: the block-level split of the
  -- certificate (`refineCert`) is tried first, then the certificate as it is
  let many := branchCount cL DL + branchCount cR DR ≥ 6
  let first := fun (u : Bool) => cands.foldl (fun (acc : Cert × Bool) (Y0 : Cert) =>
    if acc.2 then acc else
      let Y := prep u Y0
      let blocks : Option Cert := if many then refineCert cL DL eL cR DR eR Y else none
      match blocks with
      | some Yb => if check cL DL eL cR DR eR Yb then (Yb, true) else (Y, check cL DL eL cR DR eR Y)
      | none => (Y, check cL DL eL cR DR eR Y)) (base, false)
  let r := first false
  if r.2 || !useU then r else first true

end NoCompiler.ISA.RV64.Rel
