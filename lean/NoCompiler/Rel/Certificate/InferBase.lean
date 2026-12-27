import NoCompiler.Rel.Checker.Smt
import NoCompiler.Rel.Checker.Gen.Check
import NoCompiler.Typed.Checker.State
import NoCompiler.Rel.Checker.SigHyps

/-! ISA-independent pieces of certificate inference (untrusted: they only propose, the checker
decides): loop-cut choices, symbolic samples, affine solving modulo 2^64, refutation tables
(shrinking, subsumption, ordering by use, proving an entry), and printing terms as Lean. Used by
the RV64, AArch64 and Armv7EM inference. -/

namespace NoCompiler.Rel

instance : Inhabited Cut := ⟨{ pcL := 0, pcR := 0 }⟩

/-- Choices of one cut point per loop pair, the loop heads first. -/
def cutChoices (cs : List (List Word × List Word)) : List (List (Word × Word)) :=
  let per := cs.map fun (a, b) =>
    let ps := a.flatMap fun x => b.map fun y => (x, y)
    let idx := fun (p : Word × Word) => a.idxOf p.1 + b.idxOf p.2
    (ps.toArray.qsort (fun p q => idx p < idx q)).toList
  (per.foldr (fun opts acc => (opts.flatMap fun o => acc.map (o :: ·)).take 32) [[]])

structure Sample where
  cut : Nat
  L : Side
  R : Side
  P : Path

def cutIdx (X : Cert) (σL σR : Side) : Option Nat :=
  match σL.pc, σR.pc with
  | some pL, some pR => X.cuts.findIdx? fun C => C.pcL == pL && C.pcR == pR
  | _, _ => none

/-- Each unknown of a solution replaced by the first of its low `j` bits sign-extended
    (`j = 1, 2, …`) that still solves every row: the samples may fix a coefficient only modulo a
    power of two (a pointer always 16·k bytes on: `1` and `2^60 + 1` fit alike), and the smallest
    one is the one that also holds off the samples. -/
def canonMod (n : Nat) (rows : List (Array Word)) (x : Array Word) : Array Word := Id.run do
  let fits := fun (y : Array Word) => rows.all fun r =>
    (List.range n).foldl (fun s i => s + r.getD i 0 * y.getD i 0) 0 == r.getD n 0
  -- magnitude as a signed word
  let mag := fun (c : Word) => if c.msb then (-c).toNat else c.toNat
  let mut y := x
  for i in [0:n] do
    let c := y.getD i 0
    -- only a large coefficient (a small one is what the code computes)
    if mag c < 2 ^ 32 then continue
    let found := (List.range 63).findSome? fun j =>
      let c' : Word := BitVec.signExtend 64 (c.setWidth (j + 1))
      if c' == c then none else
      let y1 := y.set! i c'
      if fits y1 then some y1 else
      -- with another unknown making up for the change (`(2^60 + 1)·(v − x1)` for `v − x1`)
      (List.range n).findSome? fun k =>
        if k == i then none else
        [c' - c, c - c'].findSome? fun d =>
          let ck := y.getD k 0
          let y2 := y1.set! k (ck - d)
          if mag (ck - d) ≤ mag ck && fits y2 then some y2 else none
    match found with
    | some y' => y := y'
    | none => pure ()
  return y

/-- Express `target k` as `D + Σ c_q · basis_q k` for every sample `k`, with a fixed linear
    form `D` (a term over the entry values): the coefficients and `D` (with `canon`, each the
    smallest that fits, `canonMod`). -/
def affine (basis : List (List LinW)) (target : List LinW) (canon : Bool := false) :
    Option (List Word × LinW) := do
  let atoms : List Tm := ((target ++ basis.flatten).flatMap fun l => l.ts.map (·.2)).eraseDups
  let slots : List (Option Tm) := none :: atoms.map some
  let nb := basis.length
  let n := nb + slots.length
  let rows := (List.range target.length).flatMap fun k =>
    slots.zipIdx.map fun (a, j) =>
      let cs := basis.map fun b => coeffOf (b.getD k ⟨0, []⟩) a
      let ds := (List.range slots.length).map fun j' => if j' = j then (1 : Word) else 0
      (cs ++ ds ++ [coeffOf (target.getD k ⟨0, []⟩) a]).toArray
  let x ← solveMod n rows
  let x := if canon then canonMod n rows x else x
  let D : LinW := (atoms.zipIdx.foldl (fun acc (t, j) => acc.add ((LinW.atom t).smul (x.getD (nb + 1 + j) 0)))
    (.lit (x.getD nb 0)))
  pure (x.toList.take nb, D)

def lvar (r : Nat) : Nat := 32 + r
def rvar (r : Nat) : Nat := 64 + r

def combo (vs : List Nat) (cs : List Word) (D : LinW) : Tm :=
  ((vs.zip cs).foldl (fun acc (v, c) => acc.add ((LinW.atom (.var v)).smul c)) D).toTm

/-- A refuted list of literals made minimal: each literal dropped when the rest is still refuted
    (the kernel then checks a smaller query; `refutesT` takes an entry for any of its supersets). -/
def shrinkRef (L : List (Tm × Bool)) : List (Tm × Bool) := Id.run do
  let mut K := L
  for q in L.reverse do
    let K' := K.erase q
    if refutesSMT K' then K := K'
  return K

/-- The refuted literal lists without the ones another refutes (a table entry is used for any
    query whose literals include its own, `refutesV`): the smallest first, each kept only if no
    kept one is among its literals. Untrusted, like the table. -/
def subsumeRefs (ls : List (List (Tm × Bool))) : List (List (Tm × Bool)) :=
  let sorted := (ls.toArray.qsort (fun a b => a.length < b.length)).toList
  let kept := sorted.foldl (fun kept L => if kept.any (fun K => K.all (L.contains ·)) then kept
    else kept ++ [L]) []
  -- each entry's rarest literals first: an entry is matched by `e.1.all (L.contains ·)`, so
  -- one that does not apply fails at its first literal instead of after comparing the
  -- literals every entry shares (the entry facts, large terms)
  let count := fun (q : Tm × Bool) => (kept.filter (·.contains q)).length
  kept.map fun L => (L.toArray.qsort (fun a b => count a < count b)).toList

/-- How often each entry is the first one `refutesV` matches when `run` checks with it
    (recorded through a side effect: untrusted, used only to order the table). -/
@[noinline] unsafe def countUse (tbl : RefTable) (r : IO.Ref (Array Nat)) (L : List (Tm × Bool)) :
    Bool := unsafeBaseIO do
  match tbl.findIdx? (fun e => e.1.all (L.contains ·)) with
  | some i => r.modify (·.modify i (· + 1)); pure true
  | none => pure false

unsafe def tableUseImpl (tbl : RefTable) (run : (List (Tm × Bool) → Bool) → Bool) :
    Bool × Array Nat := unsafeBaseIO do
  let r ← IO.mkRef (Array.replicate tbl.length 0)
  let ok := run (countUse tbl r)
  -- branch on `ok` so that the check runs before the counts are read
  if ok then
    let a ← r.get
    pure (true, a)
  else
    let a ← r.get
    pure (false, a)

@[implemented_by tableUseImpl]
opaque tableUse (tbl : RefTable) (run : (List (Tm × Bool) → Bool) → Bool) : Bool × Array Nat

/-- The table with the entries the check uses, most used first: in the kernel, each lookup
    (`refutesV`) compares the query with the entries in order, so a lookup that fails pays for
    every entry and one that succeeds for the entries before its match. Kept only if the check
    still passes with it. Untrusted, like the table. -/
def orderByUse (tbl : RefTable) (run : (List (Tm × Bool) → Bool) → Bool) : RefTable :=
  let (ok, use) := tableUse tbl run
  if !ok then tbl else
  let used := (tbl.zipIdx.filter fun (_, i) => use.getD i 0 > 0).toArray
  let sorted := (used.qsort (fun a b => use.getD a.2 0 > use.getD b.2 0)).toList.map (·.1)
  if run (refutesV sorted) then sorted else tbl

/-- A table entry refuting `L`: certificates for the linear query, else for the extended one
    (the entry marked `xMark`), each cut down to the steps its contradiction uses (`pruneCerts`):
    the kernel replays a step in time linear in the steps before it. -/
def proveRef (L : List (Tm × Bool)) : Option (List (Tm × Bool) × List Logic.Cert) :=
  let q := refuteQuery L
  match Logic.Search.prove q with
  | some cs => some (L, Typed.STy.pruneCerts q cs)
  | none =>
    if needX L then
      let qx := refuteQueryX L
      (Logic.Search.prove qx).map fun cs => (xMark :: L, Typed.STy.pruneCerts qx cs)
    else none

def hexW (w : Word) : String := s!"0x{String.ofList (Nat.toDigits 16 w.toNat)}#64"

def ropName : ROp → String := fun o => (reprStr o).replace "NoCompiler.ROp." "."
def tmLean : Tm → String
  | .var i => s!"(.var {i})"
  | .hv s r => s!"(.hv {s} {r})"
  | .lit w => s!"(.lit {hexW w})"
  | .rop op a b => s!"(.rop {reprStr op} {tmLean a} {tmLean b})"
  | .rwop op a b => s!"(.rwop {reprStr op} {tmLean a} {tmLean b})"
  | .uop op a => s!"(.uop {reprStr op} {tmLean a})"
  | .sh op a n => s!"(.sh {reprStr op} {tmLean a} {n})"
  | .shw op a n => s!"(.shw {reprStr op} {tmLean a} {n})"
  | .ld op m a => s!"(.ld {reprStr op} {tmLean m} {tmLean a})"
  | .b2w c => s!"(.b2w {tmLean c})"
  | .blit b => s!"(.blit {b})"
  | .br op a b => s!"(.br {reprStr op} {tmLean a} {tmLean b})"
  | .bnot c => s!"(.bnot {tmLean c})"
  | .ite c a b => s!"(.ite {tmLean c} {tmLean a} {tmLean b})"
  | .mvar j => s!"(.mvar {j})"
  | .st w m a v => s!"(.st {w} {tmLean m} {tmLean a} {tmLean v})"
  | .uf k a b c => s!"(.uf {k} {tmLean a} {tmLean b} {tmLean c})"

def listLean {α : Type} (f : α → String) (xs : List α) : String :=
  "[" ++ ", ".intercalate (xs.map f) ++ "]"

def showPc : Option Word → String
  | some p => s!"0x{String.ofList (Nat.toDigits 16 p.toNat)}"
  | none => "return"



/-- What an invariant talks about on one side: a register, or a stack slot. -/
inductive Obsv where
  | reg (r : Reg)
  | slot (a : Tm) (w : Nat)
  deriving BEq

/-- The refutations a check performs (recorded through a side effect: untrusted, used only to
    build the table the kernel then checks). -/
@[noinline] unsafe def recordRefutation (r : IO.Ref (List (List (Tm × Bool)))) (L : List (Tm × Bool)) :
    Bool := unsafeBaseIO do
  -- memoised (the same query recurs: memory compared word and byte, both polarities)
  let b := refutesSMT L
  if b then r.modify (L :: ·)
  pure b

def domPcs (D : Dom) : List Word :=
  D.flatMap fun (b, n) => (List.range (n / 4)).map fun i => b + BitVec.ofNat 64 (4 * i)

/-- A loop's candidate points with its latches (the sources of its back edges) appended: the end
    of an iteration, where an unrolled loop and its original have done the same work (k:1). -/
def withLatches (backs : List (Word × Word)) (h : Word) (pts : List Word) : List Word :=
  let ls : List Word := (backs.filter fun (b : Word × Word) => b.1 == h && !pts.contains b.2).map
    (fun (b : Word × Word) => b.2)
  pts ++ (ls.eraseDups.toArray.qsort (fun (a b : Word) => a.toNat < b.toNat)).toList

/-- The ways to choose `n` elements of a list, in order (earlier elements first). -/
def chooseN {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _, [] => []
  | n + 1, x :: xs => (chooseN n xs).map (x :: ·) ++ chooseN (n + 1) xs

/-- The loop pairs to cut: as many loops on each side; when one side has more, the loops left
    out run inside a segment (a remainder loop after an unrolled one: the check decides whether
    its iterations are bounded there). -/
def loopPairings (lL lR : List (List Word)) : List (List (List Word × List Word)) :=
  let n := min lL.length lR.length
  if n = 0 then [] else
  ((chooseN n lL).flatMap fun a => (chooseN n lR).map fun b => a.zip b).take 4

/-- Visit ratios tried: 1:1, then k:1 and 1:k (unrolled or vectorized loops). -/
def loopRatios : List (Nat × Nat) :=
  [(1, 1), (2, 1), (1, 2), (4, 1), (1, 4), (8, 1), (1, 8), (3, 1), (1, 3), (16, 1), (1, 16)]

/-- The attempts of the inference, in order: per pairing of the loops, per ratio, the cut choices
    (the heads first). Each ISA's `infer` skips the ones whose path ends do not pair up. -/
def loopTries (lL lR : List (List Word)) : List (List (Word × Word) × (Nat × Nat)) :=
  (loopPairings lL lR).flatMap fun ps => loopRatios.flatMap fun r => (cutChoices ps).map fun c => (c, r)

/-- A right observable that is no affine combination of the left variables may be one once
    scaled (`4·a3 = 4·(n >> 2) − i` for the counter of a loop unrolled 4 times): the fact
    `k·v = D + Σ c·x` for the least such `k` among 2, 4, 8, 16. Houdini drops it if it is not
    inductive. -/
def scaledFact (basis : List (List LinW)) (vs : List Nat) (target : List LinW) (v : Nat) :
    Option Tm :=
  [2, 4, 8, 16].findSome? fun (k : Nat) =>
    (affine basis (target.map (LinW.smul (BitVec.ofNat 64 k)))).map fun (cs, D) =>
      Tm.br .beq (.rop .mul (.lit (BitVec.ofNat 64 k)) (.var v)) (combo vs cs D)

/-- A degree-2 relation (strength reduction: `t = (i − 1)·k` against `t += k`): a variable that is
    no affine term of the others as `D + c₁·u + c₂·(u·r)`, `u` a counter variable and `r` an
    argument register. The fact `v = …`; Houdini drops it if it is not inductive. -/
def prodFact (ctrs : List (Nat × List LinW)) (args : List Nat) (target : List LinW) (v : Nat) :
    Option Tm :=
  ctrs.findSome? fun (u, us) => if u == v then none else args.findSome? fun r =>
    let col := us.map fun l => LinW.mulL l (LinW.atom (.var r))
    (affine [us, col] target).bind fun (cs, D) =>
      match cs with
      | [c1, c2] =>
        if c2 = 0 then none else
          some (Tm.br .beq (.var v)
            ((((LinW.atom (.var u)).smul c1).add
              ((LinW.atom (.rop .mul (.var u) (.var r))).smul c2)).add D).toTm)
      | _ => none

/-- A signature expression as a term over the entry registers (its variables bound by `in`). -/
def iexprTm (σ : Typed.Sig) (e : Logic.IExpr) : Option Tm := do
  let ts ← e.terms.mapM fun (k, v) => do
    let r ← (σ.inRegs.find? fun q => q.2 == Logic.IExpr.var v).map (·.1)
    pure (Tm.rop .mul (.lit (BitVec.ofInt 64 k)) (.var r.val))
  pure (ts.foldl (fun acc t => .rop .add acc t) (.lit (BitVec.ofInt 64 e.const)))

def capTms (tm : Logic.IExpr → Option Tm) (cs : List Typed.Cap) : List (Bool × Tm × Tm) :=
  cs.filterMap fun c => match bytesOf c with
    | some b => match tm b.base, tm b.len with
      | some x, some y => some (c.exclusive, x, y)
      | _, _ => none
    | none => none

/-! ## Printing a certificate as Lean -/


def cutLean (C : Cut) : String :=
  s!"\{ pcL := {hexW C.pcL}, pcR := {hexW C.pcR}, kL := {C.kL}, kR := {C.kR}, vars := {C.vars}, " ++
  (if C.k0L != 0 then s!"k0L := {C.k0L}, " else "") ++ (if C.k0R != 0 then s!"k0R := {C.k0R}, " else "") ++
  (if C.kSL != 0 then s!"kSL := {C.kSL}, " else "") ++ (if C.kSR != 0 then s!"kSR := {C.kSR}, " else "") ++
  (match C.memRight with | none => "" | some m => s!"memRight := some {m}, ") ++
  (if C.keepMemL then "keepMemL := true, " else "") ++
  (if C.keepMemR then "keepMemR := true, " else "") ++
  s!"mem := {C.mem}, regsL := {listLean (fun (q : Reg × Tm) => s!"({q.1.val}, {tmLean q.2})") C.regsL}, " ++
  s!"      regsR := {listLean (fun (q : Reg × Tm) => s!"({q.1.val}, {tmLean q.2})") C.regsR}, " ++
  (if C.xregsL.isEmpty && C.xregsR.isEmpty then "" else
    s!"xregsL := {listLean (fun (q : Nat × Tm) => s!"({q.1}, {tmLean q.2})") C.xregsL}, " ++
    s!"xregsR := {listLean (fun (q : Nat × Tm) => s!"({q.1}, {tmLean q.2})") C.xregsR}, ") ++
  s!"      facts := {listLean tmLean C.facts}, " ++
  s!"slotsL := {listLean (fun (q : Tm × Nat × Tm) => s!"({tmLean q.1}, {q.2.1}, {tmLean q.2.2})") C.slotsL}, " ++
  s!"slotsR := {listLean (fun (q : Tm × Nat × Tm) => s!"({tmLean q.1}, {q.2.1}, {tmLean q.2.2})") C.slotsR}, baseR := {C.baseR}, " ++
  s!"baseC := {C.baseC}, retL := {C.retL}, stepL := {C.stepL}, stepR := {C.stepR}, " ++
  s!"carry := {listLean (fun (q : Nat × Tm) => s!"({q.1}, {tmLean q.2})") C.carry}, " ++
  s!"uniL := {listLean tmLean C.uniL}, uniR := {listLean tmLean C.uniR} }"

def stepLean : Logic.CStep → String
  | .hyp i => s!"(.hyp {i})"
  | .comb i ki j kj => s!"(.comb {i} {ki} {j} {kj})"
  | .tight i => s!"(.tight {i})"

def tableLean (t : List (List (Tm × Bool) × List Logic.Cert)) : String :=
  listLean (fun (e : List (Tm × Bool) × List Logic.Cert) =>
    s!"({listLean (fun (q : Tm × Bool) => s!"({tmLean q.1}, {q.2})") e.1}, {listLean (listLean stepLean) e.2})") t

def hintLean (h : Hint) : String :=
  s!"\{ lem := {(reprStr h.lem).replace "NoCompiler.Rel.NLemma" ""}, args := {listLean tmLean h.args} }"

def Cert.toLean (X : Cert) : String :=
  s!"\{ outs := {listLean (fun (r : Reg) => toString r.val) X.outs}, zone := {X.zone}, fuel := {X.fuel}, " ++
  s!"search := {X.search}, table := {tableLean X.table}, " ++
  s!"  pre := {listLean tmLean X.pre}, " ++
  (if X.entryMemR = 0 then "" else s!"entryMemR := {X.entryMemR}, ") ++
  (if X.entryZone = 0 then "" else s!"entryZone := {X.entryZone}, ") ++
  (if X.lemmas.isEmpty then "" else s!"lemmas := {listLean hintLean X.lemmas}, ") ++
  (if X.calls.isEmpty then "" else s!"calls := {listLean hexW X.calls}, ") ++
  (if X.exits.isEmpty then "" else s!"exits := {listLean hexW X.exits}, ") ++
  (if X.same.isEmpty then "" else s!"same := {listLean hexW X.same}, ") ++
  (if X.self.isEmpty then "" else s!"self := {listLean hexW X.self}, ") ++
  (if X.frames.isEmpty then "" else
    s!"frames := [{", ".intercalate (X.frames.map fun f => s!"({hexW f.1}, {f.2})")}], ") ++
  (if X.abi.isEmpty then "" else
    let regs := listLean (fun (r : Reg) => toString r.val)
    s!"abi := [{", ".intercalate (X.abi.map fun a => s!"({hexW a.1}, {regs a.2.1}, {regs a.2.2})")}], ") ++
  (if X.selfReads.isEmpty then "" else
    s!"selfReads := {listLean (fun (r : Reg) => toString r.val) X.selfReads}, ") ++
  s!"  cuts := {listLean cutLean X.cuts} }"


/-! Shared search over the generic certificate. The ISA supplies the exploration and
checking functions. None of these proposals participates in the soundness proof. -/
namespace InferBase

def entryVars (isArg : Nat → Bool) (ts : List Tm) : List Tm :=
  (ts.flatMap fun t => (lin t).ts.map (·.2) ++ [t]).filter (fun t =>
    match t with | .var i => isArg i | _ => false) |>.eraseDups

def candFacts (entry : List Tm → List Tm) (signed : Bool)
    (vars : List Nat) (pre inv : List Tm) : List Tm :=
  let args := entry (inv ++ pre.flatMap fun f => (opsOf (litOf (norm f))))
  let vs : List Tm := vars.map Tm.var
  let others := (vs ++ args).eraseDups
  pre ++ vs.map (fun x => .bnot (.br .beq x (.lit 0))) ++
    vs.flatMap (fun x => others.filterMap fun y => if x == y then none else
      some (.bnot (.br .bltu y x))) ++
    if !signed then [] else
    vs.map (fun x => .bnot (.br .blt x (.lit 0))) ++
    vs.flatMap (fun x => others.filterMap fun y => if x == y then none else
      some (.br .blt x y))


abbrev Arrival := Nat × Side × Side × Path × List (Nat × Tm)

/-- A round removes a fact unless all incoming paths establish it. -/
def houdini1 (X : Cert) (arr : List Arrival) : Cert :=
  { X with cuts := X.cuts.zipIdx.map fun (C, i) =>
      let here := arr.filter (·.1 == i)
      { C with facts := C.facts.filter fun f => here.all fun (_, σL, σR, P, cr) =>
          decInfer P (norm (substUsing (NoCompiler.Rel.Gen.pin C cr σL σR) (C.memories σL σR) f)) == some true } }


def houdini (arrivals : Cert → List Arrival) (X : Cert) : Nat → Cert
  | 0 => X
  | n + 1 =>
    if X.cuts.all (·.facts.isEmpty) then X else
    let Y := houdini1 X (arrivals X)
    if Y.cuts.map (·.facts.length) == X.cuts.map (·.facts.length) then Y
    else houdini arrivals Y n

/-- Greedy deletion in replay order. Only RV64 also minimizes unary facts. -/
def minimize (X : Cert) (ok : Cert → Bool) (unary : Bool) : Cert := Id.run do
  let prune := fun (C : Cut) =>
    { C with vars := C.vars.filter fun v => (C.regsL ++ C.regsR).any (·.2 == .var v) ||
        (C.slotsL ++ C.slotsR).any (·.2.2 == .var v) }
  let mut Y := X
  for i in [0:Y.cuts.length] do
    for q in (Y.cuts.getD i default).regsR.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => prune { C with regsR := C.regsR.erase q } }
      if ok Z then Y := Z
    for q in (Y.cuts.getD i default).slotsR.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => prune { C with slotsR := C.slotsR.erase q } }
      if ok Z then Y := Z
    for q in (Y.cuts.getD i default).slotsL.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => prune { C with slotsL := C.slotsL.erase q } }
      if ok Z then Y := Z
    for q in (Y.cuts.getD i default).regsL.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => prune { C with regsL := C.regsL.erase q } }
      if ok Z then Y := Z
    for f in (Y.cuts.getD i default).facts.reverse do
      let Z := { Y with cuts := Y.cuts.modify i fun C => { C with facts := C.facts.erase f } }
      if ok Z then Y := Z
    if unary then
      for f in (Y.cuts.getD i default).uniL.reverse do
        let Z := { Y with cuts := Y.cuts.modify i fun C => { C with uniL := C.uniL.erase f } }
        if ok Z then Y := Z
      for f in (Y.cuts.getD i default).uniR.reverse do
        let Z := { Y with cuts := Y.cuts.modify i fun C => { C with uniR := C.uniR.erase f } }
        if ok Z then Y := Z
  for f in Y.pre.reverse do
    let Z := { Y with pre := Y.pre.erase f }
    if ok Z then Y := Z
  return Y


abbrev Replay := (List (Tm × Bool) → Bool) → Bool

/-- Evaluate the checker before reading the refutation log. -/
unsafe def collectRefs (run : Replay) : Bool × List (List (Tm × Bool)) := unsafeBaseIO do
  let r ← IO.mkRef ([] : List (List (Tm × Bool)))
  if run (recordRefutation r) then
    let ls ← r.get
    pure (true, ls)
  else
    let ls ← r.get
    pure (false, ls)

def withTable (X : Cert) (queries : List (List (Tm × Bool))) (run : Replay) : Cert :=
  let tbl := (subsumeRefs (queries.map shrinkRef)).filterMap proveRef
  { X with table := orderByUse tbl run, search := false }

abbrev Invariant := List (Reg × Tm) × List (Reg × Tm) × List (Tm × Nat × Tm) ×
  List (Tm × Nat × Tm) × List Nat × Bool × List Nat × List Tm

def propose (X : Cert) (ss : List Sample) (invOf : List Sample → Invariant)
    (facts : List Nat → List Tm → List Tm → List Tm) : Cert :=
  let cuts := X.cuts.zipIdx.map fun (C, i) =>
    let (rL, rR, sL, sR, vars, bR, ints, rels) := invOf (ss.filter (·.cut == i))
    { C with vars := vars, regsL := rL, regsR := rR, slotsL := sL, slotsR := sR, baseR := bR,
             facts := facts ints X.pre
               (((rL ++ rR).filter fun (q : Reg × Tm) => q.2 != .var q.1.val).map (·.2) ++
                 (sL ++ sR).map (·.2.2)) ++ rels }
  { X with cuts := cuts }

/-- Try at most 24 aligned candidates. The oracle only filters candidates. The checker
    must accept the minimized certificate or its original before we report success. -/
def search (base : Cert) (tries : List (List (Word × Word) × (Nat × Nat)))
    (prepare : Cut → Cut) (aligned : Cert → Bool) (propose : Cert → Cert)
    (oracle check : Cert → Bool) (minimize finish : Cert → Cert) : Cert × Bool := Id.run do
  let mut last := base
  let mut solved := 0
  for (choice, (kL, kR)) in tries do
    if solved ≥ 24 then break
    let cuts := choice.zipIdx.map fun ((pL, pR), i) =>
      prepare { pcL := pL, pcR := pR, kL := kL, kR := kR, mem := i + 1 }
    let seed := { base with cuts := cuts }
    if !aligned seed then continue
    solved := solved + 1
    let X := propose seed
    last := X
    if oracle X then
      let Y := minimize X
      if check Y then return (finish Y, true)
      if check X then return (finish X, true)
  return (last, false)

end InferBase

end NoCompiler.Rel
