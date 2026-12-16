import NoCompiler.Rel.Checker.Gen.Reason
import NoCompiler.Rel.Certificate.InferBase

/-!
# Observing the checker: its first failure and its statistics as data

Untrusted and for reporting only (nothing here feeds a proof; Stage 2 checks the certificate):

* `Fail.json`: the first failing obligation (`checkWithR`) as one JSON object.
* `Stats`, `statDec`, `statRef`: a decider that counts and times its calls (all of them, the
  refutation tier — the certificate's table and its search — apart, the undecided ones) and keeps
  the slowest goals.
* `checkStatsR`: `checkWithR`'s traversal (the same segments, explorations and pair checks, in the
  same order) timed per segment and per phase (left exploration, right exploration, pair checks),
  with the path counts; returns the first failure.

Each runs compiled (the library is precompiled; Stage 1's `#eval` calls it natively).
-/
namespace NoCompiler.Rel.Gen.Obs
open NoCompiler.Rel

/-- A JSON string. -/
def jstr (s : String) : String :=
  "\"" ++ s.foldl (fun acc c => acc ++ match c with
    | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\t' => "\\t" | c => c.toString) "" ++ "\""

/-- An address in hex. -/
def hexW (w : Word) : String := "0x" ++ String.ofList (Nat.toDigits 16 w.toNat)

def jpc : Option Word → String
  | some w => toString w.toNat
  | none => "null"

def jlist (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

/-- A term, capped at `cap` characters. -/
def jtm (cap : Nat) (t : Tm) : String := jstr ((tmLean (norm t)).take cap).toString

/-- A path's conditions: `[{"c": TERM, "v": BOOL}, …]`, at most `n` of them. -/
def jpath (cap n : Nat) (P : Path) : String :=
  jlist ((P.take n).map fun (q : Tm × Bool) => "{\"c\":" ++ jtm cap q.1 ++ s!",\"v\":{q.2}" ++ "}")

/-- The first failure: segment, path ends, what failed, the terms compared, the path. -/
def failJson (f : Fail) (cap : Nat := 4000) : String :=
  "{" ++ s!"\"seg\":{jstr f.seg},\"pcL\":{jpc f.pcL},\"pcR\":{jpc f.pcR},\"what\":{jstr f.what}," ++
    s!"\"terms\":{jlist (f.terms.map (jtm cap))},\"path_len\":{f.path.length}," ++
    s!"\"path\":{jpath cap 200 f.path}" ++ "}"

/-! ## A counting, timing decider -/

/-- Counters (nanoseconds from `IO.monoNanosNow`). -/
structure Stats where
  calls : IO.Ref Nat
  ns : IO.Ref Nat
  undecided : IO.Ref Nat
  refCalls : IO.Ref Nat
  refNs : IO.Ref Nat
  /-- the slowest decisions: nanoseconds, result, condition and path -/
  slow : IO.Ref (Array (Nat × Option Bool × Tm × Path))
  /-- per condition shape (`shape`): decisions, nanoseconds, undecided -/
  kinds : IO.Ref (List (String × Nat × Nat × Nat))
  keep : Nat

def Stats.new (keep : Nat := 10) : IO Stats := do
  pure { calls := ← IO.mkRef 0, ns := ← IO.mkRef 0, undecided := ← IO.mkRef 0,
         refCalls := ← IO.mkRef 0, refNs := ← IO.mkRef 0, slow := ← IO.mkRef #[],
         kinds := ← IO.mkRef [], keep }

/-- Whether a term has an `ite` within a few levels. -/
def hasIte : Nat → Tm → Bool
  | 0, _ => false
  | _ + 1, .ite .. => true
  | n + 1, .rop _ a b | n + 1, .rwop _ a b | n + 1, .br _ a b => hasIte n a || hasIte n b
  | n + 1, .uop _ a | n + 1, .sh _ a _ | n + 1, .shw _ a _ | n + 1, .b2w a | n + 1, .bnot a =>
    hasIte n a
  | n + 1, .ld _ _ a => hasIte n a
  | _, _ => false

/-- The length of a chain `ite c₁ (blit _) (ite c₂ (blit _) …)`. -/
def iteChain : Tm → Nat
  | .ite _ (.blit _) b => iteChain b + 1
  | .ite _ _ b => iteChain b + 1
  | _ => 0

/-- A condition's shape, for the decider's numbers by kind: a Boolean `ite` chain (a table
    load's index test, `noneOf`) by its length, a comparison by its operator (`+ite`: over an
    `ite`), a negation by its argument's shape. -/
def shape : Tm → String
  | .ite c a b => s!"ite-chain {iteChain (.ite c a b)}"
  | .br op a b => s!"br {reprStr op}{if hasIte 6 a || hasIte 6 b then " +ite" else ""}"
  | .bnot c => s!"not ({shape c})"
  | .blit _ => "lit"
  | _ => "other"

/-- `f x`, with an argument from the clock so the call stays after it. -/
@[noinline] def callAt {α β : Type} (f : α → β) (x : α) (_ : Nat) : β := f x

@[noinline] unsafe def statDecImpl (S : Stats) (dec : Path → Tm → Option Bool) (P : Path)
    (c : Tm) : Option Bool := unsafeBaseIO do
  let t0 ← IO.monoNanosNow
  let r := callAt (fun (q : Path × Tm) => dec q.1 q.2) (P, c) t0
  let t1 ← IO.monoNanosNow
  let d := t1 - t0
  S.calls.modify (· + 1)
  S.ns.modify (· + d)
  if r.isNone then S.undecided.modify (· + 1)
  let k := shape c
  let u := if r.isNone then 1 else 0
  S.kinds.modify fun ks =>
    match ks.find? (·.1 == k) with
    | some _ => ks.map fun e => if e.1 == k then (k, e.2.1 + 1, e.2.2.1 + d, e.2.2.2 + u) else e
    | none => (k, 1, d, u) :: ks
  let sl ← S.slow.get
  if sl.size < S.keep || sl.any (fun e => e.1 < d) then
    let sl := (sl.push (d, r, c, P)).qsort (fun a b => a.1 > b.1)
    S.slow.set (sl.extract 0 S.keep)
  pure r

/-- `dec`, counted and timed into `S`. -/
@[implemented_by statDecImpl]
opaque statDec (S : Stats) (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool

@[noinline] unsafe def statRefImpl (S : Stats) (ref : List (Tm × Bool) → Bool)
    (L : List (Tm × Bool)) : Bool := unsafeBaseIO do
  let t0 ← IO.monoNanosNow
  let r := callAt ref L t0
  let t1 ← IO.monoNanosNow
  S.refCalls.modify (· + 1)
  S.refNs.modify (· + (t1 - t0))
  pure r

/-- `ref` (the refutation tier: the table, the search), counted and timed into `S`. -/
@[implemented_by statRefImpl]
opaque statRef (S : Stats) (ref : List (Tm × Bool) → Bool) (L : List (Tm × Bool)) : Bool

def Stats.json (S : Stats) (cap : Nat := 2000) : IO String := do
  let sl ← S.slow.get
  let slow := sl.toList.map fun (d, r, c, P) =>
    "{" ++ s!"\"ns\":{d},\"result\":{match r with | some b => toString b | none => "null"}," ++
      s!"\"cond\":{jtm cap c},\"path_len\":{P.length},\"path\":{jpath cap 50 P}" ++ "}"
  let ks := (← S.kinds.get).toArray.qsort (fun a b => a.2.2.1 > b.2.2.1)
  let kinds := ks.toList.map fun (k, n, t, u) =>
    "{" ++ s!"\"kind\":{jstr k},\"decisions\":{n},\"ns\":{t},\"undecided\":{u}" ++ "}"
  pure ("{" ++ s!"\"decisions\":{← S.calls.get},\"decide_ns\":{← S.ns.get}," ++
    s!"\"undecided\":{← S.undecided.get},\"refute_calls\":{← S.refCalls.get}," ++
    s!"\"refute_ns\":{← S.refNs.get},\"kinds\":{jlist kinds},\"slowest\":{jlist slow}" ++ "}")

/-! ## The traversal, timed -/

/-- One segment's numbers. -/
structure SegStat where
  seg : String
  pathsL : Nat := 0
  pathsR : Nat := 0
  exploreL_ns : Nat := 0
  exploreR_ns : Nat := 0
  pairs_ns : Nat := 0
  decisions : Nat := 0
  ok : Bool := true

def SegStat.json (s : SegStat) : String :=
  "{" ++ s!"\"seg\":{jstr s.seg},\"paths_left\":{s.pathsL},\"paths_right\":{s.pathsR}," ++
    s!"\"explore_left_ns\":{s.exploreL_ns},\"explore_right_ns\":{s.exploreR_ns}," ++
    s!"\"pairs_ns\":{s.pairs_ns},\"decisions\":{s.decisions},\"ok\":{s.ok}" ++ "}"

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool)


/-- A progress line written at once to the process's stderr: `#eval` keeps its own output until
    the command ends, which a Stage 1 stopped by its time limit never does. -/
def progress (line : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/dev/stderr" .append
  h.putStrLn line
  h.flush

/-- `checkSegR`, timed (`pairF`: another pair check with its reason, e.g. the approximate
    checker's; default `checkPairR`). -/
def segStat (S : Stats) (name : String) (keep : List Reg) (X : Cert) (cL : Img) (DL : DomT)
    (cR : Img) (DR : DomT) (stL stR : Bool) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path)
    (entry : Bool) (pairF : Option (List (Nat × Tm) → Side → Side → Path → Option Fail) := none)
    (start : Option Cut := none) : IO (SegStat × Option Fail) := do
  progress s!"REL segstart {name}"
  let c0 ← S.calls.get
  let t0 ← IO.monoNanosNow
  let outsL := callAt (fun (_ : Unit) => sideRun I (cfgL I dec X cL DL entry start) X.fuel stL σL P) () t0
  let t1 ← IO.monoNanosNow
  let mut st : SegStat := { seg := name, exploreL_ns := t1 - t0 }
  match outsL with
  | none =>
    return ({ st with ok := false, decisions := (← S.calls.get) - c0 },
      some { seg := name, pcL := σL.pc, what := leftFailed, path := P })
  | some outsL =>
    st := { st with pathsL := outsL.length }
    for oL in outsL do
      let t2 ← IO.monoNanosNow
      let outsR := callAt (fun (_ : Unit) => sideRun I (cfgR I dec X cR DR entry start) X.fuel stR σR oL.2) () t2
      let t3 ← IO.monoNanosNow
      st := { st with exploreR_ns := st.exploreR_ns + (t3 - t2) }
      match outsR with
      | none =>
        return ({ st with ok := false, decisions := (← S.calls.get) - c0 },
          some { seg := name, pcL := oL.1.pc, pcR := σR.pc, what := rightFailed, path := oL.2 })
      | some outsR =>
        st := { st with pathsR := st.pathsR + outsR.length }
        for oR in outsR do
          let t4 ← IO.monoNanosNow
          let r := callAt (fun (_ : Unit) =>
            match pairF with
            | some f => f cr (I.atCut oL.1) (I.atCut oR.1) oR.2
            | none => checkPairR I dec keep X cr (I.atCut oL.1) (I.atCut oR.1) oR.2) () t4
          let t5 ← IO.monoNanosNow
          st := { st with pairs_ns := st.pairs_ns + (t5 - t4) }
          if let some f := r then
            return ({ st with ok := false, decisions := (← S.calls.get) - c0 }, some { f with seg := name })
    return ({ st with decisions := (← S.calls.get) - c0 }, none)

/-- The traversal of `checkWithChecks` (default checks) from the sides `left` and `right`, timed
    per segment, stopping at the first failure (as `checkWithR` does). -/
def checkStatsFrom (S : Stats) (keep : List Reg) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT)
    (X : Cert) (left right : Side) (cutFacts : Cut → List Tm := fun _ => [])
    (pairF : Option (List (Nat × Tm) → Side → Side → Path → Option Fail) := none) :
    IO (List SegStat × Option Fail) := do
  if let some C := X.cuts.find? (fun C => !(C.wf && C.keepsEntryMemories X)) then
    return ([], some { seg := s!"cut {hexW C.pcL}", what := "ill-formed cut" })
  let mut out : List SegStat := []
  let (s, f) ← segStat I dec S "entry" keep X cL DL cR DR true true [] left right
    (factsPath X.pre) true pairF
  out := out ++ [s]
  progress s!"REL segdone {s.json}"
  if f.isSome then return (out, f)
  for C in X.cuts do
    let (s, f) ← segStat I dec S s!"cut {hexW C.pcL}" keep X cL DL cR DR C.stepL C.stepR C.carry
      (cutSide false C.pcLo C.regsL C.slotsL C.mem C.xregsL)
      (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory C.xregsR)
      (factsPath (C.facts ++ cutFacts C)) false pairF (some C)
    out := out ++ [s]
    progress s!"REL segdone {s.json}"
    if f.isSome then return (out, f)
  if let some p := X.exits.find? (fun p => !(!I.inDom DL p && !I.inDom DR p)) then
    return (out, some { what := s!"exit {hexW p} inside a domain" })
  return (out, none)

/-- `checkWithR`'s traversal (`checkWith`), timed. -/
def checkStatsR (S : Stats) (keep : List Reg) (cL : Img) (DL : DomT) (eL : Word) (cR : Img)
    (DR : DomT) (eR : Word) (X : Cert) : IO (List SegStat × Option Fail) :=
  checkStatsFrom I (decLem X.lemmas dec) S keep cL DL cR DR X (entrySide eL) (X.rightEntry eR)

/-- `checkWithZoneChecks`' traversal (the default checks, the zone's right entry, `cutFacts` at
    the cuts: RV64's `checkWith`), timed. -/
def checkStatsZ (S : Stats) (keep : List Reg) (cL : Img) (DL : DomT) (eL : Word) (cR : Img)
    (DR : DomT) (eR : Word) (X : Cert) (cutFacts : Cut → List Tm := fun _ => []) :
    IO (List SegStat × Option Fail) := do
  if !(X.zoneOk && (X.entryZone == 0 || I.sp == 2)) then
    return ([], some { what := "the certificate's zone is not well formed (zoneOk)" })
  checkStatsFrom I (decLem X.lemmas dec) S keep cL DL cR DR X (entrySide eL) (X.rightEntryZ eR)
    cutFacts

end

/-- Print the run's numbers and its first failure: `REL stats JSON`, `REL fail JSON`. -/
def report (S : Stats) (segs : List SegStat) (f : Option Fail) (ns : Nat) : IO Unit := do
  IO.println s!"REL stats \{\"check_ns\":{ns},\"segments\":{jlist (segs.map SegStat.json)},\"decider\":{← S.json}}"
  if let some f := f then IO.println s!"REL fail {failJson f}"

end NoCompiler.Rel.Gen.Obs
