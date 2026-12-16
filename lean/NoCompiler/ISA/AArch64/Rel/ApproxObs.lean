import NoCompiler.ISA.AArch64.Rel.Approx
import NoCompiler.Rel.Checker.Gen.Observe

/-!
The approximate checker's first failure (untrusted, for reporting only): which conjunct of
`checkWithF` fails, and in the segment traversal (`Gen.Obs.checkStatsFrom`) the first pair that
fails, with the parts of the loop's cut check (`initOk`, `memInitOk`, `stepOk`) that do not hold.
Printed as `REL stats` / `REL fail` like the exact checker's.
-/

namespace NoCompiler.ISA.AArch64.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Approx NoCompiler.FP Arm64
open NoCompiler.ISA.AArch64.Rel (isa)

/-- The names of the parts of the loop's cut check that do not hold, for the first arrival
    (`init:`) and for an iteration (`step:`). -/
def approxCutWhy (dec : Path → Tm → Option Bool) (S : AFull) (C : Cut) (cr : List (Nat × Tm))
    (σL σR : Side) (P : Path) : List String :=
  match S.loop with
  | none => ["no loop in the specification"]
  | some L =>
    let θ := pin C cr σL σR
    let μ := C.memories σL σR
    let base := C.base σL σR
    let R := loopRng S L C
    let tag := fun (n : String) (b : Bool) => if b then [] else [n]
    let initW : List String :=
      match θ L.c with
      | none => ["init: counter unbound"]
      | some tc =>
        tag "init: counter = n" (eqUnder dec 4 P tc L.n) ++ tag "init: base memory" (base == .mvar 0) ++
        tag "init: accumulators 0" ((L.as ++ L.bs).all (fun a => θ a.1 == some (.lit 0))) ++
        (L.arrs.filter fun q => !(eqUnder dec 4 P (substUsing θ μ q.2.2.1) q.1 &&
            eqUnder dec 4 P (substUsing θ μ q.2.2.2) q.1)).map (fun q =>
          s!"init: pointer of array {tmLean q.1}") ++
        tag "init: memory (memInitOk)" (memInitOk dec S L C θ μ P)
    let stepW : List String :=
      match θ L.c with
      | none => ["step: counter unbound"]
      | some tc =>
        tag "step: live" (proves dec P L.live) ++ tag "step: remLive (c != r)" (remLive dec L P) ++
        tag "step: counter (tc + u = c)"
          (eqUnder dec 4 P (.rop .add tc (.lit (BitVec.ofNat 64 L.u))) (.var L.c)) ++
        tag "step: memory (memStepOk)" (memStepOk dec S L C θ μ base P) ++
        (L.arrs.filter fun q => !(eqUnder dec 4 P (substUsing θ μ q.2.2.1)
              (.rop .add q.2.2.1 (.lit (BitVec.ofNat 64 (S.w * L.u)))) &&
            eqUnder dec 4 P (substUsing θ μ q.2.2.2)
              (.rop .add q.2.2.2 (.lit (BitVec.ofNat 64 (S.w * L.u)))))).map (fun q =>
          s!"step: pointer of array {tmLean q.1}") ++
        (match lanesOf S.dbl θ L.as, lanesOf S.dbl θ L.bs with
         | some lA, some lB =>
           match lanesStep R S.dbl lA lB with
           | some (A, gA, gB, e) =>
             tag "step: growth" (decide (A * L.M0 + gA ≤ L.M0 + (L.u : Rat) * L.m) &&
               decide (A * L.M0 + gB ≤ L.M0 + (L.u : Rat) * L.m) &&
               decide (A * L.D0 + e ≤ L.D0 + (L.u : Rat) * L.d))
           | none => ["step: accumulator update not additive (lanesStep)"]
         | _, _ => ["step: accumulator lanes unbound"])
    initW ++ stepW

/-- `checkPairUsing` with `approxFinal`'s checks, with a reason. -/
def approxPairR (dec : Path → Tm → Option Bool) (X : Cert) (S : AFull) (cr : List (Nat × Tm))
    (σL σR : Side) (P : Path) : Option Fail :=
  let ch := approxFinal dec X S
  let cutR := fun (C : Cut) =>
    checkCutR isa dec C cr σL σR P <|>
      need (ch.cut C cr σL σR P) (fun _ =>
        { what := "approximate cut check: " ++ "; ".intercalate (approxCutWhy dec S C cr σL σR P) })
  let finR := need (ch.final σL σR P) (fun _ => { what := "approximate final check (approxFinal)" })
  let r : Option Fail :=
    match σL.pc, σR.pc with
    | none, none => finR
    | some pL, some pR =>
      match X.cuts.find? (fun C => !C.retL && C.pcL == pL && C.pcR == pR) with
      | some C => cutR C
      | none => need (pL == pR && X.exits.contains pL)
          (fun _ => { what := "the two ends are not a cut pair" }) <|> finR
    | none, some pR =>
      match X.cuts.find? (fun C => C.retL && C.pcR == pR) with
      | some C => cutR C
      | none => some { what := "left returns, right at no cut" }
    | _, _ => some { what := "left at a cut, right returns" }
  r.map fun f => { f with pcL := σL.pc, pcR := σR.pc, path := P }

/-- `checkA`'s traversal, timed, with its first failure: `REL stats`, `REL fail`. -/
def explainA (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X0 : Cert)
    (S0 : ASpec) (H : Option AHint) : IO Unit := do
  let St ← Obs.Stats.new
  let t0 ← IO.monoNanosNow
  match combine S0 H with
  | none => Obs.report St [] (some { what := "the hints do not combine with the specification" }) 0
  | some F =>
    let X := withLoopFacts X0 F
    let dec := decLem X.lemmas (Obs.statDec St (decArithWith (Obs.statRef St (refutesT X.table X.search))))
    let S := F.normed
    let head : List String :=
      (if cutsOk X F then [] else ["cutsOk"]) ++ (if X.entryMemR == 0 then [] else ["entryMemR"]) ++
      (if F.outs.all regOnly then [] else ["outputs not over registers"]) ++
      (match F.aout with
       | none => [] | some p => if regOnly p.1 && regOnly p.2 then [] else ["output array not over registers"])
    if !head.isEmpty then
      Obs.report St [] (some { what := "checkWithF: " ++ ", ".intercalate head }) 0
    else
      let (segs, f) ← Obs.checkStatsFrom isa dec St [] cL DL cR DR X (entrySide eL) (X.rightEntry eR)
        (pairF := some (approxPairR dec X S))
      Obs.report St segs f ((← IO.monoNanosNow) - t0)

end NoCompiler.ISA.AArch64.Rel.Approx
