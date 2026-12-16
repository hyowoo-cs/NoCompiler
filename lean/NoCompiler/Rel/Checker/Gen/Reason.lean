import NoCompiler.Rel.Checker.Gen.Check

/-
The checker with its reason: `checkWithR` runs the same checks as `checkWith`, in the same order and
as lazily, and on a rejection returns the first failing obligation as data (the segment, the two
path ends, what failed, the terms compared, the path's conditions) instead of `false`.
`checkWithR_isNone`: it returns `none` exactly when `checkWith` returns `true`. A rejection's reason
thus costs one check, compiled, instead of a second exploration (Infer's `explain`).
-/
namespace NoCompiler.Rel.Gen

/-- Why a check failed: the segment (`entry` or `cut K`), the two path ends' addresses, what
    failed, the terms compared (cut or left value first), and the path's conditions. -/
structure Fail where
  seg : String := ""
  pcL : Option Word := none
  pcR : Option Word := none
  what : String
  terms : List Tm := []
  path : Path := []

/-- `b`, or the reason `r`. -/
def need {α : Type} (b : Bool) (r : Unit → α) : Option α := if b then none else some (r ())

/-- `l.all p`, or the reason for its first element failing `p`. -/
def allR {α β : Type} (l : List β) (p : β → Bool) (r : β → α) : Option α :=
  (l.find? fun x => !p x).map r

@[simp] theorem need_isNone {α : Type} (b : Bool) (r : Unit → α) : (need b r).isNone = b := by
  cases b <;> simp [need]

@[simp] theorem allR_isNone {α β : Type} (l : List β) (p : β → Bool) (r : β → α) :
    (allR l p r).isNone = l.all p := by
  induction l with
  | nil => simp [allR]
  | cons x l ih =>
    simp only [allR, List.find?_cons, List.all_cons] at ih ⊢
    cases p x <;> simp_all

@[simp] theorem orElse_isNone {α : Type} (a : Option α) (b : Unit → Option α) :
    (HOrElse.hOrElse a b).isNone = (a.isNone && (b ()).isNone) := by
  cases a <;> rfl

@[simp] theorem findSome_isNone {α β : Type} (l : List β) (f : β → Option α) :
    (l.findSome? f).isNone = l.all fun x => (f x).isNone := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.findSome?_cons, List.all_cons]
    cases f x <;> simp [ih]

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool)

/-- `checkCut`, or the first failing obligation. -/
def checkCutR (C : Cut) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) : Option Fail :=
  let θ := pin C cr σL σR
  let μ := C.memories σL σR
  need (I.cutOk σL σR) (fun _ => { what := "ends not comparable (cutOk)" }) <|>
  allR C.vars (fun v => match θ v with | some t => isWT t | none => false)
    (fun v => { what := s!"cut variable {v} has no value at the path end" }) <|>
  need ((C.base σL σR).isM && (C.memRight.isNone || (C.memRight != some C.mem && σR.mem.isM)))
    (fun _ => { what := "memory shape" }) <|>
  allR C.regsL (fun q => eqUnder dec 4 P (substUsing θ μ q.2) (get σL q.1))
    (fun q => { what := s!"left register {q.1}", terms := [substUsing θ μ q.2, get σL q.1] }) <|>
  allR C.regsR (fun q => eqUnder dec 4 P (substUsing θ μ q.2) (get σR q.1))
    (fun q => { what := s!"right register {q.1}", terms := [substUsing θ μ q.2, get σR q.1] }) <|>
  allR C.xregsL (fun q => xregOk q && I.xget σL.regs q.1 &&
      eqUnder dec 4 P (substUsing θ μ q.2) (σL.regs q.1))
    (fun q => { what := s!"left slot {q.1}", terms := [substUsing θ μ q.2, σL.regs q.1] }) <|>
  allR C.xregsR (fun q => xregOk q && I.xget σR.regs q.1 &&
      eqUnder dec 4 P (substUsing θ μ q.2) (σR.regs q.1))
    (fun q => { what := s!"right slot {q.1}", terms := [substUsing θ μ q.2, σR.regs q.1] }) <|>
  need (memEq I (eqP dec P) none (substUsing θ μ C.memL) σL.mem)
    (fun _ => { what := "left memory", terms := [substUsing θ μ C.memL, σL.mem] }) <|>
  need (memEq I (eqP dec P) none (substUsing θ μ C.memR) σR.mem)
    (fun _ => { what := "right memory", terms := [substUsing θ μ C.memR, σR.mem] }) <|>
  allR C.facts (fun f => dec P (norm (simpP dec P (substUsing θ μ f))) == some true)
    (fun f => { what := "cut fact", terms := [substUsing θ μ f] })

theorem checkCutR_isNone (C : Cut) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) :
    (checkCutR I dec C cr σL σR P).isNone = checkCut I dec C cr σL σR P := by
  simp only [checkCutR, checkCut, orElse_isNone, need_isNone, allR_isNone, Bool.and_assoc]
  rfl

/-- `defaultChecks`' final comparison, or its first failing part. -/
def finalR (keep : List Reg) (X : Cert) (L R : Side) (P : Path) : Option Fail :=
  need (I.cutOk L R) (fun _ => { what := "returns not comparable (cutOk)" }) <|>
  allR (X.outs ++ keep) (fun r => eqUnder dec 4 P (get L r) (get R r))
    (fun r => { what := s!"result register {r.val}", terms := [get L r, get R r] }) <|>
  need (checkFinalMemory I dec X L.mem R.mem P)
    (fun _ => { what := "memory at return", terms := [L.mem, R.mem] })

theorem finalR_isNone (keep : List Reg) (X : Cert) (L R : Side) (P : Path) :
    (finalR I dec keep X L R P).isNone = (defaultChecks I dec keep X).final L R P := by
  simp only [finalR, defaultChecks, orElse_isNone, need_isNone, allR_isNone]

/-- `checkPair`, or the first failing obligation, with the two ends and the path. -/
def checkPairR (keep : List Reg) (X : Cert) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) :
    Option Fail :=
  let r : Option Fail :=
    match σL.pc, σR.pc with
    | none, none => finalR I dec keep X σL σR P
    | some pL, some pR =>
      match X.cuts.find? (fun C => !C.retL && C.pcL == pL && C.pcR == pR) with
      | some C => checkCutR I dec C cr σL σR P
      | none => need (pL == pR && X.exits.contains pL)
          (fun _ => { what := "the two ends are not a cut pair" }) <|> finalR I dec keep X σL σR P
    | none, some pR =>
      match X.cuts.find? (fun C => C.retL && C.pcR == pR) with
      | some C => checkCutR I dec C cr σL σR P
      | none => some { what := "left returns, right at no cut" }
    | _, _ => some { what := "left at a cut, right returns" }
  r.map fun f => { f with pcL := σL.pc, pcR := σR.pc, path := P }

theorem checkPairR_isNone (keep : List Reg) (X : Cert) (cr : List (Nat × Tm)) (σL σR : Side)
    (P : Path) : (checkPairR I dec keep X cr σL σR P).isNone = checkPair I dec keep X cr σL σR P := by
  simp only [checkPairR, checkPair, checkPairUsing, Option.isNone_map]
  cases σL.pc <;> cases σR.pc <;> dsimp only
  · exact finalR_isNone I dec keep X σL σR P
  · rename_i pR
    cases X.cuts.find? (fun C => C.retL && C.pcR == pR) <;> simp [checkCutR_isNone, defaultChecks]
  · rfl
  · rename_i pL pR
    cases X.cuts.find? (fun C => !C.retL && C.pcL == pL && C.pcR == pR) <;>
      simp [checkCutR_isNone, finalR_isNone, defaultChecks]

/-- The reason of a failed left exploration. -/
def leftFailed : String :=
  "left exploration failed (unsupported instruction, unknown flags, a jump out of the function, or fuel)"

/-- The reason of a failed right exploration. -/
def rightFailed : String := "right exploration failed after this left end"

/-- `checkSeg`, or the first failing pair of path ends (or the failed exploration). -/
def checkSegR (keep : List Reg) (X : Cert) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT)
    (stL stR : Bool) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) (entry : Bool := false)
    (st : Option Cut := none) : Option Fail :=
  match sideRun I (cfgL I dec X cL DL entry st) X.fuel stL σL P with
  | none => some { pcL := σL.pc, what := leftFailed, path := P }
  | some outsL => outsL.findSome? fun oL =>
    match sideRun I (cfgR I dec X cR DR entry st) X.fuel stR σR oL.2 with
    | none => some { pcL := oL.1.pc, pcR := σR.pc, what := rightFailed, path := oL.2 }
    | some outsR => outsR.findSome? fun oR =>
      checkPairR I dec keep X cr (I.atCut oL.1) (I.atCut oR.1) oR.2

theorem checkSegR_isNone (keep : List Reg) (X : Cert) (cL : Img) (DL : DomT) (cR : Img)
    (DR : DomT) (stL stR : Bool) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) (entry : Bool)
    (st : Option Cut) :
    (checkSegR I dec keep X cL DL cR DR stL stR cr σL σR P entry st).isNone =
      checkSegWith I dec (defaultChecks I dec keep X) (fun _ _ path => path) X cL DL cR DR stL stR
        cr σL σR P entry st := by
  unfold checkSegR checkSegWith
  cases sideRun I (cfgL I dec X cL DL entry st) X.fuel stL σL P with
  | none => rfl
  | some outsL =>
    dsimp only
    simp only [findSome_isNone]
    congr 1; funext oL
    cases sideRun I (cfgR I dec X cR DR entry st) X.fuel stR σR oL.2 with
    | none => rfl
    | some outsR => dsimp only; simp only [findSome_isNone, checkPairR_isNone, checkPair]

/-- `checkWithFrom`, or the first failing obligation, with its segment. -/
def checkWithFromR (keep : List Reg) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT) (X : Cert)
    (left right : Side) : Option Fail :=
  allR X.cuts (fun C => C.wf && C.keepsEntryMemories X)
    (fun C => { seg := s!"cut {C.pcL}", what := "ill-formed cut" }) <|>
  ((checkSegR I dec keep X cL DL cR DR true true [] left right (factsPath X.pre) true).map
    fun f => { f with seg := "entry" }) <|>
  X.cuts.findSome? (fun C =>
    (checkSegR I dec keep X cL DL cR DR C.stepL C.stepR C.carry
      (cutSide false C.pcLo C.regsL C.slotsL C.mem C.xregsL)
      (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory C.xregsR)
      (factsPath (C.facts ++ [])) false (some C)).map fun f => { f with seg := s!"cut {C.pcL}" }) <|>
  allR X.exits (fun p => !I.inDom DL p && !I.inDom DR p)
    (fun p => { what := s!"exit {p} inside a domain" })

theorem checkWithFromR_isNone (keep : List Reg) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT)
    (X : Cert) (left right : Side) :
    (checkWithFromR I dec keep cL DL cR DR X left right).isNone =
      checkWithFrom I dec keep cL DL cR DR X left right := by
  simp only [checkWithFromR, checkWithFrom, checkWithUsing, checkWithChecks, orElse_isNone,
    allR_isNone, Option.isNone_map, findSome_isNone, checkSegR_isNone, Bool.and_assoc]

end

/-- `checkWith`, or the first failing obligation. -/
def checkWithR {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool)
    (keep : List Reg) (cL : Img) (DL : DomT) (eL : Word) (cR : Img) (DR : DomT) (eR : Word)
    (X : Cert) : Option Fail :=
  checkWithFromR I (decLem X.lemmas dec) keep cL DL cR DR X (entrySide eL) (X.rightEntry eR)

theorem checkWithR_isNone {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool)
    (keep : List Reg) (cL : Img) (DL : DomT) (eL : Word) (cR : Img) (DR : DomT) (eR : Word)
    (X : Cert) :
    (checkWithR I dec keep cL DL eL cR DR eR X).isNone = checkWith I dec keep cL DL eL cR DR eR X :=
  checkWithFromR_isNone _ _ _ _ _ _ _ _ _ _

end NoCompiler.Rel.Gen
