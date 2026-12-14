import NoCompiler.ISA.AArch64.Rel.SameCall
import NoCompiler.Rel.Checker.Gen.Invariant
import NoCompiler.ISA.AArch64.Rel.Frame

/-!
# AArch64 functions that call themselves (`Cert.self`): induction on the nesting depth

A function that calls itself (decEq on a recursive type, through its own PLT stub) is compared
with its candidate by stepping over the recursive calls: two calls of a `self` entry from states
that agree on the registers but x30 and on the memory are assumed to end alike, which is the
relation being proved, one level down.

The semantics (`StepS`): a call of an unchanged callee (`Cert.same`) is one step `T` (as in
SameCall.lean), and a call of the function itself (`Cert.self`, the left one in the left image and
the right one in the right image) is one step `SelfB n c`: the function's own run in the image
`c` from its entry `ent c`, with x30 the address 0 (outside both domains), until it returns to 0,
then on at the caller's return address. `SelfB n` nests at most `n` deep.

`checkS_sound`: for every depth `n`, partial equivalence of the two functions in that semantics,
by induction on `n` (`SelfB 0` has no steps; the calls of `SelfB (n + 1)` are runs in the
semantics of depth `n`, related by the induction hypothesis). The hypotheses:

* `CallT X.same X.frames T` (SameCall.lean), for the unchanged callees;
* `SelfABI`: a self call returning to a named call site keeps x19–x29, sp and the caller's frame
  (AAPCS64 for the function itself, on both sides; a hypothesis of the theorem, as for `same`);
* that the stub at a `self` entry enters the function itself is the deployment's hypothesis (the
  PLT entry resolves to the file's own definition), as the callee's run is for `same`.
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

/-- An entry fact on read-only bytes: `ld o M (lit x) == lit v` (a jump table's entry). -/
def roFact : Tm → Option (LdOp × Word × Word)
  | .br .beq (.ld o (.mvar _) (.lit x)) (.lit v) => some (o, x, v)
  | _ => none

/-- The read-only bytes the facts `ps` name hold in the state `s`. -/
def Ro (ps : List Tm) (s : Arm64.State) : Prop :=
  ∀ f ∈ ps, ∀ o x v, roFact f = some (o, x, v) → loadVal o (NoCompiler.ISA.AArch64.mem s) x = v

/-- Those facts about a memory term `m`. -/
def roFacts (ps : List Tm) (m : Tm) : Path :=
  ps.filterMap fun f => (roFact f).map fun q => (.br .beq (.ld q.1 m (.lit q.2.1)) (.lit q.2.2), true)

theorem roFact_B {f : Tm} {o : LdOp} {x v : Word} (h : roFact f = some (o, x, v)) (ρ : Env)
    (mm : Mem) (hm : ∀ j, ρ.m j = mm) : f.B ρ = (loadVal o mm x == v) := by
  unfold roFact at h
  split at h
  next o' j x' v' =>
    cases h
    show (loadVal o (ρ.m j) x == v) = _
    rw [hm j]
  · cases h

/-- A step of a function whose calls of `es` are `T` and whose calls of `ss` are `B c`, to a state
    that keeps the read-only bytes `ps` names (they are in a read-only page: a write faults). -/
def StepS0 (es : List Word) (T : Arm64.State → Arm64.State) (ss : List Word) (ps : List Tm)
    (B : Code → Arm64.State → Arm64.State → Prop) (c : Code) (s t : Arm64.State) : Prop :=
  ((s.pc ∉ es ∧ s.pc ∉ ss ∧ NoCompiler.ISA.AArch64.Step c Perm.top s t) ∨ (s.pc ∈ es ∧ t = T s) ∨
    (s.pc ∉ es ∧ s.pc ∈ ss ∧ B c s t)) ∧ Ro ps t

/-- A private frame of `F` bytes (`frame F`, Frame.lean): the step's load or store through a base
    other than sp misses `[sp, sp + F)`; no condition without one. -/
def frameOk : Option Nat → Code → Arm64.State → Prop
  | none, _, _ => True
  | some f, c, s => ∀ a w, frameWr c s = some (a, w) → Gen.Disj a w (regN s 31) f

/-- That step, keeping the private frame `F` if there is one. -/
def StepS (es : List Word) (T : Arm64.State → Arm64.State) (ss : List Word) (ps : List Tm)
    (F : Option Nat) (B : Code → Arm64.State → Arm64.State → Prop) (c : Code) (s t : Arm64.State) :
    Prop :=
  StepS0 es T ss ps B c s t ∧ frameOk F c s

/-- The return address of a self call's own run (outside both domains: `checkS`). -/
def selfRet : Word := 0

/-- The start of a self call's own run: x30 `selfRet`, the pc the entry `e`. -/
def callStart (e : Word) (u : Arm64.State) : Arm64.State :=
  (u.writeReg64 (.gpr 30#5) selfRet).setPC e

/-- Self calls nested at most `n` deep: the run of the image `c` from its entry `ent c` in its
    domain `dom c` (its own self calls nested at most `n - 1` deep), ended at `selfRet`, on at the
    caller's return address. -/
def SelfB (es : List Word) (T : Arm64.State → Arm64.State) (ss : List Word) (ps : List Tm)
    (F : Option Nat) (ent : Code → Word) (dom : Code → Dom) :
    Nat → Code → Arm64.State → Arm64.State → Prop
  | 0 => fun _ _ _ => False
  | n + 1 => fun c u t => Ro ps u ∧ ∃ t', Core.Run (StepS es T ss ps F (SelfB es T ss ps F ent dom n) c)
      (NoCompiler.ISA.AArch64.InD (dom c)) (callStart (ent c) u) t' ∧ t'.pc = selfRet ∧
      t'.status = .Running ∧ t = t'.setPC (regN u 30)

/-- A self call returning to a named call site keeps x19–x29, sp and the caller's frame. -/
def SelfABI (B : Code → Arm64.State → Arm64.State → Prop) (ss : List Word)
    (fr : List (Word × Nat)) : Prop :=
  ∀ c u t K, u.pc ∈ ss → B c u t → (regN u 30, K) ∈ fr →
    (∀ r ∈ preservedRegs, regN t r.val = regN u r.val) ∧
      ∀ x : Word, (x - regN u 31).toNat < K →
        NoCompiler.ISA.AArch64.mem t x = NoCompiler.ISA.AArch64.mem u x

/-- `PartialEquiv` for the functions in that semantics. -/
def PartialEquivS (es : List Word) (T : Arm64.State → Arm64.State) (ss : List Word) (ps : List Tm)
    (F : Option Nat) (B : Code → Arm64.State → Arm64.State → Prop) (cL : Code) (DL : Dom) (eL : Word)
    (cR : Code) (DR : Dom) (eR : Word) (pre : Arm64.State → Prop) (o : Obs) : Prop :=
  Core.PartialEquiv (StepS es T ss ps F B cL) (NoCompiler.ISA.AArch64.InD DL) (StepS es T ss ps F B cR)
    (NoCompiler.ISA.AArch64.InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ pre s) o.Eq

def machB (es : List Word) (T : Arm64.State → Arm64.State) (ss : List Word) (ps : List Tm)
    (B : Code → Arm64.State → Arm64.State → Prop) : NoCompiler.Rel.Gen.Mach :=
  { mach with step := StepS0 es T ss ps B }

def machS0 (es : List Word) (T : Arm64.State → Arm64.State) (ss : List Word) (ps : List Tm)
    (F : Option Nat) (B : Code → Arm64.State → Arm64.State → Prop) : NoCompiler.Rel.Gen.Mach :=
  { mach with step := StepS es T ss ps F B }

/-- The machine of that semantics whose represented states keep the read-only bytes. -/
def machS (es : List Word) (T : Arm64.State → Arm64.State) (ss : List Word) (ps : List Tm)
    (F : Option Nat) (B : Code → Arm64.State → Arm64.State → Prop) : NoCompiler.Rel.Gen.Mach :=
  NoCompiler.Rel.Gen.withInvariant (machS0 es T ss ps F B) (Ro ps) (fun _ _ => Iff.rfl)

/-- The symbolic step: none at a listed entry (the checker stops there). -/
def isaS0 (es ss : List Word) : NoCompiler.Rel.Gen.Isa :=
  { isa with sym := fun c ld pc σ => if es.contains pc || ss.contains pc then .stuck else sym c ld pc σ }

/-- With the private frame's facts at the loads and stores through a base other than sp. -/
def isaF0 (es ss : List Word) : Option Nat → NoCompiler.Rel.Gen.Isa
  | none => isaS0 es ss
  | some f => (isaS0 es ss).framed frameWrT f frameStore

/-- With the read-only bytes as facts about every state's memory. -/
def isaS (es ss : List Word) (ps : List Tm) (F : Option Nat) : NoCompiler.Rel.Gen.Isa :=
  { isaF0 es ss F with memFacts := roFacts ps }

theorem sym_soundB (es ss : List Word) (step : Code → Arm64.State → Arm64.State → Prop)
    (hstep : ∀ c s t, step c s t → (s.pc ∉ es ∧ s.pc ∉ ss ∧ NoCompiler.ISA.AArch64.Step c Perm.top s t) ∨
      s.pc ∈ es ∨ s.pc ∈ ss) :
    NoCompiler.Rel.Gen.Sym { mach with step := step } (isaS0 es ss) where
  ra_lt := sym_sound.ra_lt
  sp_lt := sym_sound.sp_lt
  xget_sound := sym_sound.xget_sound
  atCut_sound := sym_sound.atCut_sound
  inDom_iff := fun _ _ => decide_eq_true_iff
  cutOk_sound := fun _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
  calls_ok h := by simp [isaS0, isa] at h
  sound := by
    intro c ld ρ σ s s' p hld hr hp hret hu step
    have hpc : s.pc = p := Rep.pcEq hr hp
    show NoCompiler.Rel.Gen.Covers mach 30 ρ s'
      (if es.contains p || ss.contains p then .stuck else sym c ld p σ)
    rcases hstep c s s' step with ⟨hn, hn2, st⟩ | hin | hin
    · have hc : (es.contains p || ss.contains p) = false := by
        rw [← hpc]; simp [hn, hn2]
      rw [hc]
      exact sym_sound.sound c ld ρ σ s s' p hld hr hp hret hu st
    · have hc : (es.contains p || ss.contains p) = true := by
        rw [← hpc]; simp [hin]
      rw [hc]; trivial
    · have hc : (es.contains p || ss.contains p) = true := by
        rw [← hpc]; simp [hin]
      rw [hc]; trivial

theorem stepS0_cases {es : List Word} {T : Arm64.State → Arm64.State} {ss : List Word}
    {ps : List Tm} {B : Code → Arm64.State → Arm64.State → Prop} {c : Code} {s t : Arm64.State}
    (h : StepS0 es T ss ps B c s t) :
    (s.pc ∉ es ∧ s.pc ∉ ss ∧ NoCompiler.ISA.AArch64.Step c Perm.top s t) ∨ s.pc ∈ es ∨ s.pc ∈ ss := by
  rcases h.1 with h | ⟨h, _⟩ | ⟨_, h, _⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- Where the semantics' steps load or store through a base other than sp. -/
def frameSpecS (es : List Word) (T : Arm64.State → Arm64.State) (ss : List Word) (ps : List Tm)
    (B : Code → Arm64.State → Arm64.State → Prop) :
    NoCompiler.Rel.Gen.FrameSpec (machB es T ss ps B) (isaS0 es ss) where
  wr := frameWr
  wrT := frameWrT
  wrT_sound := frameSpec.wrT_sound

theorem sym_soundF0 (es : List Word) (T : Arm64.State → Arm64.State) (ss : List Word)
    (ps : List Tm) (B : Code → Arm64.State → Arm64.State → Prop) :
    ∀ F, NoCompiler.Rel.Gen.Sym (machS0 es T ss ps F B) (isaF0 es ss F)
  | none => sym_soundB es ss _ fun _ _ _ h => stepS0_cases h.1
  | some f => NoCompiler.Rel.Gen.Sym.framed
      (sym_soundB es ss (StepS0 es T ss ps B) fun _ _ _ h => stepS0_cases h)
      (frameSpecS es T ss ps B) f frameStore

theorem sym_soundS (es : List Word) (T : Arm64.State → Arm64.State) (ss : List Word)
    (ps : List Tm) (F : Option Nat) (B : Code → Arm64.State → Arm64.State → Prop) :
    NoCompiler.Rel.Gen.Sym (machS es T ss ps F B) (isaS es ss ps F) :=
  have h := NoCompiler.Rel.Gen.sym_withInvariant (sym_soundF0 es T ss ps B F)
    (Inv := Ro ps) (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ _ _ _ _ _ st _ _ => st.1.2)
  { ra_lt := h.ra_lt, sp_lt := h.sp_lt, inDom_iff := h.inDom_iff, cutOk_sound := h.cutOk_sound
    sound := h.sound, calls_ok := h.calls_ok, xget_sound := h.xget_sound
    atCut_sound := h.atCut_sound
    memFacts_sound := by
      intro ρ σ s hr q hq
      obtain ⟨⟨_, _, _, _, hmem, _⟩, hro⟩ := NoCompiler.Rel.Gen.rep_withInvariant.mp hr
      simp only [isaS, roFacts, List.mem_filterMap, Option.map_eq_some_iff] at hq
      obtain ⟨f, hf, ⟨o, x, v⟩, he, rfl⟩ := hq
      have := hro f hf o x v he
      show (loadVal o (Tm.M ρ σ.mem) x == v) = true
      rw [← hmem]; exact beq_iff_eq.mpr this }

/-- The self checker's decider: the search's refutations, and the hand-proved goals `hs` (`decH`)
    when there are any. -/
def decS (X : Cert) (hs : HandRefs) : Path → Tm → Option Bool :=
  if hs.isEmpty then decArithWith (refutesT X.table X.search) else decH hs (refutesT X.table X.search)

theorem decS_sound {X : Cert} {hs : HandRefs} (hh : HandOk hs) : DecSound (decS X hs) := by
  unfold decS
  split
  · exact decArithWith_sound (refutesT_sound X.table X.search)
  · exact decH_sound hh (refutesT_sound X.table X.search)

/-- The AArch64 checker with same-callee and self calls (`Cert.same`, `Cert.self`), from two entry
    states: the zone 0 (the induction relates whole memories), no entry facts, x30 not a result,
    `selfRet` outside both domains. -/
def checkS (F : Option Nat) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (hs : HandRefs := []) : Bool :=
  X.zone == 0 && X.pre.all (fun f => (roFact f).isSome) && X.outs.all (fun r => r.val != 30) && !DL.mem selfRet &&
    !DR.mem selfRet &&
    NoCompiler.Rel.Gen.checkWithS (isaS X.same X.self X.pre F) (decS X hs)
      preservedRegs cL DL eL cR DR eR X

/-- `checkS` but the cuts' segments. -/
def checkSRest (F : Option Nat) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (hs : HandRefs := []) : Bool :=
  X.zone == 0 && X.pre.all (fun f => (roFact f).isSome) && X.outs.all (fun r => r.val != 30) && !DL.mem selfRet &&
    !DR.mem selfRet && X.entryMemR == 0 &&
    NoCompiler.Rel.Gen.checkWithCRest (isaS X.same X.self X.pre F)
      (decLem X.lemmas (decS X hs)) preservedRegs cL DL cR DR X
      (NoCompiler.Rel.Gen.leftS eL) (NoCompiler.Rel.Gen.rightS (NoCompiler.Rel.Gen.selfIn X preservedRegs 30 31) eR)

/-- The segment of cut `i` of `checkS` (true past the last cut). -/
def checkSCut (F : Option Nat) (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (X : Cert) (i : Nat)
    (hs : HandRefs := []) : Bool :=
  X.cuts[i]?.all (NoCompiler.Rel.Gen.checkCutC (isaS X.same X.self X.pre F)
    (decLem X.lemmas (decS X hs)) preservedRegs cL DL cR DR X)

theorem checkSCut_past {F : Option Nat} {cL : Code} {DL : Dom} {cR : Code} {DR : Dom} {X : Cert}
    {i : Nat} {hs : HandRefs} (h : X.cuts.length ≤ i) : checkSCut F cL DL cR DR X i hs = true := by
  simp [checkSCut, List.getElem?_eq_none h]

theorem checkS_parts {F : Option Nat} {cL : Code} {DL : Dom} {eL : Word} {cR : Code} {DR : Dom}
    {eR : Word} {X : Cert} {hs : HandRefs} (h : checkSRest F cL DL eL cR DR eR X hs = true)
    (hc : ∀ i, checkSCut F cL DL cR DR X i hs = true) : checkS F cL DL eL cR DR eR X hs = true := by
  unfold checkSRest at h
  unfold checkS NoCompiler.Rel.Gen.checkWithS
  simp only [Bool.and_eq_true] at h ⊢
  have e : (isaS X.same X.self X.pre F).sp = 31 := by cases F <;> rfl
  have e' : (isaS X.same X.self X.pre F).ra = 30 := by cases F <;> rfl
  rw [e, e']
  exact ⟨h.1.1, h.1.2, NoCompiler.Rel.Gen.checkWithCFrom_parts _ _ h.2 hc⟩

theorem regN_setPC (s : Arm64.State) (p : Word) (r : Nat) : regN (s.setPC p) r = regN s r := rfl

theorem regN_callStart (e : Word) (u : Arm64.State) (r : Nat) (hr : r < 32) :
    regN (callStart e u) r = if r = 30 then selfRet else regN u r := by
  unfold callStart
  rw [regN_setPC, regN_writeReg64 _ _ _ _ hr]
  by_cases h : r = 30 <;> simp [h]

/-- The calls of the semantics with self steps `B`, given what `B` does. -/
theorem callsS {cL cR : Code} {X : Cert} {F : Option Nat} {T : Arm64.State → Arm64.State}
    {B : Code → Arm64.State → Arm64.State → Prop} (hT : CallT X.same X.frames X.abi T)
    (habi : SelfABI B X.self X.frames) (houts : ∀ r ∈ X.outs, r.val ≠ 30)
    (hstepB : ∀ c u w, B c u w → w.pc = regN u 30 ∧ w.status = .Running)
    (hrelB : ∀ u u' w w', u.pc ∈ X.self → u'.pc = u.pc → u.status = .Running →
      u'.status = .Running → B cL u w → B cR u' w' →
      (∀ r, r < 32 → r ≠ 30 → NoCompiler.Rel.Gen.selfIn X preservedRegs 30 31 r = true →
        regN u r = regN u' r) →
      NoCompiler.ISA.AArch64.mem u = NoCompiler.ISA.AArch64.mem u' →
      (∀ r ∈ X.outs, regN w r.val = regN w' r.val) ∧
        NoCompiler.ISA.AArch64.mem w = NoCompiler.ISA.AArch64.mem w') :
    NoCompiler.Rel.Gen.Calls (machS X.same T X.self X.pre F B) cL cR 30 31 preservedRegs X.outs X.same
      X.self X.frames X.abi (NoCompiler.Rel.Gen.selfIn X preservedRegs 30 31) where
  step := by
    intro c u w hu _ st
    rcases st with ⟨⟨⟨hn, hn2, _⟩ | ⟨_, rfl⟩ | ⟨_, _, hb⟩, hro⟩, _⟩
    · rcases hu with hu | hu
      · exact absurd hu hn
      · exact absurd hu hn2
    · exact ⟨(hT.ret u).1, (hT.ret u).2, trivial, hro⟩
    · exact ⟨(hstepB c u w hb).1, (hstepB c u w hb).2, trivial, hro⟩
  det := by
    intro c c' u u' w w' hu hpc st st' hr hm
    have hu' : u'.pc ∈ X.same := (show u'.pc = u.pc from hpc) ▸ hu
    rcases st with ⟨⟨⟨hn, _⟩ | ⟨_, rfl⟩ | ⟨hn, _⟩, _⟩, _⟩
    · exact absurd hu hn
    · rcases st' with ⟨⟨⟨hn', _⟩ | ⟨_, rfl⟩ | ⟨hn', _⟩, _⟩, _⟩
      · exact absurd hu' hn'
      · exact hT.det u u' hu hpc hr hm
      · exact absurd hu' hn'
    · exact absurd hu hn
  rel := by
    intro u u' w w' hu hnes hpc hl hl' st st' hr hm
    rcases st with ⟨⟨⟨_, hn2, _⟩ | ⟨hin, rfl⟩ | ⟨hn, _, hb⟩, _⟩, _⟩
    · exact absurd hu hn2
    · exact absurd hin hnes
    · have hn' : u'.pc ∉ X.same := (show u'.pc = u.pc from hpc) ▸ hn
      rcases st' with ⟨⟨⟨_, hn2', _⟩ | ⟨hin', _⟩ | ⟨_, _, hb'⟩, _⟩, _⟩
      · exact absurd ((show u'.pc = u.pc from hpc) ▸ hu) hn2'
      · exact absurd hin' hn'
      · exact hrelB u u' w w' hu hpc hl hl' hb hb' hr hm
  frame := by
    intro c u w K hu _ st hK
    rcases st with ⟨⟨⟨hn, hn2, _⟩ | ⟨hin, rfl⟩ | ⟨_, hin, hb⟩, _⟩, _⟩
    · rcases hu with hu | hu
      · exact absurd hu hn
      · exact absurd hu hn2
    · exact hT.frame u K hin hK
    · exact habi c u w K hin hb hK

/-- **Soundness with self calls, from two entry states**, for every nesting depth `n`. -/
theorem checkS_sound_two {F : Option Nat} {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    {hs : HandRefs} (h : checkS F cL DL eL cR DR eR X hs = true) (hh : HandOk hs) {T : Arm64.State → Arm64.State}
    (hT : CallT X.same X.frames X.abi T) {ent : Code → Word} {dom : Code → Dom}
    (hentL : ent cL = eL) (hentR : ent cR = eR) (hdomL : dom cL = DL) (hdomR : dom cR = DR)
    (habi : ∀ n, SelfABI (SelfB X.same T X.self X.pre F ent dom n) X.self X.frames) :
    ∀ n (s0 t0 sL sR : Arm64.State), s0.pc = eL → t0.pc = eR → s0.status = .Running →
      t0.status = .Running →
      (∀ r, r < 32 → NoCompiler.Rel.Gen.selfIn X preservedRegs 30 31 r = true → regN t0 r = regN s0 r) →
      NoCompiler.ISA.AArch64.mem t0 = NoCompiler.ISA.AArch64.mem s0 → Ro X.pre s0 →
      ¬ DL.mem (regN s0 30) → ¬ DR.mem (regN s0 30) → aligned (regN s0 30) 4 →
      Core.Run (StepS X.same T X.self X.pre F (SelfB X.same T X.self X.pre F ent dom n) cL)
        (NoCompiler.ISA.AArch64.InD DL) s0 sL →
      Core.Run (StepS X.same T X.self X.pre F (SelfB X.same T X.self X.pre F ent dom n) cR)
        (NoCompiler.ISA.AArch64.InD DR) t0 sR →
      NoCompiler.Rel.Gen.Final (M := mach) preservedRegs isa X.outs X.zone s0 sL sR := by
  unfold checkS at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true, bne_iff_ne,
    ne_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hz, hpre⟩, houts⟩, hqL⟩, hqR⟩, hck⟩ := h
  have hdec := decS_sound (X := X) hh
  -- the step: from the calls of a depth to the theorem at that depth
  have main : ∀ n, NoCompiler.Rel.Gen.Calls (machS X.same T X.self X.pre F (SelfB X.same T X.self X.pre F ent dom n))
      cL cR 30 31 preservedRegs X.outs X.same X.self X.frames X.abi
        (NoCompiler.Rel.Gen.selfIn X preservedRegs 30 31) →
      ∀ (s0 t0 sL sR : Arm64.State), s0.pc = eL → t0.pc = eR → s0.status = .Running →
      t0.status = .Running →
      (∀ r, r < 32 → NoCompiler.Rel.Gen.selfIn X preservedRegs 30 31 r = true → regN t0 r = regN s0 r) →
      NoCompiler.ISA.AArch64.mem t0 = NoCompiler.ISA.AArch64.mem s0 → Ro X.pre s0 →
      ¬ DL.mem (regN s0 30) → ¬ DR.mem (regN s0 30) → aligned (regN s0 30) 4 →
      Core.Run (StepS X.same T X.self X.pre F (SelfB X.same T X.self X.pre F ent dom n) cL)
        (NoCompiler.ISA.AArch64.InD DL) s0 sL →
      Core.Run (StepS X.same T X.self X.pre F (SelfB X.same T X.self X.pre F ent dom n) cR)
        (NoCompiler.ISA.AArch64.InD DR) t0 sR →
      NoCompiler.Rel.Gen.Final (M := mach) preservedRegs isa X.outs X.zone s0 sL sR := by
    intro n hc s0 t0 sL sR hpL hpR hlL hlR hregs hmem hro hrL hrR hal runL runR
    have hro' : Ro X.pre t0 := fun f hf o x v he => by rw [hmem]; exact hro f hf o x v he
    cases F <;>
    · have f := NoCompiler.Rel.Gen.checkWithS_sound
          (sym_soundS X.same T X.self X.pre _ _) hdec hck hc s0 t0 sL sR hpL hpR hlL hlR
        ⟨trivial, hro⟩ ⟨trivial, hro'⟩ hregs hmem hrL hrR hal
        (fun f hf => by
          obtain ⟨⟨o, x, v⟩, he⟩ := Option.isSome_iff_exists.mp (hpre f hf)
          rw [roFact_B he _ (NoCompiler.ISA.AArch64.mem s0) (fun _ => rfl)]
          exact beq_iff_eq.mpr (hro f hf o x v he)) runL runR
      exact ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, trivial, trivial⟩
  intro n
  induction n with
  | zero =>
    exact main 0 (callsS hT (habi 0) houts (fun _ _ _ hb => hb.elim)
      (fun _ _ _ _ _ _ _ _ hb => hb.elim))
  | succ m ih =>
    refine main (m + 1) (callsS hT (habi (m + 1)) houts ?_ ?_)
    · intro c u w ⟨_, t', _, _, hst, hw⟩
      subst hw; exact ⟨rfl, hst⟩
    · intro u u' w w' _ _ hl hl' ⟨hroU, tL, runL, hqLt, hsL, hwL⟩ ⟨_, tR, runR, hqRt, hsR, hwR⟩ hr hm
      subst hwL; subst hwR
      rw [hentL, hdomL] at runL
      rw [hentR, hdomR] at runR
      have hfin := ih (callStart eL u) (callStart eR u') tL tR rfl rfl hl hl'
        (fun r hr32 hsi => by
          rw [regN_callStart _ _ _ hr32, regN_callStart _ _ _ hr32]
          by_cases h30 : r = 30
          · simp [h30]
          · simp [h30]; exact (hr r hr32 h30 hsi).symm)
        (show NoCompiler.ISA.AArch64.mem u' = NoCompiler.ISA.AArch64.mem u from hm.symm)
        (fun f hf o x v he => hroU f hf o x v he)
        (by rw [regN_callStart _ _ _ (by omega)]; simpa using hqL)
        (by rw [regN_callStart _ _ _ (by omega)]; simpa using hqR)
        (by rw [regN_callStart _ _ _ (by omega)]; simp [selfRet, aligned])
        runL runR
      obtain ⟨_, _, _, hregsF, hmemF, _⟩ := hfin
      refine ⟨fun r hr' => hregsF r (List.mem_append_left _ hr'), ?_⟩
      funext x
      exact hmemF x (by simp [hz, zoneRegion, Machine.Region.mem])

/-- **Soundness with self calls**: for every nesting depth `n`, partial equivalence of the two
    functions whose calls of `X.same` are `T` and whose calls of `X.self` are their own runs nested
    at most `n` deep (`SelfB n`), given the callees' `CallT` and the self calls' `SelfABI`. -/
theorem checkS_sound {F : Option Nat} {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    {hs : HandRefs} (h : checkS F cL DL eL cR DR eR X hs = true) {T : Arm64.State → Arm64.State}
    (hT : CallT X.same X.frames X.abi T) {ent : Code → Word} {dom : Code → Dom}
    (hentL : ent cL = eL) (hentR : ent cR = eR) (hdomL : dom cL = DL) (hdomR : dom cR = DR)
    (habi : ∀ n, SelfABI (SelfB X.same T X.self X.pre F ent dom n) X.self X.frames) (n : Nat)
    (hh : HandOk hs := by exact HandOk.nil) :
    PartialEquivS X.same T X.self X.pre F (SelfB X.same T X.self X.pre F ent dom n) cL DL eL cR DR eR (Pre X)
      (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpreS⟩ hrL hrR
  have e : regN s 30 = reg s NoCompiler.ISA.AArch64.Reg.x30 := regN_reg s NoCompiler.ISA.AArch64.Reg.x30
  have hro : Ro X.pre s := fun f hf o x v he => by
    have := hpreS f hf
    rw [roFact_B he _ (NoCompiler.ISA.AArch64.mem s) (fun _ => rfl)] at this
    exact beq_iff_eq.mp this
  exact final_eq (checkS_sound_two h hh hT hentL hentR hdomL hdomR habi n s (s.setPC eR) sL sR hpc rfl
    hent.live hent.live (fun _ _ _ => rfl) rfl hro (e ▸ hent.retL) (e ▸ hent.retR) (e ▸ hent.retAligned)
    hrL hrR)

end NoCompiler.ISA.AArch64.Rel
